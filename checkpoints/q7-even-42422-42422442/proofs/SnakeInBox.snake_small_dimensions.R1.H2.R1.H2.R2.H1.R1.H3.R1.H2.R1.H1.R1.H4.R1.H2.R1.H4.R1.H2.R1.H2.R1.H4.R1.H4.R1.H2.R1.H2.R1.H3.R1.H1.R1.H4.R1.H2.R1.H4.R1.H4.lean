import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s37635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900805692213452828) (lf 7969930271034297679894) (lf 57349)) (node (lf 127005875298439) (lf 9297933719155262193694) (lf 127005875298439) (lf 127005875298439)) (node (lf 126458200121478) (lf 8265006136212335362102) (lf 126458200121478) (lf 126458200121478)) (node (lf 1135037413930401964) (lf 138002668585008) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1006739467) (lf 864786790463569966) (lf 1153030367398641702) (lf 1006739467)) (node (lf 1062952877763625100) (lf 6641611585233067819048) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206733) (lf 1008918473160114252) (lf 15101206733) (lf 15101206733)) (node (lf 16577880247) (lf 140754334580840) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 1135019264605519939) (lf 9002983999846767853648) (lf 12013723795)) (node (lf 3691307031) (lf 6715425585324827770924) (lf 3691307031) (lf 3691307031)) (node (lf 1008925627905638600) (lf 1130485979237498892) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3219847) (lf 8707908112678497615880) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 7084360458003596869660) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 7896107279136445759534) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 140754333892628) (lf 16443580645) (lf 16443580645)) (node (lf 3342663) (lf 8781587005880947834894) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 819744752982736926) (lf 9076870023447705403414) (lf 872488965)) (node (lf 57727112241161) (lf 7379517371482252951582) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013063) (lf 8265096208204882935862) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449976913) (lf 1130517868967493702) (lf 7449976913) (lf 7449976913))) (node (node (lf 10537246859) (lf 954862082686738484) (lf 1071965570347876400) (lf 10537246859)) (node (lf 131404458746023) (lf 8264952085320225423400) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564368533) (lf 1135024762163740750) (lf 14564368533) (lf 14564368533)) (node (lf 17249001705) (lf 7674485120582419595272) (lf 17249001705) (lf 17249001705))) (node (node (lf 954848892909928580) (lf 1135030262339436640) (lf 9076861052532334362712) (lf 954848892909928580)) (node (lf 1107989974220161174) (lf 7822284272944942678060) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1024085) (lf 1130537656284774412) (lf 1024085) (lf 1024085)) (node (lf 3424537) (lf 1153011673955860492) (lf 3424537) (lf 3424537))) (node (node (lf 1843357) (lf 864776895597117468) (lf 1843357) (lf 1843357)) (node (lf 8523341879) (lf 9298167915131978907694) (lf 8523341879) (lf 8523341879)) (node (lf 7986798663) (lf 1130533258909286422) (lf 7986798663) (lf 7986798663)) (node (lf 3162467) (lf 8560027921910960783380) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1105927) (lf 819747502097350696) (lf 1107975676205858852) (lf 1105927)) (node (lf 127554691580068) (lf 8265042151815214858270) (lf 127554691580068) (lf 127554691580068)) (node (lf 15772246155) (lf 8265060184905422045248) (lf 15772246155) (lf 15772246155)) (node (lf 16443662547) (lf 1130522267685158992) (lf 16443662547) (lf 16443662547))) (node (node (lf 7527046286980775231620) (lf 1135007169977540662) (lf 1062977062656868400) (lf 7527046286980775231620)) (node (lf 4362477609) (lf 7822320299542938452008) (lf 4362477609) (lf 4362477609)) (node (lf 119311441649815) (lf 698139315229851656) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 6125057697579801018376) (lf 2072701) (lf 2072701))) (node (node (lf 100615985488007) (lf 6641584557038233780252) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 1008900880974069804) (lf 516147) (lf 516147)) (node (lf 17248821471) (lf 1130517865209397262) (lf 17248821471) (lf 17248821471)) (node (lf 3260711) (lf 6124994650483552600078) (lf 3260711) (lf 3260711))) (node (node (lf 88255274414891845003001860) (lf 9371864809538799108124) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702576) (lf 9371810779537410097204) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258185) (lf 1130522264732368932) (lf 7047258185) (lf 7047258185)) (node (lf 3162487) (lf 8560262109091584475156) (lf 3162487) (lf 3162487)))) (node (node (node (lf 11208351879) (lf 900814488306475052) (lf 8781695104366632828964) (lf 11208351879)) (node (lf 26941055082509) (lf 9371909846634584522782) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028197523471) (lf 9371954901322555981888) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980549813) (lf 1130533263338471512) (lf 16980549813) (lf 16980549813))) (node (node (lf 1171597) (lf 918844280247222339) (lf 1153035867104346182) (lf 1171597)) (node (lf 3557072917) (lf 8265096200508301541416) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348809) (lf 1044920334828765192) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445881521099733975230) (lf 1044909887320358920) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 172041) (lf 7822194192156302082076) (lf 172041) (lf 172041)) (node (lf 2056363) (lf 7084369475098456277038) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 1130494775867523092) (lf 1876131) (lf 1876131)) (node (lf 3440955) (lf 7969741115451901263886) (lf 3440955) (lf 3440955))) (node (node (lf 30239724199943) (lf 6346436652957855711262) (lf 30239724199943) (lf 30239724199943)) (node (lf 125358554284164) (lf 1144013269854961716) (lf 125358554284164) (lf 125358554284164)) (node (lf 1941613) (lf 1130517866820010022) (lf 1941613) (lf 1941613)) (node (lf 3506559) (lf 747680004737122326) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1106053) (lf 963856087936163868) (lf 9076734915458884042774) (lf 1106053)) (node (lf 8486322021408760414342) (lf 783713201815928862) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453641) (lf 8265042165009354391606) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735087) (lf 138004279394352) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476787339) (lf 1008901984982138926) (lf 1153035864956862502) (lf 11476787339)) (node (lf 61026184060967) (lf 7527055300772736909352) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309199059) (lf 8265096220299510841420) (lf 16309199059) (lf 16309199059)) (node (lf 16577781975) (lf 1108015261108060268) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946329107) (lf 117653516173379) (lf 8781695128555888640080) (lf 1946329107)) (node (lf 65424633258007) (lf 810742496161595436) (lf 65424633258007) (lf 65424633258007)) (node (lf 1826971) (lf 85221546786828) (lf 1826971) (lf 1826971)) (node (lf 3482023) (lf 1153051256106614792) (lf 3482023) (lf 3482023))) (node (node (lf 1288063580368977934) (lf 7822230220953321111580) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 16980091061) (lf 7822338317239982850094) (lf 16980091061) (lf 16980091061)) (node (lf 1941733) (lf 1130494776001740822) (lf 1941733) (lf 1941733)) (node (lf 3178833) (lf 1153049057485979662) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 900806791725080606) (lf 7674593222366639472676) (lf 2483134469)) (node (lf 2751766537) (lf 8264961087021922041886) (lf 2751766537) (lf 2751766537)) (node (lf 119310502125705) (lf 9298122883533751631926) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449747505) (lf 1130531063107223622) (lf 7449747505) (lf 7449747505))) (node (node (lf 112710479093899) (lf 1135006073083625524) (lf 972891874627551280) (lf 112710479093899)) (node (lf 1071952929991475342) (lf 7527091329569755938856) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 8265105231896812109908) (lf 1761367) (lf 1761367)) (node (lf 17248985305) (lf 7305577260705321746440) (lf 17248985305) (lf 17248985305))) (node (node (lf 1237015) (lf 6198817663272125448220) (lf 8781713156148537688168) (lf 1237015)) (node (lf 4362526773) (lf 9371810775139363586092) (lf 4362526773) (lf 4362526773)) (node (lf 1024029) (lf 140754333827084) (lf 1024029) (lf 1024029)) (node (lf 3440927) (lf 7674737324360576057356) (lf 3440927) (lf 3440927))) (node (node (lf 303139) (lf 9298023790048298139676) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 7527091336166825705524) (lf 12953575607) (lf 12953575607)) (node (lf 16577798375) (lf 1107970730551590934) (lf 16577798375) (lf 16577798375)) (node (lf 3260777) (lf 936830091722620948) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4764803079) (lf 918826688061136936) (lf 8560181053094384680996) (lf 4764803079)) (node (lf 127554691563656) (lf 7896125284738862252062) (lf 127554691563656) (lf 127554691563656)) (node (lf 14027432139) (lf 963875879145553984) (lf 14027432139) (lf 14027432139)) (node (lf 2007157) (lf 1130533262801600592) (lf 2007157) (lf 2007157))) (node (node (lf 9961593097067773902854) (lf 900825483422752832) (lf 1099008059235991600) (lf 9961593097067773902854)) (node (lf 7717969971) (lf 9371846801737359360040) (lf 7717969971) (lf 7717969971)) (node (lf 135804653068487) (lf 738675560167014408) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345131196) (lf 8560027915313891016712) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 819742003734659206) (lf 7822176177757792567324) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548467) (lf 8265105209906579554348) (lf 1548467) (lf 1548467)) (node (lf 17248821457) (lf 1062934733740933134) (lf 17248821457) (lf 17248821457)) (node (lf 3391789) (lf 1153003977508569102) (lf 3391789) (lf 3391789))) (node (node (lf 99517145063557) (lf 1134992876326469660) (lf 99517145063557) (lf 99517145063557)) (node (lf 581699) (lf 8265042163909842763828) (lf 581699) (lf 581699)) (node (lf 15638257833) (lf 1130533259848810532) (lf 15638257833) (lf 15638257833)) (node (lf 3342711) (lf 9003074038853966594068) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13356032135) (lf 954857689941966892) (lf 9076861023945032040484) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 6420241649148895789096) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920481182758518798) (lf 963880277192065096) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 139104664461525) (lf 1108004265991782488) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1712271) (lf 963880277192015939) (lf 1153040265150922822) (lf 1712271)) (node (lf 99517816152213) (lf 9298122875837170237480) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 1071941932593037320) (lf 5973385289) (lf 5973385289)) (node (lf 141304359002337) (lf 7969885227341442498568) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1261056275651919880) (lf 9371720694350722990108) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362575925) (lf 8264961095818015064110) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 936833944576983060) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 972855590743572494) (lf 3350935) (lf 3350935))) (node (node (lf 88859811084653856798556166) (lf 7527028273677414498334) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848834) (lf 9371900851529957670964) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8389500973) (lf 1130531060959739942) (lf 8389500973) (lf 8389500973)) (node (lf 756690503801831452) (lf 891795194289455126) (lf 756690503801831452) (lf 756690503801831452))))) (node (node (node (node (lf 1138823) (lf 1134992876326379548) (lf 8781623039076013375510) (lf 1138823)) (node (lf 2751782949) (lf 7379508364282998194206) (lf 2751782949) (lf 2751782949)) (node (lf 57730333810761) (lf 7822338321638029361206) (lf 57730333810761) (lf 57730333810761)) (node (lf 140203773452463) (lf 138004682096688) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 24740957888523) (lf 864790095440904244) (lf 9076843010646034153510) (lf 24740957888523)) (node (lf 34637770711055) (lf 9297942731852075089960) (lf 34637770711055) (lf 34637770711055)) (node (lf 16309182611) (lf 9298122895628379537484) (lf 16309182611) (lf 16309182611)) (node (lf 135805995245751) (lf 1130537662861443182) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 46732801187861) (lf 963886874261880899) (lf 1153051260938453072) (lf 46732801187861)) (node (lf 135801968418983) (lf 9297969755648862617644) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056395) (lf 972862741059141644) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 7305586270103599759372) (lf 3293449) (lf 3293449))) (node (node (lf 122606218043535) (lf 9371756723147742019612) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808193998979228) (lf 963865983540903982) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876133) (lf 1130512368188047382) (lf 1876133) (lf 1876133)) (node (lf 3277145) (lf 675621311187435540) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074084997) (lf 1008895937332641822) (lf 1153012775078117412) (lf 11074084997)) (node (lf 7046832169) (lf 7527136360068471586846) (lf 7046832169) (lf 7046832169)) (node (lf 14027399305) (lf 900825483825446976) (lf 14027399305) (lf 14027399305)) (node (lf 7047094321) (lf 1130534361642156102) (lf 7047094321) (lf 7047094321))) (node (node (lf 13758472325) (lf 864791194952532022) (lf 1098992666072973360) (lf 13758472325)) (node (lf 26941189365801) (lf 9297978760649094119464) (lf 26941189365801) (lf 26941189365801)) (node (lf 65426780905495) (lf 9371954912317672259668) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999134936) (lf 1153002877594271752) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 5838725143) (lf 7084261378811794538524) (lf 9076870070726705397868) (lf 5838725143)) (node (lf 532535) (lf 7896107278036934131756) (lf 532535) (lf 532535)) (node (lf 17114587351) (lf 1130493675953225742) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 1153035863212032012) (lf 3178789) (lf 3178789))) (node (node (lf 1368227) (lf 8265042150715703230492) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 9297978767246163886132) (lf 12819292335) (lf 12819292335)) (node (lf 16040911047) (lf 747687708499165220) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 140747420860436) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617434119) (lf 1008898681950724136) (lf 8707800041680603316260) (lf 2617434119)) (node (lf 11611234443) (lf 963857187447881758) (lf 11611234443) (lf 11611234443)) (node (lf 15906513101) (lf 7896161332227578953792) (lf 15906513101) (lf 15906513101)) (node (lf 13724936101521842143284) (lf 1130537660848177232) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 11745222795) (lf 954868685058244672) (lf 140753461166128) (lf 11745222795)) (node (lf 12282388627) (lf 8265060171711282511912) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 85221278351368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 7674593206973476683784) (lf 2089087) (lf 2089087))) (node (node (lf 963870386419851398) (lf 9371702679952213475356) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564851) (lf 9371954890327439704108) (lf 1564851) (lf 1564851)) (node (lf 942183) (lf 1130538755930636302) (lf 942183) (lf 942183)) (node (lf 3457327) (lf 7674584203072756809742) (lf 3457327) (lf 3457327))) (node (node (lf 125906229436549) (lf 9298113862040845713436) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369674953) (lf 7822338320538517733428) (lf 15369674953) (lf 15369674953)) (node (lf 1049465172316979368) (lf 1130537657895387172) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375485) (lf 1153055654958497812) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9740205152082650513412) (lf 1008900885470511148) (lf 972868784883105830) (lf 9740205152082650513412)) (node (lf 103915460010125) (lf 7379472340983537303592) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 8265096218100487585864) (lf 5436465225) (lf 5436465225)) (node (lf 9298262528114529304756) (lf 1062977065811017832) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1712265) (lf 1135017065582231619) (lf 1153049061244076102) (lf 1712265)) (node (lf 134702322458773) (lf 9372080988917983051816) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441764553) (lf 1107970729612066824) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304358772929) (lf 7969930263337716285448) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1269899) (lf 7379481341585722294300) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 864786791201767470) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 1044920335634071572) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 1107963581577953294) (lf 3506497) (lf 3506497))) (node (node (lf 96218610196615) (lf 6715389548831227346974) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821735768159698950) (lf 9298167918430513791028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307900154029) (lf 1130534359494672422) (lf 130307900154029) (lf 130307900154029)) (node (lf 810737553593761820) (lf 1071939182068629526) (lf 810737553593761820) (lf 810737553593761820))))) (node (node (node (node (lf 1335435) (lf 774708756708950046) (lf 1153049058022850582) (lf 1335435)) (node (lf 26940786663433) (lf 8264952079822667284510) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399367) (lf 9371864823832450269238) (lf 14027399367) (lf 14027399367)) (node (lf 139654017663150) (lf 138005219033136) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 42334217805837) (lf 918833285130903604) (lf 936857579513495600) (lf 42334217805837)) (node (lf 91277957943849737030778894) (lf 7379508369780556333096) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564368595) (lf 963886874261880910) (lf 14564368595) (lf 14564368595)) (node (lf 9372058511608756486326) (lf 1130538762775740532) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99516339626117) (lf 1144030862041055299) (lf 8781695132953935151192) (lf 99516339626117)) (node (lf 135802505322647) (lf 7822239236948668891180) (lf 135802505322647) (lf 135802505322647)) (node (lf 794701) (lf 1062934733606715404) (lf 794701) (lf 794701)) (node (lf 3244301) (lf 7305649320498383061004) (lf 3244301) (lf 3244301))) (node (node (lf 15100797085) (lf 8264961085922410414108) (lf 15100797085) (lf 15100797085)) (node (lf 4362592287) (lf 9298113871936450363438) (lf 4362592287) (lf 4362592287)) (node (lf 7047274567) (lf 1130522263792844822) (lf 7047274567) (lf 7047274567)) (node (lf 3473761) (lf 6125057704176870785044) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1155205) (lf 774711505823563816) (lf 1044925280483147812) (lf 1155205)) (node (lf 128104447402149) (lf 8265006123018195828766) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906121) (lf 9371846814931498893376) (lf 128107668906121) (lf 128107668906121)) (node (lf 1657385142991847472) (lf 1130538759688732742) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 95118293049477) (lf 954863187500105782) (lf 1062968266563715120) (lf 95118293049477)) (node (lf 4362477615) (lf 8265006128515753967656) (lf 4362477615) (lf 4362477615)) (node (lf 119311441748167) (lf 9372081019704308629600) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072827) (lf 7674521149379438624776) (lf 2072827) (lf 2072827))) (node (node (lf 47832447049751) (lf 8264852999531353325596) (lf 1153056760509939822) (lf 47832447049751)) (node (lf 434217) (lf 7822338316140471222316) (lf 434217) (lf 434217)) (node (lf 1843297) (lf 137998239137806) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 9076861010750892507148) (lf 3309861) (lf 3309861))) (node (node (lf 29140078370853) (lf 7822338307344378200092) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 864790089736650804) (lf 17114325167) (lf 17114325167)) (node (lf 15503777959) (lf 891802896575283236) (lf 15503777959) (lf 15503777959)) (node (lf 3178869) (lf 8560226080294565445652) (lf 3178869) (lf 3178869)))) (node (node (node (lf 10134560903) (lf 810742501865848876) (lf 1153035864822644772) (lf 10134560903)) (node (lf 15771984011) (lf 9298113863140357341214) (lf 15771984011) (lf 15771984011)) (node (lf 1062963875027697804) (lf 8265105220901695832128) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104664576213) (lf 140754334384208) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 96217938911371) (lf 1008911876090257472) (lf 8707800060372300988486) (lf 96217938911371)) (node (lf 1482805) (lf 963862685006020648) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 936833943771676680) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884563640382) (lf 1153012773199069192) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5972877333) (lf 7084324429206577840156) (lf 5972877333) (lf 5972877333)) (node (lf 1466539) (lf 7822230230848925761582) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 1130485979774369812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178809) (lf 9076536752677232869390) (lf 3178809) (lf 3178809))) (node (node (lf 8412526037914533249156) (lf 9371909845535072895004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369609349) (lf 9371864822732938641460) (lf 15369609349) (lf 15369609349)) (node (lf 15906726059) (lf 137999849750566) (lf 15906726059) (lf 15906726059)) (node (lf 3383707) (lf 7674584207470803320854) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13490004101) (lf 1144008874291871788) (lf 1107976775717486630) (lf 13490004101)) (node (lf 1062952877763674276) (lf 7895981175048344272936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223433) (lf 9298167929425630068808) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086116386390070) (lf 1099005862830047336) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1234013787166769171) (lf 954875276826345539) (lf 1153055658313941062) (lf 1234013787166769171)) (node (lf 1098977826827436180) (lf 7822203208151649861676) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564384969) (lf 698136016963354636) (lf 14564384969) (lf 14564384969)) (node (lf 1157564759124213952) (lf 8560262102494514708488) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10537312397) (lf 7895990175650529263644) (lf 10537312397) (lf 10537312397)) (node (lf 8389107757) (lf 9298023799943902789678) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 1098963531162615828) (lf 7852630117) (lf 7852630117)) (node (lf 3211591) (lf 8560181040999756775438) (lf 3211591) (lf 3211591))) (node (node (lf 127004935774343) (lf 774706002561171486) (lf 127004935774343) (lf 127004935774343)) (node (lf 126458200129735) (lf 7527136373262611120182) (lf 126458200129735) (lf 126458200129735)) (node (lf 139104127393965) (lf 140754334040102) (lf 139104127393965) (lf 139104127393965)) (node (lf 864780749122306076) (lf 7674737329858134196246) (lf 864780749122306076) (lf 864780749122306076)))))) (node (node (node (node (node (lf 90117) (lf 918820090991370268) (lf 8560226081394077073430) (lf 90117)) (node (lf 6715398561535624495238) (lf 9371720695450234617886) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 9298023804341949300790) (lf 1646665) (lf 1646665)) (node (lf 1135037413527748780) (lf 118757658394672) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9597722763) (lf 900815587817930787) (lf 7969930279830390702118) (lf 9597722763)) (node (lf 1433647) (lf 6715398561528040243240) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 1135019264605536332) (lf 15101206729) (lf 15101206729)) (node (lf 17114783975) (lf 1130534364192292972) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 1144026463994478659) (lf 9076770976141740277840) (lf 14161207443)) (node (lf 7986405415) (lf 7084360466799689891884) (lf 7986405415) (lf 7986405415)) (node (lf 1827027) (lf 738675560435449868) (lf 1827027) (lf 1827027)) (node (lf 3293443) (lf 8781695088973470040072) (lf 3293443) (lf 3293443))) (node (node (lf 157232243326990) (lf 7379508363183486566428) (lf 157232243326990) (lf 157232243326990)) (node (lf 16980123837) (lf 8265042160611307880494) (lf 16980123837) (lf 16980123837)) (node (lf 1908965) (lf 738675561106538518) (lf 1908965) (lf 1908965)) (node (lf 3359055) (lf 8560262105793049591822) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1409359877) (lf 819741998096760862) (lf 1153052356557783062) (lf 1409359877)) (node (lf 3288670245) (lf 7527091324072197799966) (lf 3288670245) (lf 3288670245)) (node (lf 128107132035271) (lf 9298113876334496874550) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976881) (lf 972886381565771846) (lf 7449976881) (lf 7449976881))) (node (node (lf 11610988683) (lf 963869282075697204) (lf 1098987168514752560) (lf 11610988683)) (node (lf 131403384938639) (lf 9297969753449839362088) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771093) (lf 1144031961552699470) (lf 134704738771093) (lf 134704738771093)) (node (lf 17249001689) (lf 5534689829625983565832) (lf 17249001689) (lf 17249001689))) (node (node (lf 954862087519248530) (lf 1135030259721961539) (lf 1153051261475323992) (lf 954862087519248530)) (node (lf 1107986125593821334) (lf 7896071249239915102252) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 696349) (lf 1107970729880502284) (lf 696349) (lf 696349)) (node (lf 3375389) (lf 936825693676109836) (lf 3375389) (lf 3375389))) (node (node (lf 15101075613) (lf 7822284264148849655836) (lf 15101075613) (lf 15101075613)) (node (lf 4228243487) (lf 9371954891426951331886) (lf 4228243487) (lf 4228243487)) (node (lf 7986798631) (lf 1071941933532561430) (lf 7986798631) (lf 7986798631)) (node (lf 3309923) (lf 8707601874500905631764) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1006706695) (lf 864783498371137576) (lf 140748494602276) (lf 1006706695)) (node (lf 1044928033423917192) (lf 9298059819944828796958) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128656552321162) (lf 9298077853035035983936) (lf 128656552321162) (lf 128656552321162)) (node (lf 16443662515) (lf 1044949473161969744) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 1144014371850010678) (lf 1071984262045827120) (lf 1171471)) (node (lf 1466419) (lf 7896107275837910876200) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 1130484879457419272) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436585663037500) (lf 738665108900970504) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118208171532423) (lf 7084306414808068325404) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 7896161321232462676012) (lf 417835) (lf 417835)) (node (lf 141302345441489) (lf 972862741193359374) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309863) (lf 675618012652552206) (lf 3309863) (lf 3309863))) (node (node (lf 99517413531813) (lf 954848888547295260) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559295) (lf 900818886755680308) (lf 17248559295) (lf 17248559295)) (node (lf 7047028777) (lf 1044925283906158628) (lf 7047028777) (lf 7047028777)) (node (lf 3211639) (lf 8781623037976501747732) (lf 3211639) (lf 3211639)))) (node (node (node (lf 13355835527) (lf 918828892922937388) (lf 9003056033251550101540) (lf 13355835527)) (node (lf 59926672416805) (lf 9298167906335885885470) (lf 59926672416805) (lf 59926672416805)) (node (lf 1504262754050629702) (lf 9372081002112122585152) (lf 1504262754050629702) (lf 1504262754050629702)) (node (lf 16443547861) (lf 1071975468972752984) (lf 16443547861) (lf 16443547861))) (node (node (lf 14026924173) (lf 109962102161480) (lf 8560262136579375169606) (lf 14026924173)) (node (lf 7852171301) (lf 9298113868637915480104) (lf 7852171301) (lf 7852171301)) (node (lf 6510288983) (lf 1130531058946473992) (lf 6510288983) (lf 6510288983)) (node (lf 9445881521099197104318) (lf 1062924286098276360) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5972860937) (lf 7895981168451274506268) (lf 5972860937) (lf 5972860937)) (node (lf 2056347) (lf 7379517380278345973806) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 85222083657748) (lf 1925351) (lf 1925351)) (node (lf 3473723) (lf 8560036925811680657422) (lf 3473723) (lf 3473723))) (node (node (lf 56628540203047) (lf 6420223629252828135454) (lf 56628540203047) (lf 56628540203047)) (node (lf 125358554316932) (lf 7896161325630509187124) (lf 125358554316932) (lf 125358554316932)) (node (lf 68726792478765) (lf 972868789379727398) (lf 68726792478765) (lf 68726792478765)) (node (lf 3539327) (lf 7674593214670058078230) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 1008895937198424092) (lf 1153035863883120662) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8264925058224903012382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 9298059833138968330294) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449731119) (lf 129752774836272) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 1008901980485607470) (lf 8560262118987189125158) (lf 13624270987)) (node (lf 34637904994319) (lf 783718699374067752) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295916691) (lf 9298113888429124780108) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 1130538762238869612) (lf 16577781943) (lf 16577781943))) (node (node (lf 3557007381) (lf 123156241842254) (lf 1153049061915164752) (lf 3557007381)) (node (lf 65424633159703) (lf 7822230229749414133804) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 137998104920076) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 1153052355618258952) (lf 3547567) (lf 3547567))) (node (node (lf 10671546511) (lf 7896017197248293535772) (lf 10671546511) (lf 10671546511)) (node (lf 12684992669) (lf 9298077843139431333934) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 85222217875478) (lf 15906676901) (lf 15906676901)) (node (lf 3424599) (lf 9076861011850404134926) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483200005) (lf 918821190502998046) (lf 7969741127546529169444) (lf 2483200005)) (node (lf 7046766629) (lf 9297978755151535980574) (lf 7046766629) (lf 7046766629)) (node (lf 128106595147913) (lf 9298167919530025418806) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726417) (lf 1062958374113345606) (lf 7315726417) (lf 7315726417))) (node (node (lf 112711552835723) (lf 1135006070465912884) (lf 1044949469739221040) (lf 112711552835723)) (node (lf 1071961176664260750) (lf 7822239234749645635624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254343) (lf 9298122900026426048596) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443580633) (lf 7674512142180183867400) (lf 16443580633) (lf 16443580633))) (node (node (lf 2080563219) (lf 6346391615862070296604) (lf 9076861061328427384936) (lf 2080563219)) (node (lf 3691421737) (lf 7527172396562072010796) (lf 3691421737) (lf 3691421737)) (node (lf 15101321431) (lf 698140415144149006) (lf 15101321431) (lf 15101321431)) (node (lf 3473695) (lf 1153030365653811212) (lf 3473695) (lf 3473695))) (node (node (lf 319523) (lf 9371810766343270563868) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 819754093462863924) (lf 12953575599) (lf 12953575599)) (node (lf 15638257863) (lf 1130538756467507222) (lf 15638257863) (lf 15638257863)) (node (lf 3309929) (lf 972858889278455828) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1543626759) (lf 92369916117032) (lf 1153030367264423972) (lf 1543626759)) (node (lf 1400875) (lf 9298077834343338311710) (lf 1400875) (lf 1400875)) (node (lf 15906480331) (lf 1008911876090347584) (lf 15906480331) (lf 15906480331)) (node (lf 68727329415221) (lf 1071971070926241872) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9961593105863866925062) (lf 918839888039215168) (lf 1108015258624950320) (lf 9961593105863866925062)) (node (lf 12282405043) (lf 918826688195428392) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 1130493675550572552) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153060609606975676) (lf 8707601867903835865096) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 963857191810515078) (lf 7895963154052764991516) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548459) (lf 9298122878036193493036) (lf 1548459) (lf 1548459)) (node (lf 1153045214564909264) (lf 1071941932995690510) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3457325) (lf 6125057700878335901710) (lf 3457325) (lf 3457325))) (node (node (lf 125906229469349) (lf 1144000075715428380) (lf 125906229469349) (lf 125906229469349)) (node (lf 14295867593) (lf 9298059832039456702516) (lf 14295867593) (lf 14295867593)) (node (lf 15638241481) (lf 1071946881670430756) (lf 15638241481) (lf 15638241481)) (node (lf 3449251) (lf 9076861015148939018260) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7305658333200028598407) (lf 954857684640227372) (lf 1153052357497307172) (lf 7305658333200028598407)) (node (lf 90673421238059478307651596) (lf 6641602578033813061672) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 1008916274136858696) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 1130538760896692312) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1155209) (lf 1008916278633300040) (lf 8707908146763358076998) (lf 1155209)) (node (lf 134702322573477) (lf 9371909852132142661672) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288969) (lf 1130534357481406472) (lf 6510288969) (lf 6510288969)) (node (lf 141304359002305) (lf 8560181037701221892104) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1286299) (lf 6641611578635998052380) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 9297978763947629002798) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 1130517865612050452) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 1044913185855242254) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120682653817520134) (lf 7895963155152276619294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 8265105214304626065460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315497005) (lf 1062940781927301158) (lf 7315497005) (lf 7315497005)) (node (lf 774708756574732316) (lf 936831191234248726) (lf 774708756574732316) (lf 774708756574732316))))) (node (node (node (node (lf 1204359) (lf 1144003926019784732) (lf 1153040261929697302) (lf 1204359)) (node (lf 22542605918217) (lf 7527082316872943042590) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 7896125297933001785398) (lf 48933703852041) (lf 48933703852041)) (node (lf 139654017663206) (lf 134150821412912) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 42333143932939) (lf 900818886352863267) (lf 1153049059096592422) (lf 42333143932939)) (node (lf 61026049777679) (lf 9371729708147047514152) (lf 61026049777679) (lf 61026049777679)) (node (lf 1089988771796639890) (lf 9298167931624653324364) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204310323415) (lf 1108016360619688046) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516339626131) (lf 1008922875703066708) (lf 1153052360450097232) (lf 99516339626131)) (node (lf 135801968418967) (lf 9371756731943835041836) (lf 135801968418967) (lf 135801968418967)) (node (lf 1663131) (lf 1130522263121756172) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 7674521151578461880332) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140077751713934) (lf 7084369465202851627036) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 1008901980485697582) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 936833944711200790) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 7674521155976508391444) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122437) (lf 1008893184392585246) (lf 891802890870849572) (lf 1122437)) (node (lf 57727649128457) (lf 864777995108745246) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638143177) (lf 7822320312737077985344) (lf 15638143177) (lf 15638143177)) (node (lf 1657385143260479568) (lf 1098987171132375110) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11611119757) (lf 864791188510081078) (lf 1107999865461932080) (lf 11611119757)) (node (lf 35737416622125) (lf 7379562412976084877352) (lf 35737416622125) (lf 35737416622125)) (node (lf 1540279456911376406) (lf 9372081013107238862932) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 135256306680024) (lf 6051207670890045292552) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 5838921751) (lf 7379409283991684235292) (lf 1153052362329145452) (lf 5838921751)) (node (lf 450601) (lf 9298059827641410191404) (lf 450601) (lf 450601)) (node (lf 14967038111) (lf 747682759824424974) (lf 14967038111) (lf 14967038111)) (node (lf 3195173) (lf 8707836057283482812428) (lf 3195173) (lf 3195173))) (node (node (lf 1400995) (lf 9298059818845317169180) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 9371765743541136310324) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 1130494776941264932) (lf 16040911015) (lf 16040911015)) (node (lf 3375473) (lf 7674737328758622568468) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4764917767) (lf 1134999476013858856) (lf 8781587017975575740452) (lf 4764917767)) (node (lf 15772000427) (lf 1008893184392675358) (lf 15772000427) (lf 15772000427)) (node (lf 14027432077) (lf 8265096213702441074752) (lf 14027432077) (lf 14027432077)) (node (lf 16980549875) (lf 1107999867945271376) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671480967) (lf 954868679756505152) (lf 140753998102576) (lf 10671480967)) (node (lf 16308953267) (lf 9298077839840896450600) (lf 16308953267) (lf 16308953267)) (node (lf 8191327264458147414166) (lf 137997836484616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884563640382) (lf 7969741112153366380552) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7896026205551422750854) (lf 6420241642551826022428) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564843) (lf 7084360467899201519662) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 140747891392526) (lf 843843) (lf 843843)) (node (lf 3506479) (lf 7969732108252646506510) (lf 3506479) (lf 3506479))) (node (node (lf 6641602578041397330052) (lf 9371900838335818137628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295834757) (lf 7896125296833490157620) (lf 14295834757) (lf 14295834757)) (node (lf 1630363545496281130) (lf 1130538757407031332) (lf 1630363545496281130) (lf 1630363545496281130)) (node (lf 3391869) (lf 6125057705276382412822) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11342520455) (lf 1008900880973979692) (lf 1044926379994775590) (lf 11342520455)) (node (lf 130304812884133) (lf 7527046293573482151976) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223439) (lf 9371900862525073948744) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 1130533264412213352) (lf 2023543) (lf 2023543))) (node (node (lf 114358739894408) (lf 1144024267454660680) (lf 9076861042636729712710) (lf 114358739894408)) (node (lf 846776247694688404) (lf 6641611587432091074604) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564384981) (lf 1130538755527983112) (lf 14564384981) (lf 14564384981)) (node (lf 17249050849) (lf 8560226073697495678984) (lf 17249050849) (lf 17249050849))) (node (node (lf 1286173) (lf 7527055294175667142684) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 7822284274044454305838) (lf 4094074909) (lf 4094074909)) (node (lf 7315726437) (lf 1130531059751780372) (lf 7315726437) (lf 7315726437)) (node (lf 3522881) (lf 140747018207246) (lf 3522881) (lf 3522881))) (node (node (lf 127005338443943) (lf 7084324430306089467934) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 9371954894725486215220) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590605) (lf 1130537658029604902) (lf 139104127590605) (lf 139104127590605)) (node (lf 810733699330375708) (lf 1098960780235505686) (lf 810733699330375708) (lf 810733699330375708))))) (node (node (node (node (lf 1335443) (lf 774706001822973982) (lf 8781713111068560949270) (lf 1335443)) (node (lf 57727649128487) (lf 9297969747952281223198) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564270279) (lf 954863182198456374) (lf 14564270279) (lf 14564270279)) (node (lf 139654017630382) (lf 17181138992) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9887652997285959254020) (lf 98966985883700) (lf 972886377069330480) (lf 9887652997285959254020)) (node (lf 96218744414351) (lf 7527082322370501181480) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416787) (lf 1008922871206674510) (lf 16443416787) (lf 16443416787)) (node (lf 17249001717) (lf 140754334679156) (lf 17249001717) (lf 17249001717))) (node (node (lf 117108525670533) (lf 1008923970718318659) (lf 9076843038133824847960) (lf 117108525670533)) (node (lf 135801968320663) (lf 7896026213243641315372) (lf 135801968320663) (lf 135801968320663)) (node (lf 1024097) (lf 1130533258238197772) (lf 1024097) (lf 1024097)) (node (lf 3162383) (lf 7674584201973245181964) (lf 3162383) (lf 3162383))) (node (node (lf 1581215) (lf 9297978754052024352796) (lf 1581215) (lf 1581215)) (node (lf 8523358271) (lf 9371900848231422787630) (lf 8523358271) (lf 8523358271)) (node (lf 7047274535) (lf 1044920335768289302) (lf 7047274535) (lf 7047274535)) (node (lf 3490145) (lf 738671705970737172) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 783718705078321192) (lf 1062939679261065252) (lf 11074183301)) (node (lf 128104447402121) (lf 9298023791147809767454) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 918839882334961728) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1990771) (lf 140750777180230) (lf 1990771) (lf 1990771))) (node (node (lf 112710479093893) (lf 1008906383028650038) (lf 1071975465952673840) (lf 112710479093893)) (node (lf 35737416605737) (lf 9298023796645367906344) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804250415315) (lf 698134917183275016) (lf 135804250415315) (lf 135804250415315)) (node (lf 2089211) (lf 7969669054559328321544) (lf 2089211) (lf 2089211))) (node (node (lf 100615985488019) (lf 9297870667660967264284) (lf 100615985488019) (lf 100615985488019)) (node (lf 532521) (lf 8265060173910305767468) (lf 532521) (lf 532521)) (node (lf 193520556769360) (lf 891797947900542990) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162407) (lf 6051198666989325418510) (lf 3162407) (lf 3162407))) (node (node (lf 88253503491431971867082756) (lf 7896125283639350624284) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 7822284277342989189172) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266164902) (lf 1130512369127571492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195253) (lf 8781587009179482718228) (lf 3195253) (lf 3195253)))) (node (node (node (lf 11208302727) (lf 819749701120606252) (lf 8560262117887677497380) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 9371900839435329765406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028331806791) (lf 9298122889031309770816) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664576181) (lf 1044953871208480856) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 96217938911367) (lf 1135012670153392192) (lf 8781587036667273412678) (lf 96217938911367)) (node (lf 3557187621) (lf 1008898681950814248) (lf 3557187621) (lf 3557187621)) (node (lf 9076798001593970114710) (lf 1130517864806744072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358953199) (lf 891787497708060680) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 188425) (lf 7379472334386467536924) (lf 188425) (lf 188425)) (node (lf 1466523) (lf 8264952088618760306734) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 738675560972320788) (lf 1892581) (lf 1892581)) (node (lf 3211577) (lf 1153011674090078222) (lf 3211577) (lf 3211577))) (node (node (lf 8412526040113556504708) (lf 9298167905236374257692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125358554317000) (lf 954862082686828596) (lf 125358554317000) (lf 125358554317000)) (node (lf 16040943819) (lf 891803996086911014) (lf 16040943819) (lf 16040943819)) (node (lf 3408255) (lf 7969732112650693017622) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13490266249) (lf 810743601377476654) (lf 140748628820006) (lf 13490266249)) (node (lf 1062944631225090188) (lf 8264916056523206393896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502292552) (lf 9371954905720602493000) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 13798700558169410289718) (lf 1130537662458789992) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10134659219) (lf 963882476215304259) (lf 8560262142076933308496) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 7895990184446622285868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272277) (lf 698139315498287116) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 8707836055084459556872) (lf 3162371) (lf 3162371))) (node (node (lf 12684861589) (lf 8264925057125391384604) (lf 12684861589) (lf 12684861589)) (node (lf 8389107741) (lf 9371810776238875213870) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 1130537656821645332) (lf 7315693605) (lf 7315693605)) (node (lf 3227975) (lf 1153030365788028942) (lf 3227975) (lf 3227975))) (node (node (lf 100617059360903) (lf 7822194193255813709854) (lf 100617059360903) (lf 100617059360903)) (node (lf 117661167575174) (lf 864791189248278582) (lf 117661167575174) (lf 117661167575174)) (node (lf 1135037413930598604) (lf 108862053597232) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 864776894858919964) (lf 7969885235038023893014) (lf 864776894858919964) (lf 864776894858919964)))))) (node (node (node (node (node (lf 90119) (lf 85767142006812) (lf 8781587010278994346006) (lf 90119)) (node (lf 8486322024707362447522) (lf 7084333437505344225310) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933703852103) (lf 9371810780636921724982) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 138003205521456) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 918829986596020270) (lf 8560226090190170095654) (lf 11476770955)) (node (lf 26941189349391) (lf 7084333443002902364200) (lf 26941189349391) (lf 26941189349391)) (node (lf 123159329734856) (lf 1144026463994495052) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114783959) (lf 1099008061853302892) (lf 17114783959) (lf 17114783959))) (node (node (lf 7748434236364146507923) (lf 116553870327875) (lf 1153040265822011472) (lf 7748434236364146507923)) (node (lf 7986405399) (lf 7379508371979579588652) (lf 7986405399) (lf 7986405399)) (node (lf 1827019) (lf 1130493675819008012) (lf 1827019) (lf 1827019)) (node (lf 3326211) (lf 1153049057083326472) (lf 3326211) (lf 3326211))) (node (node (lf 157234323775510) (lf 7527082315773431414812) (lf 157234323775510) (lf 157234323775510)) (node (lf 12685058221) (lf 9298059828740921819182) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 1130493676490096662) (lf 15638241445) (lf 15638241445)) (node (lf 3457359) (lf 8781623034677966864398) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483101701) (lf 864777994370547742) (lf 747687701318516772) (lf 2483101701)) (node (lf 26940786647049) (lf 819741998834958366) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 9371900852629469298742) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944145) (lf 1130522267014070342) (lf 7449944145) (lf 7449944145))) (node (node (lf 13758472331) (lf 1008905283517022260) (lf 1107994367903711280) (lf 13758472331)) (node (lf 855780147877691534) (lf 7084369471799921393704) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416725) (lf 1135030259721961550) (lf 16443416725) (lf 16443416725)) (node (lf 16577798361) (lf 6051198663690790535176) (lf 16577798361) (lf 16577798361))) (node (node (lf 954862087049461892) (lf 1144037459110920259) (lf 1153052360986968152) (lf 954862087049461892)) (node (lf 1107989974220062870) (lf 8265006130714777223212) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1024077) (lf 1130538755796418572) (lf 1024077) (lf 1024077)) (node (lf 3359007) (lf 972854491231944716) (lf 3359007) (lf 3359007))) (node (node (lf 1843393) (lf 7896071240443822080028) (lf 1843393) (lf 1843393)) (node (lf 8523341871) (lf 7084369478396991160372) (lf 8523341871) (lf 8523341871)) (node (lf 6912794663) (lf 1130534358420930582) (lf 6912794663) (lf 6912794663)) (node (lf 3178857) (lf 7674593213570546450452) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1543577607) (lf 900812295390167080) (lf 7674737337554715590692) (lf 1543577607)) (node (lf 1044928033423917192) (lf 918821190637289502) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679437) (lf 9371864829330008408128) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 1130531063778312272) (lf 16577880275) (lf 16577880275))) (node (node (lf 43433863667727) (lf 1144014369366499382) (lf 140753058463792) (lf 43433863667727)) (node (lf 3691421747) (lf 8265042157312772997160) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164807) (lf 698140414741495816) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719085) (lf 7674584199774221926408) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118209782210711) (lf 7379454319987958022172) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414164371881738282) (lf 8265096202707324796972) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101272273) (lf 1044920335231418382) (lf 15101272273) (lf 15101272273)) (node (lf 3326247) (lf 7674521152677973508110) (lf 3326247) (lf 3326247))) (node (node (lf 95119098552453) (lf 963856087936253980) (lf 95119098552453) (lf 95119098552453)) (node (lf 17248559293) (lf 7822320306140008218676) (lf 17248559293) (lf 17248559293)) (node (lf 13282128667113555558440) (lf 1130531060825522212) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3252619) (lf 1153040261795479572) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 918828887084392492) (lf 9076843009546522525732) (lf 11208417415)) (node (lf 59926672416781) (lf 9371954882630858309662) (lf 59926672416781) (lf 59926672416781)) (node (lf 1504246261309030414) (lf 9298077857433082495048) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 16443547829) (lf 1130534362850115672) (lf 16443547829) (lf 16443547829))) (node (node (lf 1171593) (lf 109956397858883) (lf 8707836089169320017990) (lf 1171593)) (node (lf 7852171285) (lf 9371900844932887904296) (lf 7852171285) (lf 7852171285)) (node (lf 5973401673) (lf 1062934733338279944) (lf 5973401673) (lf 5973401673)) (node (lf 9408965512754617893054) (lf 140746615554056) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 729109) (lf 8264916049926136627228) (lf 729109) (lf 729109)) (node (lf 9224227824150015983770) (lf 819750794927980590) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 891797948303196180) (lf 1990887) (lf 1990887)) (node (lf 3506491) (lf 1153012773601722382) (lf 3506491) (lf 3506491))) (node (node (lf 88858040197222780681601030) (lf 7084306415907579953182) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 8265096207105371308084) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 1130522264866586662) (lf 7315693645) (lf 7315693645)) (node (lf 711654507528044572) (lf 8781397859094644441110) (lf 711654507528044572) (lf 711654507528044572))))) (node (node (node (node (lf 1204357) (lf 1008892084880957468) (lf 8560262110191096102934) (lf 1204357)) (node (lf 1384489) (lf 9371729702649489375262) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 9371846809433940754486) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438094895) (lf 138004547862576) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7453250302387237781643) (lf 1135002771931029550) (lf 8781623047872106397734) (lf 7453250302387237781643)) (node (lf 61026184060943) (lf 7895990182247599030312) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309215443) (lf 9371900864724097204300) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 140753327317100) (lf 16577650871) (lf 16577650871))) (node (node (lf 5704491029) (lf 123151745400899) (lf 8781713142954398154832) (lf 5704491029)) (node (lf 93696104730988573316399126) (lf 7896017206044386557996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056403) (lf 891797947766325260) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 7674512144379207122956) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 8264952078723155656732) (lf 12819095703) (lf 12819095703)) (node (lf 16980091053) (lf 9371864819434403758126) (lf 16980091053) (lf 16980091053)) (node (lf 2007269) (lf 137998776008726) (lf 2007269) (lf 2007269)) (node (lf 3490135) (lf 1153052356020912142) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 86866653634590) (lf 8560036937906308562980) (lf 9463472261)) (node (lf 57727112224777) (lf 9371765731446508404766) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564335817) (lf 9371954895824997842998) (lf 14564335817) (lf 14564335817)) (node (lf 7315726385) (lf 1130533262130511942) (lf 7315726385) (lf 7315726385))) (node (node (lf 10537246853) (lf 1144013272338382900) (lf 1062963868517138480) (lf 10537246853)) (node (lf 1071961176664227982) (lf 7896026211044618059816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 9371909876321398472788) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248887001) (lf 7969660047360073564168) (lf 17248887001) (lf 17248887001))) (node (node (lf 3691175955) (lf 6420178592157042720796) (lf 1153051262549065832) (lf 3691175955)) (node (lf 450613) (lf 900814488709169196) (lf 450613) (lf 450613)) (node (lf 17114603743) (lf 1130485979371716622) (lf 17114603743) (lf 17114603743)) (node (lf 3490079) (lf 7969930265536739541004) (lf 3490079) (lf 3490079))) (node (node (lf 417827) (lf 900805692616146972) (lf 417827) (lf 417827)) (node (lf 12953575583) (lf 7896026217641687826484) (lf 12953575583) (lf 12953575583)) (node (lf 15638257831) (lf 140747891458070) (lf 15638257831) (lf 15638257831)) (node (lf 3342697) (lf 1071938082557001748) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2617368583) (lf 963862690173468712) (lf 7969930278730879074340) (lf 2617368583)) (node (lf 3154485291) (lf 9371864810638310735902) (lf 3154485291) (lf 3154485291)) (node (lf 13758980237) (lf 1135012667535769664) (lf 13758980237) (lf 13758980237)) (node (lf 13724936101522781667380) (lf 1130534362313244752) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 9961593105864873598982) (lf 918839882200670272) (lf 140753326932016) (lf 9961593105864873598982)) (node (lf 12148170899) (lf 7822338313941447966760) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 747682759421771784) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153060609606910140) (lf 1153011673687425032) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 963870386419851410) (lf 8264898035527627112476) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548443) (lf 9371909854331165917228) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 1130534357884059662) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 738668407435853838) (lf 3359023) (lf 3359023))) (node (node (lf 99517413499013) (lf 7896161312436369653788) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369609417) (lf 9371846808334429126708) (lf 15369609417) (lf 15369609417)) (node (lf 15638241449) (lf 1130534359360454692) (lf 15638241449) (lf 15638241449)) (node (lf 3187075) (lf 1153051256911921172) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 963864889196724268) (lf 891803990382477350) (lf 1122313)) (node (lf 95119232770189) (lf 6715389554328785485864) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465229) (lf 1135017065582280776) (lf 5436465229) (lf 5436465229)) (node (lf 139104664330421) (lf 140751985139800) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14026907785) (lf 1008916274136809539) (lf 8781695123058330501190) (lf 14026907785)) (node (lf 103915996881045) (lf 9298167911833444024360) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691792317210438565960) (lf 1098963530357309448) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17249067233) (lf 8707754990291166740488) (lf 17249067233) (lf 17249067233))) (node (node (lf 1302683) (lf 6715398554930970476572) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 7379562416274619760686) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 972862741596012564) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 1062927584633159694) (lf 3408193) (lf 3408193))) (node (node (lf 88859811120685952352403462) (lf 8264898036627138740254) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 9298122882434240004148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127639757) (lf 1130533259983028262) (lf 139104127639757) (lf 139104127639757)) (node (lf 774704902311346204) (lf 972859988790083606) (lf 774704902311346204) (lf 774704902311346204))))) (node (node (node (node (lf 1335431) (lf 1144000075715338268) (lf 8781695096670051434518) (lf 1335431)) (node (lf 57727112241189) (lf 810734799580200990) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 8265060179407863906358) (lf 57729796874249) (lf 57729796874249)) (node (lf 1144045712696983726) (lf 138005084799024) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 24740957888517) (lf 900818892459933748) (lf 9076861025044543668262) (lf 24740957888517)) (node (lf 91277957943850287122169894) (lf 6715425583125804515368) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1744981) (lf 9371954907919625748556) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 1130538762373087342) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117108525670547) (lf 1008922871206674499) (lf 1153055658985029712) (lf 117108525670547)) (node (lf 105015642742935) (lf 7084369473998944649260) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021966727823514) (lf 1044920335097200652) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3178765) (lf 7969669056758351577100) (lf 3178765) (lf 3178765))) (node (node (lf 1302685) (lf 7379517370382741323804) (lf 1302685) (lf 1302685)) (node (lf 4362592311) (lf 1135002771931119662) (lf 4362592311) (lf 4362592311)) (node (lf 7449944167) (lf 1130517865746268182) (lf 7449944167) (lf 7449944167)) (node (lf 3375457) (lf 7969669061156398088212) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 1134993975838007326) (lf 936838887815643172) (lf 10000375941)) (node (lf 7046766601) (lf 7822284265248361283614) (lf 7046766601) (lf 7046766601)) (node (lf 14564270217) (lf 8265042170506912530496) (lf 14564270217) (lf 14564270217)) (node (lf 1657385143260479536) (lf 1130537660177088582) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 13758603405) (lf 900819991971561526) (lf 140751447654448) (lf 13758603405)) (node (lf 3288719405) (lf 7822284270745919422504) (lf 3288719405) (lf 3288719405)) (node (lf 1540295949653041174) (lf 9298167937122211463254) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 140753999036632) (lf 675614714117668872) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 30238650327059) (lf 7526983236581629083676) (lf 9076897092324469669996) (lf 30238650327059)) (node (lf 4362510377) (lf 9371846803936382615596) (lf 4362510377) (lf 4362510377)) (node (lf 17114587295) (lf 1130494775464869902) (lf 17114587295) (lf 17114587295)) (node (lf 3227941) (lf 1153040261258608652) (lf 3227941) (lf 3227941))) (node (node (lf 1466531) (lf 9371846795140289593372) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 7379562419573154644020) (lf 17114325175) (lf 17114325175)) (node (lf 16577781959) (lf 90170355744804) (lf 16577781959) (lf 16577781959)) (node (lf 3457393) (lf 1153030366190682132) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4765048839) (lf 1144006675268616232) (lf 9002947946860493013028) (lf 4765048839)) (node (lf 11745452171) (lf 1144001175227056158) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 9298113881832055013440) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662549) (lf 1130538760359821392) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745222791) (lf 963875879145463872) (lf 7969930297422576746566) (lf 11745222791)) (node (lf 16308920467) (lf 9371864816135868874792) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571222) (lf 891797947497889800) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210015244697662) (lf 8560036922513145774088) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1543675913) (lf 6641602571436743295004) (lf 1543675913) (lf 1543675913)) (node (lf 1564827) (lf 7527082325669036064814) (lf 1564827) (lf 1564827)) (node (lf 843811) (lf 140754333843470) (lf 843811) (lf 843811)) (node (lf 3522863) (lf 8560027918612425900046) (lf 3522863) (lf 3522863))) (node (node (lf 8412526040113757855906) (lf 8265105201110486532124) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369674957) (lf 8265060178308352278580) (lf 15369674957) (lf 15369674957)) (node (lf 16040960235) (lf 140754334023716) (lf 16040960235) (lf 16040960235)) (node (lf 3416479) (lf 738672805482364950) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13490004103) (lf 1135001675037114412) (lf 1062940778772693030) (lf 13490004103)) (node (lf 130303739076749) (lf 774711500119310376) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 8265105225299742343240) (lf 5436448841) (lf 5436448841)) (node (lf 69826975031351) (lf 1071984265065775208) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1204243) (lf 1144024264971190339) (lf 1153051260267364422) (lf 1204243)) (node (lf 1098981675319574692) (lf 7379481350381815316524) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123709622509769) (lf 140747891343368) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249050817) (lf 9076734907762302648328) (lf 17249050817) (lf 17249050817))) (node (node (lf 33537050976269) (lf 783712102304301084) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107765) (lf 7896071250339426730030) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 1062934734143586324) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 7674737325460087685134) (lf 3547567) (lf 3547567))) (node (node (lf 100616656707719) (lf 7379472335485979164702) (lf 100616656707719) (lf 100616656707719)) (node (lf 118210990497927) (lf 9372080995515052818484) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127590573) (lf 1107976778201088038) (lf 139104127590573) (lf 139104127590573)) (node (lf 819744752848519196) (lf 1107967979624464406) (lf 819744752848519196) (lf 819744752848519196))))) (node (node (node (node (lf 729663413244969092) (lf 810737553727979550) (lf 9076861016248450646038) (lf 729663413244969092)) (node (lf 2751782921) (lf 9371756724247253647390) (lf 2751782921) (lf 2751782921)) (node (lf 15638012103) (lf 963870381587415094) (lf 15638012103) (lf 15638012103)) (node (lf 1144045712696983726) (lf 17181925424) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9887797112474035109892) (lf 98961281540148) (lf 1044943972181000240) (lf 9887797112474035109892)) (node (lf 131403384971431) (lf 7822230227550390878248) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916693) (lf 1135023662652096590) (lf 14295916693) (lf 14295916693)) (node (lf 16577896681) (lf 140754334695542) (lf 16577896681) (lf 16577896681))) (node (node (lf 117110136348821) (lf 1135024762163740739) (lf 1153049062452035672) (lf 117110136348821)) (node (lf 855784546461073558) (lf 8264961094718503436332) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794653) (lf 1071941932861472780) (lf 794653) (lf 794653)) (node (lf 3244303) (lf 7969732107153134878732) (lf 3244303) (lf 3244303))) (node (node (lf 1843359) (lf 7379562406379015110684) (lf 1843359) (lf 1843359)) (node (lf 4228309039) (lf 8265105211006091182126) (lf 4228309039) (lf 4228309039)) (node (lf 7449927751) (lf 1130531059885998102) (lf 7449927751) (lf 7449927751)) (node (lf 3514795) (lf 7305649324896429572116) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 810740302842593320) (lf 1071946878650023972) (lf 1220741)) (node (lf 128104447385737) (lf 9371810767442782191646) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 7822338327135587500096) (lf 15772262603) (lf 15772262603)) (node (lf 7986913395) (lf 140754334302278) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552835717) (lf 1008906378532118582) (lf 1108004263508508720) (lf 112711552835717)) (node (lf 3288703017) (lf 9371810772940340330536) (lf 3288703017) (lf 3288703017)) (node (lf 122610110881991) (lf 1130480481410842632) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056435) (lf 8707538817509052563464) (lf 2056435) (lf 2056435))) (node (node (lf 118208171532435) (lf 9371657643955939688476) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405158271735988264) (lf 954857684640317484) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 141302345490641) (lf 1130512367651176462) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211559) (lf 7674512145478718750734) (lf 3211559) (lf 3211559))) (node (node (lf 88255274414894044227608610) (lf 8265060165114212745244) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9371810785588483047582) (lf 8265006135112823734324) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1908841) (lf 1130517866685792292) (lf 1908841) (lf 1908841)) (node (lf 3277173) (lf 9076734914359372414996) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13355786375) (lf 864785697394393132) (lf 8707836070477622345764) (lf 13355786375)) (node (lf 1417261) (lf 8265105202209998159902) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 9371909865326282195008) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549861) (lf 1130531064315183192) (lf 16980549861) (lf 16980549861))) (node (node (lf 783713206178758790) (lf 1135012667535679552) (lf 9002947965552190685254) (lf 783713206178758790)) (node (lf 7852171315) (lf 1144006672785195048) (lf 7852171315) (lf 7852171315)) (node (lf 1777753) (lf 972862740790706184) (lf 1777753) (lf 1777753)) (node (lf 9445881521099734106334) (lf 936823494652854280) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5972877321) (lf 7527046286976412385308) (lf 5972877321) (lf 5972877321)) (node (lf 2056371) (lf 9297969756748374245422) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 1130493676355878932) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 747675606690611214) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 9371954881531346681884) (lf 1368103) (lf 1368103)) (node (lf 116561924391044) (lf 1008905279020580916) (lf 116561924391044) (lf 116561924391044)) (node (lf 16040943787) (lf 1130512369261789222) (lf 16040943787) (lf 16040943787)) (node (lf 3441023) (lf 8560027923010472411158) (lf 3441023) (lf 3441023)))) (node (node (node (lf 900812293645844612) (lf 819750800632234030) (lf 7674737338654227218470) (lf 900812293645844612)) (node (lf 1062952877763674252) (lf 9297933724652820332584) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085556937) (lf 9372081006510169096264) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783987) (lf 1108013062084804712) (lf 17114783987) (lf 17114783987))) (node (node (lf 12013707411) (lf 1008918473160097859) (lf 8707836094666878156880) (lf 12013707411)) (node (lf 1098981675319459988) (lf 8264925065921484406828) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14564368585) (lf 1130484879725854732) (lf 14564368585) (lf 14564368585)) (node (lf 3187075) (lf 8781623031379431981064) (lf 3187075) (lf 3187075))) (node (node (lf 12684861581) (lf 9297942725255005323292) (lf 12684861581) (lf 12684861581)) (node (lf 12953559221) (lf 7527172397661583638574) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 1130538756333289492) (lf 7852564517) (lf 7852564517)) (node (lf 3260743) (lf 7969930266636251168782) (lf 3260743) (lf 3260743))) (node (node (lf 127005875364007) (lf 7895981169550786134046) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457260597382) (lf 7822284278442500816950) (lf 126457260597382) (lf 126457260597382)) (node (lf 1135037413930598572) (lf 138001997414448) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 900805692213190684) (lf 8560181045397803286550) (lf 900805692213190684) (lf 900805692213190684)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954848888547205148) (lf 9002947939163911618582) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 7379481342685233922078) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 900819986267308086) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523735119) (lf 127553751547952) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624254603) (lf 95668451000366) (lf 8781587019075087368230) (lf 13624254603)) (node (lf 26941189316623) (lf 7379481348182792060968) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 7896161338824648720460) (lf 14430150867) (lf 14430150867)) (node (lf 17114783927) (lf 1130537662727225452) (lf 17114783927) (lf 17114783927))) (node (node (lf 1220629) (lf 117653516173347) (lf 8707908152260916215888) (lf 1220629)) (node (lf 65424633258023) (lf 7527082324569524437036) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056415) (lf 747682759690207244) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 9076861008551869251592) (lf 3449251) (lf 3449251))) (node (node (lf 157234323775502) (lf 810733700068573212) (lf 157234323775502) (lf 157234323775502)) (node (lf 12685058205) (lf 918829986730311726) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 747682760361295894) (lf 16443613413) (lf 16443613413)) (node (lf 3539279) (lf 1153040261392826382) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1409392645) (lf 900806791724818462) (lf 7305658340891777351716) (lf 1409392645)) (node (lf 57727649128485) (lf 7822239229252087496734) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906183) (lf 8265105215404137693238) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944113) (lf 1044943975603830854) (lf 7449944113) (lf 7449944113))) (node (node (lf 95118293049483) (lf 1008905279020490804) (lf 140750776483888) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 7379517376979811090472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098997070630109332) (lf 1144037459110920270) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17248985321) (lf 666607514862911496) (lf 17248985321) (lf 17248985321))) (node (node (lf 954862087519248516) (lf 1144052852273938499) (lf 1153055659521900632) (lf 954862087519248516)) (node (lf 9076653868811560468630) (lf 9298023798844391161900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 630813) (lf 140747891376140) (lf 630813) (lf 630813)) (node (lf 3408159) (lf 140746883989516) (lf 3408159) (lf 3408159))) (node (node (lf 123158188507292) (lf 8265006121918684200988) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523341855) (lf 7379517383576880857140) (lf 8523341855) (lf 8523341855)) (node (lf 16040927463) (lf 1130537656955863062) (lf 16040927463) (lf 16040927463)) (node (lf 3211625) (lf 891794094777827348) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617319431) (lf 918826693899681832) (lf 7969885242734605287460) (lf 2617319431)) (node (lf 127554691580040) (lf 7822338308443889827870) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928820162573) (lf 954868679756595264) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224480056519836713138) (lf 1062963871671484496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961448981879698046982) (lf 900825489529700416) (lf 1071986461069115440) (lf 9961448981879698046982)) (node (lf 3691405331) (lf 9298059825442386935848) (lf 3691405331) (lf 3691405331)) (node (lf 118211661586583) (lf 1130485978969063432) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975724) (lf 7969732104954111623176) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 118209782145159) (lf 7527028272577902870556) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 9298113870836938735660) (lf 1564861) (lf 1564861)) (node (lf 17248821465) (lf 1130531059349127182) (lf 17248821465) (lf 17248821465)) (node (lf 3375405) (lf 8781325797102559870990) (lf 3375405) (lf 3375405))) (node (node (lf 125905692598437) (lf 1008892084881047580) (lf 125905692598437) (lf 125905692598437)) (node (lf 140750441922748) (lf 7896107282434980642868) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257865) (lf 1062939682415673380) (lf 15638257865) (lf 15638257865)) (node (lf 3277175) (lf 1153049057888632852) (lf 3277175) (lf 3277175)))) (node (node (node (lf 13355901063) (lf 94568939372588) (lf 1153049058962374692) (lf 13355901063)) (node (lf 59926403915789) (lf 9372080983420424912926) (lf 59926403915789) (lf 59926403915789)) (node (lf 1504262754050629646) (lf 9371864833728054919240) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 16443416757) (lf 1130537661385048152) (lf 16443416757) (lf 16443416757))) (node (node (lf 14026924169) (lf 954873077803057219) (lf 8781623065464292442182) (lf 14026924169)) (node (lf 64324987297813) (lf 8265105207707556298792) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288981) (lf 1130533257969762312) (lf 6510288981) (lf 6510288981)) (node (lf 17249067261) (lf 7674737322161552801800) (lf 17249067261) (lf 17249067261))) (node (node (lf 729097) (lf 9297933718055750565916) (lf 729097) (lf 729097)) (node (lf 1548349) (lf 7896026214343152943150) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 1130512368053829652) (lf 1892515) (lf 1892515)) (node (lf 3522875) (lf 936826793187737614) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120685952419553314) (lf 7379454321087469649950) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 47834058006599) (lf 9298113875234985246772) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389501005) (lf 1044926383417786406) (lf 8389501005) (lf 8389501005)) (node (lf 756694358065217564) (lf 1153012774138593302) (lf 756694358065217564) (lf 756694358065217564))))) (node (node (node (node (lf 1335429) (lf 1134996726765027356) (lf 8707836062781040951318) (lf 1335429)) (node (lf 26940786663461) (lf 7084360459103108497438) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 918834384776822838) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773485231) (lf 130852286480432) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155085) (lf 819754099167117364) (lf 1153040263003439142) (lf 1155085)) (node (lf 25841409253391) (lf 8264925063722461151272) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 8265105227498765598796) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421687) (lf 140754334613612) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5704687637) (lf 138546787237955) (lf 9076861048134287851600) (lf 5704687637)) (node (lf 100617327796375) (lf 8264952087519248678956) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728667) (lf 936833944040112140) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 6051207673089068548108) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 9297969746852769595420) (lf 14966579351) (lf 14966579351)) (node (lf 16980091037) (lf 954858784151945262) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 891797948437413910) (lf 16443547813) (lf 16443547813)) (node (lf 3539287) (lf 6124994653782087483412) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10000343173) (lf 954849988058832926) (lf 8707610890496253411364) (lf 10000343173)) (node (lf 3288670217) (lf 7379562407478526738462) (lf 3288670217) (lf 3288670217)) (node (lf 15638077641) (lf 7527172407557188288576) (lf 15638077641) (lf 15638077641)) (node (lf 7315529777) (lf 1071965573368102982) (lf 7315529777) (lf 7315529777))) (node (node (lf 11610988677) (lf 1144013269854871604) (lf 1071971067906097200) (lf 11610988677)) (node (lf 8781505959233624260750) (lf 8264961092519480180776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254295) (lf 9298167936022699835476) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753999134952) (lf 8781316786604770230280) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 3691241495) (lf 6641539521041959993372) (lf 1153052362060709992) (lf 3691241495)) (node (lf 4362526761) (lf 7822320301741961707564) (lf 4362526761) (lf 4362526761)) (node (lf 15101321375) (lf 738675560569667598) (lf 15101321375) (lf 15101321375)) (node (lf 3522847) (lf 8707800028486463782924) (lf 3522847) (lf 3522847))) (node (node (lf 1351843) (lf 7896107269240841109532) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 8264961099116549947444) (lf 17114341567) (lf 17114341567)) (node (lf 16577847527) (lf 140754333909014) (lf 16577847527) (lf 16577847527)) (node (lf 3457387) (lf 1098959680723877908) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4764852231) (lf 1008898686447255592) (lf 8560226089090658467876) (lf 4764852231)) (node (lf 11745468587) (lf 954849988058923038) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 1144019866924728384) (lf 130305886871693) (lf 130305886871693)) (node (lf 13724904574675183108148) (lf 1098992668690514000) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10671480971) (lf 105558351306816) (lf 1099009158747635760) (lf 10671480971)) (node (lf 16308936883) (lf 7896125290236420390952) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 1130494775062216712) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548161054703804) (lf 747672308155727880) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 963870385950048390) (lf 9297915703657241051164) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056381) (lf 9298167914032467279916) (lf 2056381) (lf 2056381)) (node (lf 942181) (lf 1107970730014720014) (lf 942181) (lf 942181)) (node (lf 3408175) (lf 7305649321597894688782) (lf 3408175) (lf 3408175))) (node (node (lf 125906229502117) (lf 8265096193911231774748) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758963845) (lf 918833285265195060) (lf 13758963845) (lf 13758963845)) (node (lf 15638012073) (lf 1098968479434702884) (lf 15638012073) (lf 15638012073)) (node (lf 3219847) (lf 1153052356423565332) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899282953) (lf 963864884029186092) (lf 936839987327270950) (lf 4899282953)) (node (lf 130303739125925) (lf 7084324435803647606824) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 1144024264971239496) (lf 53331750412361) (lf 53331750412361)) (node (lf 134705544077493) (lf 140754334449752) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1712269) (lf 1135017068199903304) (lf 9076843028238220197958) (lf 1712269)) (node (lf 134702859460773) (lf 9371954888128416448552) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709622509781) (lf 1130537656016338952) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249067201) (lf 1153030365385375752) (lf 17249067201) (lf 17249067201))) (node (node (lf 1269907) (lf 7084333436405832597532) (lf 1269907) (lf 1269907)) (node (lf 8389140541) (lf 7527136368864564609070) (lf 8389140541) (lf 8389140541)) (node (lf 1089999768121016482) (lf 1130522263658627092) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3473729) (lf 1071934784022118414) (lf 3473729) (lf 3473729))) (node (node (lf 100617059377319) (lf 6641602572536254922782) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 9371909858729212428340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639725) (lf 1071947981182058534) (lf 139104127639725) (lf 139104127639725)) (node (lf 783712101566103580) (lf 1044917583901753366) (lf 783712101566103580) (lf 783712101566103580))))) (node (node (node (node (lf 1204363) (lf 756694358199435294) (lf 9076843001849941131286) (lf 1204363)) (node (lf 3288670247) (lf 7822230222052832739358) (lf 3288670247) (lf 3288670247)) (node (lf 57730333745161) (lf 9298077847537477845046) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407344877742) (lf 135250333057072) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 42333143932933) (lf 900818886352986164) (lf 1153052357631524902) (lf 42333143932933)) (node (lf 91277957943850287122169870) (lf 7084360464600666636328) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610133) (lf 9372081008709192351820) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805189939383) (lf 140754334629998) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117110136283283) (lf 1135023662652096579) (lf 8707908156658962727000) (lf 117110136283283)) (node (lf 135802505322663) (lf 7527091331768779194412) (lf 135802505322663) (lf 135802505322663)) (node (lf 794709) (lf 1130531059214909452) (lf 794709) (lf 794709)) (node (lf 3195149) (lf 738667307924226060) (lf 3195149) (lf 3195149))) (node (node (lf 12953313437) (lf 7527091322972686172188) (lf 12953313437) (lf 12953313437)) (node (lf 4362592303) (lf 8265096203806836424750) (lf 4362592303) (lf 4362592303)) (node (lf 7986815079) (lf 972862741730230294) (lf 7986815079) (lf 7986815079)) (node (lf 3440993) (lf 1153003977911222292) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 1144001175226966046) (lf 972867685371478052) (lf 11074117765)) (node (lf 92919941079177) (lf 7896071241543333707806) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638012041) (lf 9298059838636526469184) (lf 15638012041) (lf 15638012041)) (node (lf 1657385143260282928) (lf 1107994370387132486) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 13758734477) (lf 918834384642531382) (lf 1044953867785797680) (lf 13758734477)) (node (lf 3288719401) (lf 7896071247040891846696) (lf 3288719401) (lf 3288719401)) (node (lf 1540295949585793046) (lf 9371954913417183887446) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 140753864818904) (lf 7305586267904576503816) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 47830836371475) (lf 7822131141761518780444) (lf 1153056760375722092) (lf 47830836371475)) (node (lf 532533) (lf 918828887218683948) (lf 532533) (lf 532533)) (node (lf 1144037465621446814) (lf 85221681004558) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3260709) (lf 1153049057351761932) (lf 3260709) (lf 3260709))) (node (node (lf 1351717) (lf 918820091125661724) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 7527136372163099492404) (lf 12819226783) (lf 12819226783)) (node (lf 16577781927) (lf 137999715532836) (lf 16577781927) (lf 16577781927)) (node (lf 3482023) (lf 7969930269934786052116) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 783720904101576748) (lf 9076734923155465437220) (lf 9597689991)) (node (lf 15772016811) (lf 8265096195010743402526) (lf 15772016811) (lf 15772016811)) (node (lf 15906480269) (lf 9371900858127027437632) (lf 15906480269) (lf 15906480269)) (node (lf 16443662517) (lf 140751448268880) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745353871) (lf 1008911880586788928) (lf 8560226107782356140102) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 954855485617061928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076770979996205891734) (lf 1130512367248523272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210015244632126) (lf 8707610875103090622472) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 188437) (lf 6715389547731715719196) (lf 188437) (lf 188437)) (node (lf 2056383) (lf 810743595673223214) (lf 2056383) (lf 2056383)) (node (lf 942115) (lf 698140415546802196) (lf 942115) (lf 942115)) (node (lf 3424567) (lf 8781388847497343172622) (lf 3424567) (lf 3424567))) (node (node (lf 8412490009117514285188) (lf 9298122869240100470812) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295867525) (lf 9298077846437966217268) (lf 14295867525) (lf 14295867525)) (node (lf 15906726091) (lf 91269867372582) (lf 15906726091) (lf 15906726091)) (node (lf 3359103) (lf 7305649325995941199894) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11342520453) (lf 1135001672419401772) (lf 1098969576328527910) (lf 11342520453)) (node (lf 846771849111306380) (lf 7822194198753371848744) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223437) (lf 9298122893429356281928) (lf 6510223437) (lf 6510223437)) (node (lf 13798732086116386390102) (lf 1130534363923857512) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1543675923) (lf 112155421147203) (lf 1153052359779008582) (lf 1543675923)) (node (lf 1098981675319574676) (lf 783720898397323308) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101272279) (lf 140754333794312) (lf 15101272279) (lf 15101272279)) (node (lf 17248821441) (lf 1153035862943596552) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279055281468375052) (lf 7822203199355556839452) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4094009373) (lf 8265006131814288850990) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 1071941933398343700) (lf 7047258149) (lf 7047258149)) (node (lf 3162439) (lf 7969885230639977381902) (lf 3162439) (lf 3162439))) (node (node (lf 127005875314855) (lf 7527046288075924013086) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023044231) (lf 7379562420672666271798) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307497500845) (lf 1130538757541249062) (lf 130307497500845) (lf 130307497500845)) (node (lf 819740898585133084) (lf 140747555078166) (lf 819740898585133084) (lf 819740898585133084))))) (node (node (node (node (lf 1089541) (lf 810734798842003486) (lf 1153051257046138902) (lf 1089541)) (node (lf 7046766631) (lf 7084369466302363254814) (lf 7046766631) (lf 7046766631)) (node (lf 13490512009) (lf 1008906378532208694) (lf 13490512009) (lf 13490512009)) (node (lf 7449976937) (lf 936857584546742342) (lf 7449976937) (lf 7449976937))) (node (node (lf 9887797121270128132100) (lf 954862087988478004) (lf 1062958370958917680) (lf 9887797121270128132100)) (node (lf 105015105872015) (lf 7896017203845363302440) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443449557) (lf 1144030862041055310) (lf 16443449557) (lf 16443449557)) (node (lf 16577896665) (lf 7674476113383164837896) (lf 16577896665) (lf 16577896665))) (node (node (lf 810733704834072708) (lf 1144031961552699459) (lf 8781713147352444665944) (lf 810733704834072708)) (node (lf 1107989974220161190) (lf 9297978762848117375020) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 696397) (lf 1130534357749841932) (lf 696397) (lf 696397)) (node (lf 3424531) (lf 8560027917512914272268) (lf 3424531) (lf 3424531))) (node (node (lf 1581213) (lf 7527136358968959959068) (lf 1581213) (lf 1581213)) (node (lf 4228309023) (lf 9371909855430677545006) (lf 4228309023) (lf 4228309023)) (node (lf 7449927719) (lf 1062934734277804054) (lf 7449927719) (lf 7449927719)) (node (lf 3539297) (lf 7674584206371291693076) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1351813) (lf 819747494782369827) (lf 1098968476816900132) (lf 1351813)) (node (lf 92919873962120) (lf 900806792127774750) (lf 92919873962120) (lf 92919873962120)) (node (lf 13758980235) (lf 7896125303430559924288) (lf 13758980235) (lf 13758980235)) (node (lf 16577896691) (lf 972891879123910736) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552966797) (lf 1135007172595253302) (lf 140751984590896) (lf 112711552966797)) (node (lf 4362477613) (lf 900812289685913640) (lf 4362477613) (lf 4362477613)) (node (lf 135804250415303) (lf 698136016694919176) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056427) (lf 1153003977105915912) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145171) (lf 6346436651858344083484) (lf 118209782145171) (lf 118209782145171)) (node (lf 499755) (lf 963864884029276204) (lf 499755) (lf 499755)) (node (lf 15101321425) (lf 936833944174329870) (lf 15101321425) (lf 15101321425)) (node (lf 3227943) (lf 6051207674188580175886) (lf 3227943) (lf 3227943))) (node (node (lf 88255274378863047984037892) (lf 9298077833243826683932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 9298023803242437673012) (lf 1581121) (lf 1581121)) (node (lf 7047274569) (lf 972867689868099620) (lf 7047274569) (lf 7047274569)) (node (lf 3342709) (lf 1153035863748902932) (lf 3342709) (lf 3342709)))) (node (node (node (lf 10134610055) (lf 900814494413422636) (lf 1153040262869221412) (lf 10134610055)) (node (lf 26941055131661) (lf 9298122870339612098590) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028331806735) (lf 9298167925027583557696) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980549845) (lf 1062968269717995608) (lf 16980549845) (lf 16980549845))) (node (node (lf 9597722761) (lf 1144019866924638272) (lf 9076734941847163109446) (lf 9597722761)) (node (lf 64324987412517) (lf 7896161319033439420456) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401685) (lf 1130522262853320712) (lf 5973401685) (lf 5973401685)) (node (lf 9445881521099734106302) (lf 972852292208689160) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 729111) (lf 774704903049543708) (lf 729111) (lf 729111)) (node (lf 1400987) (lf 9371756733043346669614) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 747682760227078164) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 7674593210272011567118) (lf 3391803) (lf 3391803))) (node (node (lf 30239724216359) (lf 9372080982320913285148) (lf 30239724216359) (lf 30239724216359)) (node (lf 125358017413252) (lf 1135006070466002996) (lf 125358017413252) (lf 125358017413252)) (node (lf 9224444023324234301610) (lf 936839992360697894) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473791) (lf 1153011674626949142) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1138699) (lf 864786796906020910) (lf 8560181054193896308774) (lf 1138699)) (node (lf 8707709974640019669132) (lf 9371720700947792756776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432137) (lf 954875276826361932) (lf 14027432137) (lf 14027432137)) (node (lf 16577880279) (lf 1130538761970434152) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 1135019267223158860) (lf 8781623070961850581072) (lf 14161191059)) (node (lf 1499191) (lf 9297942734051098345516) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 698140415009931276) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 1153040260990173192) (lf 3195139) (lf 3195139))) (node (node (lf 846763051944411276) (lf 9371729701549977747484) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 900815588220796974) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 140747891441684) (lf 15906709733) (lf 15906709733)) (node (lf 3293511) (lf 8560226076996030562318) (lf 3293511) (lf 3293511))) (node (node (lf 127005338427527) (lf 8264916051025648255006) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575462789254) (lf 7896071254737473241142) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1067481769849749676) (lf 114359611818032) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 900809546141335580) (lf 1153030366324899862) (lf 900809546141335580) (lf 900809546141335580)))))))
set_option maxRecDepth 524288 in
private def p37635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185a979c50b0a0a1342978d02901ca40d47a88217050e2a9c543925507624bbe1ac82a4a5db0d2c15252eb860207aa974c45707c54b7e01c92dea5cf4a8c94a9235835648d2939c5ab084e49ca972c56700394b8e1e4830b24fe4ad494ad2950efd4b862bf8039083a4b7e22b83dea5bb113428a52db898a145296cc4c3029d4b5e33e856ea5ab0124951431186220c5c1b252d38316494a104c1b104114b463dc92cf8f9a1f02966d0550d4e4162965c15d20994b260d58047246b168c91a52c78baa17fa962c5d50c2d4abe02492af0d4a01c482b871106061e4c3a192b4a587169c30b52c189520bfc0a752bf8996145295ed2a120ad4aee36d8618a573095c1b252b7a09e4acc94552ad807a4ab295ac1ab0b4a07aa959c6ad20b14abe00f8023255d4ac60388155003e4abe7cf84a10b064ab621983e0a5570a1c0f452a985060372953c77f252a07a2952c179006a47ea951c3c90b4212ac1f752a18d42416294fc63d0cf54a76004858d093e0f8294dc00900264a662508120a52f056c7ec52958f261d0a949c5730b894a462d786990ad21872947d2090f494a3614481e8a517059c82644d9883e483a26bc4d70a061362944c06923314a1e24384d4a50b18fc2c6856ea507163424f9210a4db0c2c9365281804a008478d527f8b4212c41f7527d831e494a93dc7930e2149e602c807c864b16d402e83fe86470c8c1a88324a3ff06a48ff526d835649b293bc2830c3149d60d5828703d2031c3e2c73f0e3b1f1438e527389820ffa938c00d00120522937c009029549b62cd805103d549ae03183fc85fb1a14343814c85f30bf41a482f8a4d30e9c933c6d524cb45340c2478d80d21e32931c4bf07f105461b7836906d62c420a6c151002605328e9c68723a5180e07d811e8c03180c2ae8600a4c30d3c1a386e90dc51d2e3db874aa4bf16642e2525d849a0a5a92dc59103b5496618d8240a4af127428a420b87660edc105525587620c72929c0fb029545768ae8296a4a31da43d6524f8b1245f2926c5990b3641f20dfc1a90052099c0df524b81f60492924c11d05ed491e07d80830039491685690af0c3e42aa921c1b1248316dc105523f8756462a3b3c7e3068a1dd43b347578fba1f2c3ab523d8912191a91dc77924731f3c3dd52378366094400e521b8092486a91ac30303d548ce00a856ea46316941f6c3c907d948be1e4805507dd48b639b87bd8f621ef2915c2cb06c948a61a6835f04ed489e01e8120a44b06c42d9856ea447186c38652218932484290fc0710e671ccc3e7870ea43b186c3d24789a4121e2290dc3c907da486603887770f9a1c3290bc415080e335a90ac24f0549484e1708d7aa42310d4907c03307c119162b786bd0c8a1452906c36f0d850fa61e483e8a4171cc4904c7cd0eed481e1818aa6a40b06a40df5203854a185a320c6bd0c81480638c87348c83190428a51ff85c215dc01581c0a3fb19b436551fb81f604828fcc53507761b8a8fbc6bb0a621a5437051f5873e04bc0c251f3874603140c351c7872e471a8f8c6690cb215ba378c79b0f3a1dc2366c6bb075e14b437886e10b5e0e0c36691ef8baa049a8f5c52d23d547b635c865f0d9d47ae35d86f123d30ebc37151e7896a47963838728824f1ae436586cd0c7e161c2b741238246003409351e3807a0f72380c0070e021bfa8f0c5db0885477e35d867d0dc2140c32351dda2961e52390c7cb0e41476e1dc86e4a3b3160c1ed51d78b0a08e42e851d58aee06fa8e9c3b50dbd474624d8514a39f0b4c1b251cd8cce1aca8e5c2cb063d472601e8124a38f0dbc1e051c5802e052a8d3c16b234d470e07d814e8dcb1aec37251c1835e00fc00e51bf890e14528dec41d235946ee1278276a37335346a58514a36f46cc3d351b58b2200fc1ef51b38f9e1cca8d8c4c108420fea8d7c423235b16ac1fe51ab898210841ff51a981fa0d92046c17101191e463d88790a34f14541a7817ea34b16c4321c5b9054d0bae175858f0c8619c28c7c01702a51c968c78724a347181415551a188ca467e384872aa2bf162c2ff4785a2be1e128cec5d50c25466e35d820b0b6616dc37251998b720ff28cbc5b7041146560d8820aa32704040a4519181f605223c1c783231f1f643ca518d8236045400e518b849e0aaa8c4c5b90801461e0d885b90415461637686ef0dce317a38cc7c50e31460e3ec8782a3031ae4366478d8b720822384c7090f091d263ea87488f171e743c647078e0e1e2a8bfc37f22d51b7e35d86dea2fb17542fe47d78fae18da8bdc5af0c2545e612782a6a2ef093c2fb81c704f145d62b285690c2545ce2ad855d0c251f5e3eb87d90f6545c631b87b58e121ed28b7c32706b20aba8b6c1b3036a0d928b5c24f04f945063039140a2d310fc28a51678d720e342fc86cea2cb070c1c28276a2c70b2c8b0c24f070a0d923d0c58d07c11dce398861b8f9a1cea30cc6190ac6186a385c70b0ee51d5638587548dfb1bf43d08558a2bb457436b515f8f6e1f7a8aec7df0ea31edc3a8474d8fb21d328adc0fb0039456624384a68fa71f543e951578ed645563ec8724a2a7181c8a8c3a7229f1b5c0c3914d8fc21cb63ce872ca2971f643eb514986920c7a8a3c7df0e121e142335145870e0bd28a1c38504f145061cd86d7227f0f0489ec7d70fb21daa89dc3990309) (ReplayFast.packedGroup 6 0x6fa8d5c0552461465e2969260a30f08ac8ff51638d7647a28a2c0672361416603391aaa0af16b48eb410582de0412323c6bd0c8d096e0d9825a8dbb1aec36e46e18d761b82371c6bb0dc5081e0d88206840b06c4102417f82d605fa0edc1af03b507660d781d883ab06bc0ea41d7835e075a101c1b10405177e35f85de8d971ae436546c98d721b22363c6b90d8d0b5e0da82d683a706bc0e9419382da064a367c6b90d9d414e0329196a0a316d4931504f876a47da826c6bb23f141160349186a06b013c02a8f4a9ea3114c1ef428186b20d4c18f41eb850241140f5804f1ea13f6624384d085030a0420f87ac85031eb4140805907fa16c47ec90529ea34cac7a85029819e00727ecd035209d1bfe32f86f885031eb47ec86ff00b60a040728f51009646640f542819fb2057c82687ad08524144029904484f709ec1a582808f83107c1fe46ff9fb240a402890568aaf1e9c3d287cf0f9a1bfc3e080070aae19ea82bd0512566413282ac033083e01f2828c7ad03d6413c8289053206b189c81a5051885201743bbc5b107f90c9621484bf06491c6e2ea85fa831b0c640c6814883d71ddc82692ff0f5a1c6c8279035043645147ec8059208a16643bb904d0816189c829802f01f607ac3e687a50b8a4a4c98d90590ae2414482a86c50baa12942fe812525d2415a8a2c77725f93e7e2c492de9b7b0ec48b14777a06a1c6c0ee904f0f5a16f41208777080600cc997932920a23f642c4815725160f823bbc71b208a1eb49588f9f02ae4ca47ec471ba09e41143d68dbd2052016c38d8403081641340199283206a1ddc7cf81571fb2416435186270c5a414c82885d50b12488491283e10c8e13cc1878101029d1dde3d68033209e12841f085890c5a414238dd0290e363e7c3bb904d02be4ccc7ec5057870a3c6e91b82768eef40d498e87768f7703ec9984777a0ae416482283c91f3e4abc827823124be1e943e6877724fe3f642cc83ef09521eb402d80fb029e0c3c17f87c1005e1aa482a863d0cf21eec96584fd23f6451409247bba09e41142cc83c91f3e4abc118925f0f4a1f343bb83ef09521eb402d8fd901f6053c0f786d1208a1eb40728f51261a1864829471ba0521eb402d9045209e055c0b28fd9209a4b043dd9241232e0c6c2618283041a053492f818103161e947a887cd01d61c6c9888f1aa5831eb48278575250641523ddd03520ae413c118905902ca413482790450b320f243d686a90a8e41542ba82e5263618f43d387a50f9e1f343dd87770c9e0fbc24a84a9086a14023a2c7690e891cee10f92ea83d706ac1e4873b0eee07ac96083eea66f12a40a75335832a4642999d04d208a03ec999877f0f261eac81a904f08161664118925f26364a4c313857120aa414482984a50baa472432b9224a6671eb402d904f081616641e483ef254612a482b93318636053a997c62d209d4cb621f8458a5634abc3d6904f0b32087c2e287a50f9a1cec9758fd900b203ec95852af8f5a15c4957532b81ca1eb2994c033086a49e233bc54f0ced4c9e29891daa64b087c91a921d0b89465e0d8831b232d05f60be80c09d8b0f2476246418c82145408184928f5b1eb481a5323835607aa975c1ab0b364baa974c03925d14a9e0d5930d05264a9a920c06503620c6c92052e9a09e166492f92930ae24ba48285321807a007294bc179023d3b1625683ee8f5b3b140b387aca51b06ac94647ad8f5a413476292970f5a3b140ad8fd900ce100482785b10c4e414a98fc59b25554a5e2609296a503018c20047ad9d8a05848268ec5208a056c7ec8049209e103c1198f9f09424a9494080710e261da43d6931b20aa1aa482c531d8d46416298dc57524bd4b6e2ea86db0c254ab62eb85148e231e4c3888070a54301a48c45251a4a21c4a264c4c925b549ce0339272a4c7019c26783fea09f4a8482785ab24c6100c95692cd80ba0ff295bc40307f94ab695b8ec4a5434ab476292a1259a4132950d2a1255a3b1402d902900b23f6418090450b4a010482786a50d56415c82a84b10c7a19ec3e387b10e824c1c10b9034a55b4114931904f081a41343ec92aca59b4a8402c92b382be3f62950d045256640d4931904d209e100c2068ec5263240a402a85a5042e4a8482b84ab060648d43a287690f9219ec31e92cca5434a84827531980664c5e11d807ca5674acc8275315806601f2989c7cd0e354c4604080c6a5b3005c06e52cb805e01f23ecc5830fb11efe3a2864f0ed21efa95ec18b02954ac602a92d8a55b05847cf47d989424ab23aec7d90eba0d12945c4a11f3d498e82792bd2516018c7a8805d1d8a019c7ec8069205201049659035084e16ac10c92b10e221e4c3a192ab0b46498c82b52f18b9a15ba945d2bd2516413a957c4a124214aae0d5821925554a2e94580591fb24bf402d8059087201cc8148fd906024bc2945cec5208a4a2c94b806520520874957530f8afe4b1a986c59d08c20fb2985c0c524354c262b48616a60f0c0495a52bda56e3b1482792bd260b16ac21583fc8f1b06c43c653038f8a032a980c68d06454af695b8ec5209e10dc82292b3209a4c0c81493012566413410692bd25cf01549735303a09a08ec980c07d005e4bfe0b28f9ea5fb057c82652fb86fe09da97cc68d09ad4b6695a923505fe4b6482b52f781961c743bd52f58aba)) (q (ReplayFast.packedGroup 6 0x3c3e2ba85c485171c140ba8f1905163d347878f4b1e7e085c7ab815f06461a947a94f0fa64a3d3c7a585a51e7e0144106877f0e861d8c1f784ad260d0a2e78c817505163f4c0af8f9d20550a2e0f581750e0a3c647eb845d264a3c3c07592fd24421e043a285a5009e04bc0f6828702be0a2c81b4f0fa4421dec38e804f08ba3f5414380cb010203ac7874fd782ea3c649928fd720961ab48234f1983d63c6497551d5a6464a541f7514982660fba813c4a107c13c66382817503d64cac120828501d6452422e9049204e40cc78c92b50b36020456187cd82621f328a4d263157d3f7e04092b2850b3f5c22e82849f332b0c09889e69eaf2b0c0998aa68e7f0a1c0f4470582ea1c1479f81eb0e7e3d5c3ec8f3b82ae3cea7abd1491eaa017492c86251ead1c16382805b26321c1402d87d50e7e05d40f593111f32101c7ef85010a8e419a7efc4a123a93e668fe81ea8f8b1694143923c8e0b1cfc3e281750d5a3f7c38287d902ae3e62382c73f26561f14382828b83d611743569043042e0a2a98ec03325ff160c1ef428b8d5a05d47ef804b209616943bf87430ec60fc4821813105151f16995817503d64c7493193112676012c07592ff0f8a020423892b2a677166c2d29048a63b409c203902ca3ab055c8ea52ff9e3e101c78c52b3850e49fa39fc1eb25fe4acc39f8f53264a10147a752ff8066016c3ea807d0476466a959c1eb02ea4acc99d92ff263a012c823840508ba40ac2d2877f05161d0c99fc76302620fc2823c15f208d4ace019805d0f9e4acc03e533d9fba18c47ea42859fa601347eb8fdd1faa086c142533ba06e10148195339972204e45b2533387be0f742c684a6a6630afc8a040f781ee009c0408700a65f12943d0532b80ba0fea992c05d0f9d4bfe97f8405206e085c815531f8a6a064a98ecfdb080a3f5a98dc43f011936ee6dc8dbb0a294c467ee84071fad45be1d8916ea61b1c0c3a14175806605d2983cf530d5a3d6a981c57f0ba14bfe813821720654bf602792210ef61c7406480cd01020a1c78b52b5a092409c10d9032a55f45540c25275809a0a1c2cd81e8a4b316c41ff51499eaa101c7a747c5a066101c81c473f9ea610447aa428b809a0a1c0f487c5019905d60f581750e7e0a2a81ad1ab0f634a548fb473f8d5a01641fd87050e7e11747ad473f80b20fec93c820d047603ac382903507921ec402c83fb04761c1481a86ad1eb603ac11d820d0e7d3e868a483c68f631f643d8473f8e7e3e7635690308e7f169414381e90e7e1c7406580810d5a3c823d8c5830d4a4ad2382c6ad20950a2e0f5817500b20fec03e80eb041a08ec3d88705051611747a98f4b25ce3d643508f5a851731a414584e302ca31ac957819d24a51c161fd87048f6307ac3828405206a3d4c81b8f1d2056117414380810b4a49fa382cf4f204e40cc78c804d050e02047ce80fb24a6053c0c082ff018e1f140f2417580b201f402c87b11f4201643d883fb0e0a47f40ba925924ea11743518f5a82eb01641fd87050f6247f4075820d02ea1174975cf4d25bf18c47aa47b18e0a01641fd824125be4bac92987b1032a47ec8e68602a5d73e7422e8f5302ca3cea31fc6b70c7e1ad296fcc6925be494c0ce8c6b09c6416c3189036a4eb0534603819b066230c27ced04702ca3e72382c05907f649d42388704a51f0cc45d75275a3363e86929819d0ffb1284280470580b20fec120919b0ffa101c7d0928305f2418c17287050d5e151c23c8bdc8ffb01641fd91fc8e0b0c6c0a68bab03360cc45dc428ba06a3d4c81b902b050b169414381ada4ea46aa0bad28f079204a481c8f5520ca3c7c7d0804f0b42020401383ed0ef61e0438e80cb01920a141458181029603d438281ad030a1c9c37d836702ea05fc3fe528f8b3218c48218f4d0d52013c81f83ed251e4c6a974c58907bd4b8e0138700a5bf4b7c318905b02ca3e8296fd03702ca3e6a96ac5cd0d4a1aac323856ea5830ec418f52b59f363d348128f172082009c0d58081246a0f7c39e84450e2e1c04084809ca56709043ea919aa563028400e52afa06a3e6c79d8f99255748842d2828724e94a9e2d3919ca517117422d8f56a4ff032c3e281e8a337466c823840720b549d63c0874503d1498e9309039042e40b2930c21f0462409292dc5b3040d48f698181eca3fb40cc3189048a3d70bfc0a651d59f42101c7ce519b8822101482447d58b720ffa3e7c5ab07fd1f3602692748f97166c99247c78b3a4a9a3ddc43326291ede0d8919a8f6301943dd47af88164c6a3d1c043263d1e7602392aa8f3701549714793879249fa3bfc055260d1dd60d491d48ed31ae48fe46cd8d9a47aa0dec1a9037906ee0d481ba838306a40e041ed835607b20f2c1ab03c90fbe1e483ee83d306ac0f441e78356079a1f5c3c907d50fc61e483f08e5f1dd439747658f3a1e6a382c7690e091c4e3b487128e071e4c38147638f261dfa2e9c7b70ba503e63e580f88df71f5437d47618f621f1a38bc7cf0e2d001e3e680068ba71ebc2e945598f4615621a2c76506891d7e3b083448e3f1d8c1a246fb8ebe0d1207cc71f01f1001e37d80068e071c0c00347058e0a001a918c5690bf948862d2805508ba0fb28ffc5b107f147e6027930ca3ef015495a51e9881a4b52105c1b10415475e0d7925aa3631af491e41bf8af6) (q (ReplayFast.packedGroup 6 0x10bc887845d2436084c745906881f34de43ec912101da3c1c9d290f3081a4d0484a85a50792160c89885a71f160204010803d020e06ac02183df088a1744106938b0e1e1c3438b87010c36482404f809d03d247dc7628377051e0a4416380f90ebd4e969bc841d0fb244840768f07235a019c0ae901ca6f303b49b78f06897b164425e5341a6824de489553a3806e03ca99dc591007e4cea9d0c2071b7a08229cfc03b0b1e0bc40ec534989824e5a9a0d34121e64d24865538d80720f729a4c069269218c420c910ea04f106c813534181da3c1c86582331f16103c2cc938f22424e34012802120d23ce49cf845326814e362cc80ed1e0e103c86582331f16486c22e910f085a4e842b885770aea41a49c69134a74303b4783840f1f16010c865823300e249ec3d5925ea73f03b478391b5273210b4250910f1f961174011921aa73b132c200539b8aee4c1a9ccc591007e0f8a9cbd36320394e5620193938b0617429c5c021008601c2898d37922564e2c8985391a71e44823eac4c108361f529c7c0ed02ce3c1a9c6c49f097b00fc1f044b9897a12e428a538b8c4e432a9c4d35b01da01c4783538788323d429c2c4a505e20f8c05b81daa70712848f153818b0610bc7a8537f807a4cba7a8c0391ea14cf611c933ca6c3160c9b0528d8b3e4a329aec7d926b94df603491bca6eb0b8c9ba537ba26a44de3539136a6f303b4783816702c244843ec8fcaa6ef019c8d6536d8b3e00849b653758afa07029b2c59d26c94dce21785d0a6cb00849b245df887a177a9b8c2cb06414dbe0b08fcaa6db0a4c9b5c07126d3488c0f453678b3a4d9622d921aa6bb059c8904e8b841a03b47838e8b1d124d8c80e935d00ca4cf29b1c0ed02b63c1a9b0c41d07bd4d7e2dc8206a6bb425410c90caa6b703b4783822f21953f7e0268fdea60f00a41309204a5ef12a41f852eb80a20c0499140eda19603b489580f1268103b607686ad226d138616583b1064103b607684e1084a4c1c97b44e181da017427092eb20d24d3e018807ca697156c0eb5343870a45aa983d30501d9138686580ed00ba01ec9759069047a4d2489540eda5d641a489090f301da44ac20580eb09c2083411b90952686432c382934a89c34d3c975906900624c1c0ec838509c14c1e975859120d113869a7916b224243cc076912b08164c1c97590690062432c9ab909509c24d0a9abc05b00f9138610d8287150d03b69a7930721e64bac83480312242432c7458e89047a16140ec838526b242542d2805526ae101488791b501ce03b42408f8b1e7245ac2e882870102169c898846101962e4c38e84e10ef60fc29abd34326964bac834823d0b0a4c1c87980eb26ad4d6611e803100b64cf29abc45d21963ce404092b522624d562d385d0a6a7199c8d8534fa5d641a401890cb01e2443c318912b047a4d362c281d6a68703947c55307a19610dc218934122554bae072934b21964d3480e82231f1601649a792eb08ba117c98390f2a5d74d3c02c912121964bac89591ad21e610143829343157d4d460758458a69f432c21b863122554d360af9120a69703c488753498c4e4c1a9a3c453221d4bde97b912aa68b12b420283eea68708ec84a53418c62443a99ec5ad0b0a4cee104820703b236f40eb53198b22076298ac35304f94c462c881d6a60b017498241d38062074a983c77722614bf6191830115594bde88792eb8c62432a971c59b044207a20d6c5a500aa0a2422d81aca5bf0a8c832c5b3232940a607d902924a54186151925a9ea70ecc1904f1f85b2048a762c0531d8905d6329856e819b05d421b80cd25d607aa066c0cd086e05d278bc3a9078d03360ba84351ea6013c0f5845d019a016c0ba84031e2e416c81c807b01d63c7c04092b520c216cc10382090506032c38e877b07d64a8c256906506363f7295ac04f23f20a3497b52ab81f6472278bcf5302ea013c0f5845d019a016c201859907da1dec38e92ab0b6601ec07582070506032c04086311e2d4aae0f5929f8c62189481e525985960bca8fec5b7040d462616991b09ea707ac7a991fca08f095c2b74f5b8cce19941f14f59894a0f8a7aac5630bf53d4e066805b23113d3e2ee8f4b810a096a142c2170efd033606681eb02ea3d341428f5308724b7a142c0cd1e9607ac0ba82851e9e3d3420186311eaa3d6c3508f590e77085c97342859e9a10ac96f40cd82ea10dc0f580cd253e4092066c175086e05d4201925903d648843c087450ef61c742d2804f08ba0f9439d8287019a07b4823812f05091cee0ba840324b207ac91087810e8a40e402783e525561cec14252aba4421de40d5804f08ba0f2402c80eb25fa3c5c0c0808124a6052c7cd80f525c5411e82380cca53f18c4816525983d605d420f843723f948f60c090638a72069a823c18123d607b281fd313018d3f5e1da8364983b29440978c1c9eaf45d434c4f3f80b2494a79dc5b108013c66028873a8e0b0134955428b8baa4a120bac1eb02ea0a2c02d87051e7e3c6403e802f1e753c6611d92ea8e0b0a2c02d93190516016c98a81eb02ea1c14145933d0096016c3ea820d23fa117478c8fd7009618c47ab90670b421e4c25883050d521df48318761253d3f5e0af863120b53c660af8f189f3b045c0824f578c62419435190669e3340e481b859907da48243d29283207e) (ReplayFast.packedGroup 6 0x387c04b9428a87350cc21b9437a86e083c1128ccca86f36c410c8cc8a86b10bc2188243107250cea198227043636c2a19cdc3041e379a954c17102de00742b0942d0a260f7c22c817102de00742b5856706be0d5430b80e9054921b61a6835f04fa50b40b7850906aa05c468c8deb003a06bc2b3856b1b8e09841078839286238ac433943310be0f9c954886d0e7a46cc9cd93071ce215f474286130d0a1a9c3705433835e0d341af827d0a2650cc4318459085e10c41215433835e01ec121842f08da391aa18c3fd285f107c20e8242a55305c40b685a500aa1cfc0f492a91a9150b60b7817103620072a15c1671a2150a6024875ea84f18b468a542582de05c442b801ca847098c68154218262060aa0fc6d9060e0a523b4c3890ed150762dc80692675506e299868d028a1352a0cc6bf0bb61452a0bc1b303620a92a0ac13d02860072a09c1f70485504612a82aa8cd7196c335856e8e4b1c9429d540fa6fe05faa06c58d26fe0f8405dc0bb02fd502e285850509a95026379865f2809501e2eb8442a80b0e3c3655403a2964f1aa00c2b50c12431a9ffc1ef047d09ae1b582b304d54e961a5834703e24e929fec58f03b54fee1dc82ad8d0a14c437042a9855a0d4c154426b849a09aa9fcc1ef06454fde1d881ef27eb0a0415353cb8bd20afc9e553f38b0a076a9f8c46d27954fbe29686ed07721b8a89ed13d0da94fb61d582a6840b16dc10253eb891e04129f4c38323010a5e12680c5052d4f9e30493e5874e1b5a9f1c2bd2189451e3039147272d1d5614b875508cd4de615a9378a347030c8d153e18ea60a5a9efc06504054f762c581d4a7b71a1c37047538e5a1d4a9ecc1ef054d4f5e2c7858b0d9d4f5612682b504d54f4e1c79180a7a31bcc9e7c6610d954f362c392c6a7970e6c9d9470383f649522acc7030ab11e2e1cd86d4896b1e2c25a53c3815e4f0a9e4c24f07720aaa9e3c3a7272d4f1630486d6a787028c00e53c1838608fa9dfc2cb05ed4ef632f93aea777141422c53b9849e03729dbc58907c14ed60948322a767181c3eb53b18a1611629d7c38d0de61b2a3abc7570da94eb62c683dea75716bc09353a9842641ca9d3c1fb274b035415253978c0e1b5a0c4c0c503114e5613b93918b1607629c7c1c305e94e263da8638a70b121c269537b80c200729bcc6090fad44c62af9130a6df02dc13e47d78fae1b5a9b1d19f08cd3d5e2d78f56a6bb16d41fc47858f0a118a9adc60d0dad4d261ac8278a68f0eac15553418cea1b52997c2df0eb94c9606b82aaa5b345cc9aa52d38b5a08123aac7550f0d1e2e3c587e0a57b16d496652518b1e075290fc4430a29478e13b915b84a617ea89bc4a7226b00f497451318ad217ea895c1290ce60c82879c1ef054941a62c281d4a0c3019c1fd4fcb8b0a00c40eb4f0784464c1a07cc42b264903b60768f0726de03e4076935d1e0d3ce602f915a9d1716940f4475fa43e4c1a07cc0ed1e0e03e4024875e81f303e43afd06121e503e60768f072262007c01180211f963ce43af912b0b3203b4783840f2262007c0118fcb00423ce474583ef0f4a186c07c475f81da3c1c895840f0b321d7a745c0ed1e0e44ac20785990ec61eac3afce8b20d21644895935b1e1e1d7a898c0ed1e0e44ac207859927121c3430d920901f20fba887c06125bd42560c5805f25b2054a80ec05f257903e625480f901da3c1c84a9363203a05849698fcaa12b4d6c07c806100be425480e813323ed1c7e2bb80250e1e1c348d9861b0eea07049718371049a1c7a865c025243e4e6a745c0ed036e0924745506181f2018c88791308e3f166c02392e30e3e4c8a745ce8b21951c7e162839d052e1d4438f4e8ba0c203b4783913101f20a4484a804726b63a2c834802500e21c3c8d991352242478c79c939b083a44aa89ad0f324a244c407c8291212a169483080ed1e0e3a2c8348025008e4d6c038870f24f646cc3d593750b8a44d489b912aa4a33a2c8348577225615f49bd51e381c203e28eac52d0dc1418607c913101da3c1c201912121e6103c830912aa243018c3bb5061a262169c9ca4e8ba26203b47838e8b20c2100c3bb90f3081e44ac2d385850ba14186745913120c243cc887c5b108024d249c8506181da3c1c9b791311d1603e41489095272e03ec2d280ed1e0e011c9ad80f903164af48c884a905fe47527c5c7110e853c7e2c8842d1ea13a2e07c805f272d0a46030906081f34de49a0909501da3c1c7c5804301f23ce4745938f22421f64250912b1e3e41a4012828f00e2100c20a934723c50a3e2bb80250b36010c387870d2366186c3ba81c10f464b8c99182c506e20a3c148875d0e8e09aa78fd341212a4de401e8e8b271e448425080f91e723e2c2c89399204e0f8422990f30806443c38290ca9d174d0484a80ed043a3c1a3afd385226903e69bc803d268242547c580ed1e0e03e489582210b363a2c99791350aea1d7c8908417271649442e2475f81f244ac9bc803d1d164cbc89a8575268242542cd80ed1e0e08847c5808109420f841ee8591088a41a478f873d0ebd3c7e0768f0700421c5c8d9809d038205cc78f4e8b88063a2a984c56526113a2e9a0909501da3c1c7c580f92256166c110938b0e1a186c3afc79d219503e67c580ed1e0e00849bc803d268242543ec9121274a43cc2d2840d01f2)))) (q (q (ReplayFast.packedGroup 6 0x5c400e546d8066100c208946b9bfe51a62c4942ea0b3165c2e2471f9afe381c38f9059046a33440189468a0b335fc703871f28d6380c002835f069a51b40198cd1082a103c6ff8dfb007e00f422882771ac64164a3ac5630bfd51be0b7816d0982052aa36c71f006635fc703871f003e380c668946d28de01c2a39c577007e36d2a38c1cd04ed51be38791b3007e00f46da91871ac551b60248047008a37ec6eb87d51b1551ae2c48004a8d308ac6da471f9c06001438f94618b1210b4a17c45107bd1c7e6bf8e0702e205bc00e85611bfe4b9438f8403080e0f846fd84f307fd1c7e6ff8e070c4a06bc6da81b11bae08546848029285e3344023807101e6030c38f542f9c0e06bc6da81b11bae085421a8241108935fe0b781711afe0074002857f06be0d340d7856b04ee50bc70185fd28271aaca09542f9a1206bc6da8029036235fc0029461041a51a4201942f086e37ec668804928c61c3403854698362375c0d78db5069a0d7c13b856b0afe0d541ad85fd07c2197c70986cb0d420c7c17a8e1705c6519e181888ea8c335fc97280050afe5184a32c4030ba15186a308cd1035e36d40d88dd7042210dc42254638362375c02a85a5035e36d40b7816d0c36482476283ef1b1612a40a982ff042247daa30cd09035e36d401481b11bae0d341af82771afe4b94002816b00da084c02388390fce4c0c04c8403108e11fc079841d288a37ea972c16f02e24b92a2fc2a701b951460b38cd09aff510c6bf54498baa4b542e8543f869a1144355860128271ab436545e586062a522bdc65f094d00162f2857b007e00cc6da8cd104520d341af827d0bca15ec7058d091afe00fc6da8267007a358c0198cd1003e06fc39a87390e3249eca218e07282637fc2238415013e001403854139c0e36d40df873924f63344216941320b237ec024840f00e1416682c943ea827381c6689413081e37ec8d7861f1c1d504e6da826719a205bc0b68a7102aa504c0a48d8aa8871ab470d543f82aa362a6bfc03319a200f46b181631c0515ee2f2857b1afd50a60788e46a35f10843bb4d7f806600f467281611ae9349e0b58d27167115ee2f280330af5349e086895c8af746bc1a6835f04fa17946938d7f04ca50fc2bd9449007a50a4222850f23b25144253457b9a4e17946bf942704ca007ca24857b0e6a1c64a21945d8102027aa1fcd27284e10bca14c62d19c146be2f28d27006646bca13c62f19b146be2f2943f1a4e00cc6bf8265003e51240d4803d0af610b43bb8cd50792509c0748cbf010246baa13c04f288515ee2bd8f06a35f51746604d7f806632ea693cd7f284e35fc6938d0d235e50a2693cd7f0bca18b468a822f28be103468886ad1a4d517e00f804900e21c3c8d9942d1a0615ec40c92051a05516e024817102da03741518d07043251162d2936a9aff50fc2f28d7f288a516c024945f0c5a35149b982830546379c10c85a503d21cf48d981bf007e370aa2fc0490792099400f80810c5a00fc01e8dc31ae206a411281bf28bb1cc439a80070e32042404d545ba8b218b471354598b6210641fe5457a4464e2aa2ac403082a4484713544d821a3592a22cd7f0c5e18b47214d7f84ca50fc2f2801f069a0d7c13e851302d60d6ca2281b7035215ec11293070e6251546bf8459289a0f24024875f0812393c01e82fb1ad20b9c4aa8b0701260424003544da8aa01b400f944d080603cc8909456a89b08942bd93070e7249ec39a871904ca1d7c9c58005013e111c69f8e1f083a44826bfd445044a15ec983873924f650fc2f2801f02e205b48d78d7f0ebe4e2c02480471a7651346ed4d7fa8aa515c2068d7f007a05846b64d7f82c200f43568d7ea8af0d34132835f04fa515c3568e3aa8af38cc0db834d06b6143c711803d05f6359425382e7092e2c2aa2ac6a70d56059c7365453a8a6387c2098e22a8a710242068e3ea8a311148ec834d0d4e199c8f6945105c235faa28c5e7162151162f2816f02e24704a22544f82e205b4a26c2a301b9512e07282aaa89300fc0198cc8a88f05846b2544582c200f46ad544381d232faa20c047251950fe2f28623006600f4674943d82c235daa1dc0dd237150e62d68206a86b0a2410c8a688bcb05bc0b891c10bc9508e07482aaa55303a46a44819a86a508c68c45e5903217941a6835f04fa05bc1aa8171003a06c4153937328625094a1a92a91a3150d613082651b8d50c6a18828d050e37baa18c5130a12143c699828923714dce0b8816d01b920662f2834d06be09f40b7835502e205b47058d091c1e36d4133801d03620a9c6eb94250526037469b45e5869a0d7c13e851302de05c40b685e51c163424a168db504ce50d422c801d0362159c40c8dd726e60834a1881bf1bf61cc42d280550c3607a414180dd10ce031469b53738362375c2b38561107208549b98e06a86b36d4133816f02e2218c2238dff003a06c42b08dd707be10c42178cd10486084c41c542d82de05c48e052a99a0e33e4681828704c65092436c16f02e24aa22f2c86d02de05c42f2826304ca4aa468154298c5e343a901c35f06aa480a9b5c17102da0374141936aa55306bc00e486382de05c4431801c8bcb21b41a6835f04fa50b4289816f02e2470400e856710ce4aa4a1a845910c650e441c943100f6100c0b587eb0bca11b46878cd903d6) (ReplayFast.packedGroup 6 0x5bc1a68171238209dc98792b6822305bc0b88111092e47046644497869a0d7c0db8277022232ec38f8261000a0114049857b0faa15fc0b7816b092e330443385d50b4e4c3c2fe8643007a256c1e5812090cf33540b7817119d2116c4339320892f1c7c24b92b69657517c0794497869a0d7c0db827719761c7c1308005008a024c2bd87d50afe05bc0b885d50b4e4c3c2fe864312b60f2c21983cf19ba0074434849719ea1b14676495b847e1742431c57f10c50446002871f008a024c2bd87d50afe0d7c0b7834d02e204442049453238209dc3148e2f10c71754a0985fc82231c7c04980450af61f540888d0d045e05bc0b888632382340a431c049000a15fc38f835f069a06dc012827700e21c3490486291a3a17542fe86431a0e48842d2936b19f1044604991bd0e3e4c1c112834d06be06dc13b94470af605ac4ad895d10c62cac079803d07a62ce469381111ac9256e1a6835f036e09dc38f8093000a01142bd87d50afe05bc0b5817112b600740d8856b0fd6217c07983cb10d217f4597812102212cbe11280211bb638ec02386c50ebe15f4719495b869a0d7c0db82770e3e024c2bd816b007a0f3c1eb895b165e03cca268111844a00840b8816d00924d943af80710a9a1c3c8d981bb01ba4dac0888d5f1aee07bc96f544782de05c441c8a7328c629c2983c71f012601142bd87d5000a144c1af834d0a12143ca1682771b7608bc02480210afe4d940388dcb0e1a175490485fd0c864c1aa1dc51306be14241aa850f02e205b4153943aa60f0124a1b944ea37b46f438692090e3e098412e802101260014022857b0faa15fc1179307288e4d94a168dcb0baa17f4321944f9b6248842d2936b1a5d190e1a6835b0a1e190c912544784c205bc0b891c11b714c1e2bd9306a37b1c7c130857b237a4c1e0248db910da00eca2351bd8e3e00848de4d719b1e05546b247d582de05c468a87d504c235c28dec22f00e11f5668a8ce11c86389c0b781710faa35c68e08dc28fab1f540248409004205c40b6822526ca01c43af8e750e1e153438b945d1a8a4dac06e82a31bcd1f560248409004205bc0b891c11b8608943af854d08da486a2bdc0450af646f4670817102de06c400e803d1ae205546cd87d5260d50d63298646a84705ac0b681a6a56f18a4674522380e2488c946519982c235a2321c6530c8e1a84365457ba37a0f9404980450e3e05bc0b88d1519c2390c6f380210432011c3148e752382370c07994550ebe15349b54093808a1c7ca27857b1a2a39d4670802101264664a118de70432011c946874324f601c420186431a8a4adc01e92e4a84705bc0b881b126414ade95b938aa333024c022857b19c21c7c68a944f1cea0d7c0b7834d06aa05c4a118643055635141469435238209dc6e18261233229a2a1ac20d04324d7c6f354239ae21084983c1631cb5024e022857b289e0d7c1aa8e27284601142bd8ce1289e39d4a1a81b10e3e3454002835f02de0d340b8816d0b124704228801d04ee00f404993071cb61034a4080dd1a894c1e2169486812735c46e18261044a06a402483c900420d340b5835b1cf20bec2be82e7260e2c1c4aa81090e62024c0035435a89e01142bd8e7519c21c7c68a835f02de0d340b88de7238209dc6e1824304c250d22bdc35f02de0d340b894590af552266838def1bb65204699543f854e4dca2bdc0050afe143c228842f226a0f6c300943f0af55216900809ea8270d34a095479804a0084681544f800a513c7495219809248648f4546f8b4e184aa2cd1c104ed513e1a6835f285a09daa1ec6a119e94e6e3568cf4808b00141af816f069a05c49cd8045238209dc7494045a7360114201943d19b2101ca448cd4a87b01149cd8403082a103ca448e1ea73750f4022871f289e10549cd543d808a100c38f8005290a189c22891352879513e3138ce88c870d7c1aa817102da0374321926a808b05bc0b891c1008946be3138e2e808b011438f800506be0d3413b8627235e3474749c5891d2546be38f8627008a51e411994590b7a00848d7946f0b32012486580711b7e1c349048d7f095210b40b7816d0296360c1248f98a35f1c7c11985130a12143ca2791af1b96432c02180e92371513ea278dbea33346641215487893e0f6a022c71f008a18c4687404582de05c48e08044a737189c72540458e3e51e41199459290e51bca45939b0c4e513c39c927b0c620114725548b8e3e18c40f55489a24203caa43c021046605c40b685990092486c86581eb26ca11746e58d2f26d603741518db0a8df08cc2de85130a12143c6dd90cb0c4e011c0218e2f1bb634ec1248290a89f08cc8658627008e010c7318de3289e350a022c021271601c4023804528de361ca278d2aa90b33a4313871ea90703a466c54818102118495a547f8952052aa3ec5af25b551ee113939aa8f31c7c002835f02de0d340b891c104ee189c67485d50b1217fc228946d8c623362a31c3cf0039516638f816f02e2059c65d91c11992089c9cd8627236633a43d3817102de470466482270aee497c3188cd528b23362a28c03d0c053a4e22892c69beb3a4c2d985af1be93a4e74985b71bdd35fe02483ee908b1754912471f8e3e51446bf8e070e3e0014a369477035e06c46da8dd7048215dc115859b108a17143d29463083e37eaa3bc03302de)) (q (ReplayFast.packedGroup 6 0x509c6f5812901323524a198e0aa87b504c715942f284e37ac02f80591a92339410c8704a8670d7c1aa80c308ba0a1c03582a500ea2dfaa09c06700ba504aa17d42f19ca49ce20a841324e639c472f8d9f08471f64211542fa85a100c0028d19006e017471584071ce208f49a680b72639509ea16805b00ca504e6cf8af782b63392211c1551ae9026600280e11a31001657b8ce501323524047800500be108a57bc0991a92023ca094099811e509c672809908ba38ac02e8004813350bc6f580c308d6144c047845906be0d340b5835504fa382c152828712ea2e1c04c8af6a85f509c672808f00b60012a13c0c308d6023c03680f2a4e7102420a84131c5639c49398e5ea4ff0a4c2cf845f24fd154e0d593130c3607a40f280c70aa604d4003542581aa0112a09c05700094dce0319372a6bf1024a2a486d807621b2990c06101b94c1e6ff8e4b251a377a97bcdff08b637ea96fc1390cea36a295bce07081e37ea959cabf150e03144f3529b9a8a101c69d5299a37a117c22e8e2ea51701a49af474b8e961dba8dec5130a12143c69f91b908b634ea8ccc45d151538ce0b7816b25312cfe2a281a695f710249b2442382b6367a04dccd1013632fc21180e9284e3392211cafb008a026c65f806300c2333402f8cd106be0d5459f8ce9054e0a24a1e8422967f2bec022809b167e32fa6b2d2db024d2cfe2d38b3e997715fc00a835b0a1e169ca244b3f8baa035430b4afb813632fc6688ce10c62520a211ccc5199a3354284835506b6143c678832709b612c41858b6681373344022809b19aa01a4033835501860d7c1528ccd050e108c6628ccd06aa0d6c18e821706022a0a211ccd1008a026c66a806906aa030c1af82a500ce14242878afb0b5632ec67280f30846188c6748cf50c320fe436d8b3e9977026c66a8afb0b563344022806906aa030c1af82a51976108c96292b719b132ee57d809b19aa011403385ab0a12143c1fc8cf50d422cfe35684d495f7011404d8cd500d2091a3e2d1b50213114413e409d93c2031453a409b95f63374022809b00ca331404e8157198102760b5929a81372bec66e83e5079232ec04080c319a20114020835f02d60d540b68ccd054a01ac0d585a5050e03cc3e2846119d2186459f814d05fe07b439e809b2536330204dc717004e1c04084809b013a09741328261088a3394664858b258d2cfe0b6816b0a8a069c284835509861bbc37047c5850e16943e280cb05fe1c740a6877b25ed2bee06180f3008a35946668065198a12b426e85090a1e0f942698cbb19a20d7c1a6816d15f60a0c1468ce9163609f4672826513fa031459f4b1b8b664b1257dc0451aca33340328cc509ba142428783e509a62bec0fd8e33095a32ec668835f069a05b413e8ce504ca2c6c09789fc9c670d7c061835505563a4c1af80c306aa0aac2ea804503fe07c400a8009069a0d6c28782770b1648940ec84510bf619ac32392db0d952bee0228065198a12b426e85090a1e0f942698afb19d211845c84afb99a216cc57d8ce1258a18b46724afb89ba142428783e5008a01942698cc5095a2e4466284ad09ba142428783e509a62bec2178b809acb334410b80c3008a07741aa835f054a334414385a519760204020873f25661d0c230876319d22bec9518cf10c321b6c67a4afb89ba0f9465d8cd106be0d34284850f08160f9c67085a70c324b1413e8ce504ca2bec34284d0967313549954b2b8b1200cc218942e808b0444078804495eb2a1c15e8af48223011408881b128ed1f563138d1c82231f54088471f883e4482321c5130a12143c68682611b750446321834d06be50b413b80450e3e00141aa82a516562ce4a188d272866359401482611aee51ec39a87190b1200cc088807b07be1114a2e8d3b00664b943e04d779a8a0a1c6f34d659b620a1c6974d278baa4b0a59cc71f16560d541af82a50c860d34a168277008a2ce42b3885704c21f046dc4ced9b6250cc93a8dc2967351dc0224b2b86aa0d7c1528643285a011438f8d0d1a0e33e4681820f050e2caa597c6e70d952cae0b7817100664b9400e83fd00f620ea321d42d0c86011438f835f02de0d540b887d5054a2cac6838cf91a06083c22e82871516221c03b801c96570d7c3ea834d285a09dc32180450e3e0d541af82a502de05c401992e5003a15ac30b943110ae221c130928a90cf0d7c1aa943e8fab03940224643808a05bc0b88643035e00c400e46439bbe343c022871f06be0d341aa827703d6098410780e5054a34fc1438a6900ee5092088c16f02e220e400e409381ca0a92022c35f06aa05c40b68093008a2cac049811119b205bc0b881b1264246622bdcd6902aa364a022c0930222336438f822f0c8600142ea871f008a024c2bd87d50b4e185c0888cd91c3e0124433835f06aa2cbc15294451bbd2cbe00285d50e3e0114049857b0faa169c30b82a301e5190e049857b0222336438f80450faa00141af816f069a05c4a29945910c5125e10c85a524350446088849710ce11b4321486782de05c48e094788c87125c2bd86431a1a102438f809310ce167468e945b01e5219e117921a8c87125c010871f0126044422280450af61f54002835f02de0d340b891c104ee4c3c31484751b9638bc1128049243615343af44978222111438f8045012615ec3ea800506be) (q (ReplayFast.packedGroup 6 0x16cc91286170c2607c40ec81d704ba027c22285fb0faa38ea09bc4151b3e387a04ec0071cbe01140208135026e103c2cc864300ca1d7c010807124361c3c386927b0e2e48243d5883f1a6e02743138d4a813b01946958d370c0a18c404e483f808a0194002858b002a00241ad850f01021174230809d1b4617542d992250c2e184c0f881d903ae097404f84450bf636b43eac66b0db6191a04ec59900820774002858b002a0d343c98ec51bea20fc3ea8e631cd21754228809c907f07746fa8599026a00147258e530baa4a147878e4e8fab0024a3080048ebf056c67f46438b32103c0228041001204d4002835f06aa0a9432180211a1233e468387a30f8e1c143a18d1d1a1e1d8c2ea946107de026468884ab1a45190e036804500d616642078041026a05b4038870d0c3648241f784a90c861d7c69941a99a9e16bc0d48d528c87103c2cc8045008204d4038870d24120fbc254861b06aa0d7c152806d00d600240b691f90c86375c3afd1eb23ed190e2cc8135081e486c22e800524ea52246ef85d50c2e37d490c94611bc504de0228041001204d40028e071a2a35140108a8900e21c3430d81371b3601946f385a50f3904de7038d451a2a01140038e5f00da04a409b806a8353175436d8614826f00140048a89290239d42d985d50082162c00a813704ba075c0f88616826f00142ea8081004204d41a680710e1e1c3438b9209013e1e4c2228e7d013b35942fd40079cbe01140208135000a0d7c1aa816d245251e453a80710e1e1c348d992090c860f2404e8283054a07ec155806503e2001c7038dc31a2a35146cd81a90ebe098404087010a9a278409b83ee800f0f240228041026a51e4038870d26264824914859907de1f546978d031b0602040638137027220fc00347d5808a010409a80710e1a48242cc83ef07924c4c38781a90faa34dc6848d8b01021c0409b80c68fab04d400290cb0c623a4c68746439c4e37ec32187751b710276022809d00da090c0fc8041026a51e40028e5f14ea01c438692091ce23a24742859521961f52744d2c5000939c6022806d048607e40328041026a51e40028e5f14ea01c43869209002a381c6e18d151a8a366c3af94810f2615f473a8e7d05170a2c73c4a75a452011400492b714ea103c544ca890812390a53ace27082a387c74991ae813b51e49148e5f008a00240368135000a05b40798e710b2a29d454486431a7602745344a89881e1034a308e5a94eb04d472f94791ce21654289850900da03cc91480450082143c038870d241229d45448e891d0a36ea544ca87090611fc547851915113a26022804128f201c438791b30b2a182c15a87751ce93a1669791f91b9529d653a82b51515165695b8dfb1a6e381c707859508c2486a738c06d01e648a474980049cbf0114036806301e6011400480051c8f1064a344e2b8b3e4a340f482931a6d382e6f38deb8c4e37ba6bac4191ae9371e03180f29b3f100c6bac451236935262ea8d198b62185a672cddf050e34fa09ac13500092bde11a822f1c0d04d61068af7103204d404d8ce5045e056c6c54ce5826a083457b881901360114032821d045e375a40cc03710312bde09a8af719a2088c6644af7845208bc6da4a21a86e375c6da821319a1220e6df81b102de05c401e801d00ca05746c14827807a38ca40cc58b04ea075a09ac13500b2044209ac135005e38cc40c455580ea044209ac5550afe08341a6835b026a206421c807d00ae4a0c90882f703b213cc07886ad019a088c70d481981d6011402d881902be361c10b8d8a9033380c10b8de28aab20642aa8e07042e379a40cc5550462087c6eb455580b604422a9c0df0089108e149846105cf4ce45044135801200b4022412d82de05c42b5801c822303c40758110813316bc30b4005800a391c04c843119ca10b40b38e5e8133026409682e71a92018c02b805f02690b9e2118deb025a026400480051c8e0d7c1a6835506b6030c2a98d9f00b2019c6728e2b081e10347388e5f27021f6494e8d751d0a15546e3827f05f60b9c70582a5050e206457945558fb24e041af834d06b609f417b91d68aa7001472380f115ed108e096809900d2016c03281359c5633946cf840f081a39c42118e5e825b02640208009000a391c1af834d02da3a247468ce50aa6018403480651a9238ac6cf83c901de382c13e8d1900424e2c040870f0e1a48242aa81f5026a209c510812d0e0115565389311103104d61e4804103ea07c409a87010aaa4c2c4414135826a04dc5b180c507d5154e0028e47255237ac7468ce51d1202642a98d9f00ce38ac2d280051c8e03bc7058d1928ae1e722a9cdeb1d1a339474480990082001472380ef1c1634641438021271602042a9870c9d1300147238e89282649cc73854138466382a939c099001200147239381041a0d7c1a68e0b04fa08949a68dc69d1b0014a144e8981e233923b9c773240902660028e4701de0112002c099000a03ac68c40998132352467280432826371c0128e0b044a49cc038870f23664dd4742942f1c56117490d85a11d121a6c746542fa826371c67280251c16089404c8d49008649cc038870d0c36001468c835f00720d54a138deb054a08fc93a8287150e1074738542782de05c40d880690039504e0b781712382504c6cf943d1c15504ea098e2b285e) (ReplayFast.packedGroup 6 0x38bc2ea85a701c2480a04fc09d000e4b84002409d8006011404e8e1f00ce056c6c9409d808a01b46e3804500060a3c00380050e1e007e3148e2e8007001c00f80210046000c67d87d92855000e00280070c86007c3ba802500060a3c2bf8135013a07ac22b80e1026e1c1422e92b51b62372c0d885ad0baa184c2fd809f0add0276002864302d605c43af401f8c86001c00287750e72027402483e5051e190c0038135000a007c3d180e100e21c34904854d237a4a648fc8e4a8a9b012409a8071000a05ac0b8854d04ba115c06047a38472206200fc0e10e220f9490d91bd2532007c6ef4739813a0014003857f0baa1ce42fd80b70bf91ce600385a7000a175404e857f06be0d5422a86170adb038491282a488ab169c2ea856d08a9027e2ea834d013d1c462ce85a51bdd0276024813500e21c3430d8045000e01b4002870f0f3a03cc030805f260e4d9c904861b009237bc6d185a501391c3e00a857f0baa169c2b786130a120d541ad850f0cfa1b843538646851f001ca21879d1bfe001432187111bf61ce400381351c060a3c684802126ca48647078e170b4e4b6c70d428f800a190c3888dfb0e720124003813502d605c414784570182097413a8db500e248643878e17236648142be869d1c251e760028643000e1dd621794688e73100c204946a8e23190c00287110e72380c2098e471bfd1ce638884030eea019c6c58643000e16ac0b7816b02aa358c09084f307f11c463ba80631a6e190ca138dd7008e001c09a80050e72380c2138cbb1c1e4db47158d090e860a3c38847398eea019c39c4775800e001497080448e7305746c5454d8e1e1c348d9920907da15342ce92051b951cce07080448c87002401c804488ab0d34309809f9aca190a00fc04703ba01c4386861b24124a3498392211c5d001e0028007003e100c7cf401f800e007c04f8e06851706bc01b801c813f04d4002816f02d605c42c4803908ae3e7c1f180c104ba09d46e18025013e379c0d89427003a389c020806100ca01c46a28d9b0e1e1c348d99209240a47e43c9857d1cea39f46fa828a813f0094036804700e21c3c38691b30c3648142a6857d0f3a07a473c8d450506127c07193730875007e003806d000a05ac0b8809f08aa1ccc00f802508ae03043ba82750f591cce22a809f000e001439c87a30e6600e4a1347a3800e027c22a80050eea392c3138dfe8eeb16249c34739800a04d4004804100d2018c7238dff0e72377a399c7751bbe011c399477586be0d546a480e305491cce2cd87328e7334fc7c587a28e6704d4002835f06aa35249b582a488ab001c01c800708aa115c0024455813e509c22a8007026a05ac0b880c104ba1ccc3ba873924f601c4023804301c234ca399c00502e205ac06082750c6236d222ac007000a18c4147409f800e001404f87d508aa007c01280230e2e18c40368135000a05ac0b88457107e030413a87ad1ab616241f19461094a36fc4418dcf19da48743d744558c6200e409a800502d605c422a804900e21c3c8d9845701821ccc12e8775107d1cce09a804900e21c3430d870f236600142ea816b0a1e05c4060825d04ea1dd40f58ced036216cc2c483e328c217ec44191f1094d115609a800502d605c470f845501c6030469d825d04ea010c6dc80710e661dd23eac135000a05ac0b88dfb00920a3c038870f24f646cc3d587d508ae0304a39925e8fab04d4002825d04ea1dd46da428f82d605c414745958eea482c1f6409f800e027c3ea91af026a00140b58171009201c438791b30c4e00e42ca84570eea0974060483f88ae05ac0b881370182038c13a81ea8fab001400f80250c4e165238bc51302d6142428781710ebe36ea2cac16b02e21d7c6e5413782d605c43af8d2e813f027c0038135000a05ac0b88dfb1c1e166409b8595051f007c3ea41379bf606c403081370e2e486a09bc16f02e2007c00e409f800e04d4002816b02e2027c023859b026e37ec70787c71a6e0a3c38b921b0fab00946da875f88ae09d4060471781c64bda147c0470012007c9b54137813e011c003808f026a189c09b8009003e00dc0388dcb051e50ea09bc627008e023c09a800502d605c409b84550182038c13a8d4b1b9600941478070826f189c71781350a2614242878e4b0e0a03848dc409f9bd6375a003c045000e018438b809f1c16375a04fc135008a001c0308717000a397c09b875f00be027c2cd8045008204d4038870d0c364b8c3ea82891bf6182c90d47d5808a017c0ad8da28ebf01140208e071a2a379c73a8021244504de022800914ea04dc5448e26826f103c09b4717800e03a400285d5008a001c02f80611cbe04d43af94250e2e389c6f38d9b0f36026473e47179cbe001c3af804500be010400481350e2e1d0c93d876300e200840118d0d19fe33ec71985991d8a344238bc1351cbe001c3af9425000a1754022805f00c2026438b8ddb1b1e49b471b4717808a001c02f8061008204d438b802100e21c3490487d50c62377c6c9879b1ca51f566c587931c2d1d7e9af8e43081e387a38bcd1519fe341c691840f0f35027e010875e813b45248fb40079cbe001c04e809f1c4d190e284835506b6143c32386c50dc1027e69d8dfb026a3434002813727161c3430d92751bb61c3c38b80210102162c022801500120d6c28791af0baa))))) (q (q (q (ReplayFast.packedGroup 6 0x37ec6a14e7d910644ac0c24e79836a370a73ad3e52346061a738c35105e539a635f825306c9398e1c281cf1cbf199417a4e538bd209341344e4f8eda0f02725c1c3048138de0b782cd22c1036e2e586650d65036606d80d89c671a541904e2f823202ea715c065040d389e08981190039385e8ab83c09c270e1c9244e0f872e0e645054e0b8baa09e2703c38506b20ba413b47b7a4821edc03085529bff156c97a4dfba21e1edc03281929beb0d641a5835f1b1537be1ac834b05e9036606c801c9bd7309c0988a289bcf0b3c3234de385ea0bdc6efc03b03ad376e2f48b3a9baf0b3c32b91de9b9f149429489bc9b970e1408e817f04ea0be26e3c685264d370e166801c9b7f4e243b74db98cca1aba6d6c38522c245b4167856e9b4747cc1d193e09b3f07c406d82a89b1745b482383649aef0e641ca8a289ad30e5c6b44d7180c208226b4c39516d1359616783649ac70d948b682530add354e0e7827a9a9f00e41f14d4b802e053a6a4c08904b502663888099209935160e6827a9a8714d41dd86e49a7f04740bf4d3b8c2215ba69bc2530bbd34ce30785de9a5f1c2c1e04d2b87660d92691c139030934761c2811d1a2b02fc0bf4d1383960922688c56f1a1a07f418f4d0f859633b2686c6810d1615ba684c2cb1ea5341e0e182489a07093c13c4cff874a4de2147c5a5051d0a2e11b828a99f7103490c48878cce221a41fc58d107d33e61d293c499db0e149c74ce980a64d1239fc04d0e7d3396115926099ab0e849a04ccd80aa3a2a664c5b12739330601e9026997f086c93a479380a61e4a2a6c58b0a9910e62c68438997700fc9884b3f847a3f2a58dc43726392a2601f91d694eb0e9c8aa914b11060614339812909a9278e23993b293c3046c0bf488785964922441c3a70da9219e0f7925490c714b41da86e0907f50341ed47d78cce129a3afc4730ebd1f566898d110a291f1e8f381848f5b452c36b47a386a60d1c13c479d826206123afc4e30a751ce61d890f28e2f0e6c30482b90fad1c4629a83bb0dc11c3e1ac8349038609e2382c2a70556020c9bd4643870a4d2417a4595807a495c9db457b8bf246022aac68325ad154e1dd931e8a9b00dc13a81da8a27112c28a450f8b0e21120c1d1a1030510e601e8f58884f016c11d87ba884301648e1428f9d8a4a54975428b80b616dc99d40f782de05c4145409d80120ff204dc65f0d95001e22885fa800b017c06e4003800a000c07b809b084e001c9708cd4800f03dc001842119b2027465f800719ba334404d8135000a05bc284850f02e205b41f2845d080a1c1466681b1007200740328cc509a612b45288ad903ea07c41479338884f03dc001842119b233443188ce0884303dc2a6428f85060a341438ce91636333204ec003013a03de07b81a980ae154a07bc35506be0014003811100b60a94039805d026a03dc7118e031a86378c5958287233238fa07bc0f70222016c039805900ba03c4284850f000e134c1aa835f054a100c09a80051f3e06a470f84391b2612b454641a9808204d40028405082234ec6868ddb1c4e0204387927f1c5d03de003813502220d7c28483550a1e05b402e807500b6016403982a509a62a1c7cc8d8b1b0e0a1c695400781ee001c02e8110826f02dc2fd40f78006001c09b842719c23344210946c800f000c07b809b01de03dc001800728da334207bc11101e2001c14781350af603dc3188e1e81ef04d4147800701e215ec1aa805b06be015c15285090a260164002850f01ee34fc6998d2b080e06b43cd81a9237103de09a828f000e03c42bd835500b60d7c02b82a500b201040b68555079204d400284071bbe364c2c492111f3e06ac93a84a11a1e1cf407b8d688af70d5402d835f00ae0a940b68dfb1bfe34dc203855580e64aca003c0070006338407880071c4e000c6708e07026a0d7c1aa8e430222016c02b857b25360a946bb845d00e62a2a147c555051d15ee02d80571bce1c146a2445580aa1f1a147c403000e000c09a809b19a233542a68cd9051e1154666454d800603bc04d44558e0a038465f443999ca37fa147cce119aa16640d88403026a00140b7816b02e233642c4803908ae00741f180c100820184250825d04ea32fc6608cc908ba00ac2ca409d81c2026a003c003000e10e49cd4007800a15fc00180070b5a174411d939a800f00142bf80070b4e1c3c43185d1008a09d400fc0eb047d001e002857f000604d41af850906aa0d6c28782a7003e027409b805700b250c403993030b521b9418f84db000d04de00180051f3e026a04ec0051f3e011200fc35f06aa0a9c1ad850f19a237ec7078dd70e22007c0228867005a34dc09692e508c20a4c2e8888725a9007e6fd80551c1e05b402b80591a6e38ac6c5846105261d0c99f8a08800f05b44f18a93151a4b7c5414003800a190c001801f000e02743ba9452813b0014001801f0806001c036809d1f3e1f6402280f300be15ec2048d70813b0274003401f80da007c02280630f3a03ca04fc15b1b2d02761a683550d5a0f1c0b5816d167d007e00184031f3e0012001c005000e190c3ba8003051e027c70f801f000a001c04e81370b5a06c42bf85d508ae15bc22a85fa826f000c04f809d0c86001409b81b70e2d04de04f80031bb6011c147809d000a001c09a8db9004a01c4386861b251a) (ReplayFast.packedGroup 6 0x53d614990ba9e4b3c9413390369917146c28c85171915511e76f81611f55352e0088d4a9ceb452c8aa824f076239d232ac655288d4d261dd9348a9e70e6c1cc8a64a9e3067c4c654ef87461e72158c2b129dd4e6e9cd87dea79b50149e693d2a9df093414a54ed83720af482154eb858a52fa6f5c57f0b0e1aba52eca5d1bd553a62bf917ca9cf07bc1408738a9cb162c0ed50b3a1660c0c837519580ca4652a4dd49b17e1538e31590b4a56b0eec0b586bb071e45b495a54e1836a006c00a814b064d537e2fa865d0d913ebe17182e11f5d4d260b686bb22da4d22a6ec5e10e2d536e0dc8ab8a9b30b848214d15871634524f0c38b01722782a6bc065232553560bf939f04ed534e10a8ef2a7130e849c454d18a664a1aa67c68d029553361c183a92931532e1c1809aa9930a4c83d54c7807609daa62c52119354a3e19b928ea9873b7c770840b1db519162da8644a9830e7c1d38c2ca97f09341b886faa97b08ec35a5267876207bc1d3886724ce0c7aa5dc7d30d860b7e3a486fb05be09a216dc24d06f21d2437d82db1ca552e634684f30d61376e6ed8c930bd62d3a6edc5e71bb515ee1c6857a817b071405e54b7871a194c36554b5871a0d92a59c2770baa162c2fd54b18116110aa49c685292552be34386e4817b02f413b54ad875e1bbc1e354ab85a60c7aa54c1ef0762453aa53c1ef076245e2a52c4910c8d528e1db85670ad6184c9d454a18d7a0b541b2549f8ace15ac309549d8cbe459aa4dc329185551b60d781b104810d0e0ee930085870d0c161946ca433525c90c8ba2a9331bd41e354978c12181c5c9549585a20c82a49c4f3250d4c361e4930ca9230e541cd8c2ca91f52342aa53fd84824ff4123548d8be6522e32e86c69f170ed47c54175a3021b2c2f685f302e952262d5856ea90f197c36354838dce43caa40d14b19f14b7e1d992dea2df07bc8b7529b86b24a6a986c055261a3332a3cc5cf048d51de1d881ef28ee1cb43f0888327ca19cc30293f4a8ef0e9ca098185018604a4a39d4730e713e861d486ef0d0e3e82a39c35910cd4ff601893fca8db0c7c0ee8294a8b309dc2c59458a8d707ec152546985a20d92a31c24f22d6517e13c803728b716140ec51b18caa46c2a2cc03103b1515e2c2827a8cc7198c32a8d3a9ae316b46b854558cc61adaa29c48728a539d61d38e74a8a719cc26a4d23873e348aa27c3a1272d513601f9318a8930eac1e354478cc615ba328c037006a0bca326c6510a9e1932a22c39b272d510e1b582689a77183c69d41418282154aa1fc5d5287b16cc309543b8aee0702a1bc009024150ce1c492f70d9d50c68fd938ea85f0bdc01d82f4a85700bc11f5429874e0612a12c3890cda1b3aa09c3a7030d409e8138c0106662ae2a06c21f1db14f861f9843a81530954054931aa7b711748534a5d826604bc52e53c58c0a030c15453b382821c0a9d5c5870bf9074608c81d105f14a6e36d929aa75306cc0d882a6a73b07ec381805f05514e6e3da8634a71f0bcc98f81d6a21f443c8fa538b8b1617f29c4c6750db14dee16586650cae344295cc6bf25714a6e14e831e8613158c2fe424ba2964a6c1cf91552296061c18480c30eba092c1555379828204ec00e5373a6d60194152536d8c0e2d02184c3a111060c240c24d658d7a35929b5c2ab054a16cc104536787124d963308b2ea56b4f4c95a85d520994d7e33086e728094d268c085ed256938be1c38e2e9c670eec0a28e32a68b123c28a4e85870e0464742534186d60f02709c66d1c254cfe0838168a67306bc0da82f4a1970ecc86553078cce4c1a6fdc6491bf539f61d39155229639f2993c3b527b54c7e179858f05ed4c761d9831ea623019c0a74d2b859634aa6d1c24d1b454c2e17a8365036e092c1345307823a4b921a2c72d06894bde17a858b1bc54bd63f086d88ab3162c8be41e387360f020f0c1e303c21562972c4f322b14b8e2998192a5c31a1c19050478596411a96fc533028a064a96dc69526e1368e3058da2a5af08ac83952b39d8208ac76a522d8b4e48b2812d02520724ea47705025a56608841169024a56f015c02d82a4a56b1c449d5904ca5673b0c10a8ecea5530f8c9cc803904ed00b61c281cd0059499e339812924cd4a6e30293e4a4cb123433f86571bcd3b361d3926527c9334678282271d992bde57b8ce1046233428a7c3a7229d4a66165831ca4ff3b947d881551fed49d6939823119c549ce66982351c11498602c8148a493376410e8cd2a45b16a4372522986b209da910c72d0fc2220a90ec3a719aa04e493252198c16329a905c2e906c9480e0c5808ca3e3404c8f5c15b1dfd479e1658687063d476e02c814e805b00b413b514f849e0a948bc80c30c0a453a8ebc1cf0c8546f602d91fca35f0aac15285b32347016c1045199a17642dc30f90b8a293100c2e2512b8492090402d9242a0cb0924120805b20c9443e8a693e49b5b0ee46d650f38d0e1c42865c68d208f05141904205840a4114101806509ad3d4e1658e631b7a1af47a9502786760cc45574fcba45a193a3dbc53507761eda7ccc2cd01f60bca7c5c6950dc93d661b6836b12c93d4e1658dbd07621afc6884e8d8b5e1a62745c1c304f53a2630891da9b5b18443078dac9c9f19940e582f884d709ac1b587491c9d3a160e482f29bf706dc17a47b78f6e)) (q (ReplayFast.packedGroup 6 0x141c1ab835d035e164420f86450ade39fc18f85b106060a9c73b828916c53c7601886bf0d7a06bc78e85910ade16c431686270c623a0c7238e4c9e3b3cc478e4fb58b32166c6ee4f3180621afc35e81af0b2215bc2c985af1e623cd63168ded165618c46f04f319e6218b43188f3525ce38b45958e209e6b03b45958e549e6318b47878f310c62395a798c43525060f7c74384510c623942795c6271c613c76313862d1d062cac736c6311c99395e7308b2b1c8138ee904861b197e37c48fc8ddc9b5b00442214da384c63c7267ac58d2ab91ef625585a10cf51d6e1d291f30c1a1cb497a4759818a368a39bc6bb1b5915462c185a90ba114de1c493d0851f0844147433d870a4584734861685fb01649654191a8ca1a9435082fd032214dc19e908e8a6f14dc20285512b0608ec8404551a60a104c9be8ed88a6f422419ec23b26fa560a0c8c53705fa519410684030b061a742d486a50d421d6cac18033047a2c6c1f08cf50322441488a81eb21c242d42be833d093a057c80585510d0a133492b8513087a444430986232225154621082ff23ee1cf48d98f0701d63cc219ed10502ca3efa0c8c6a10d4a0bf43ad8cf52b06160c201803307c2519411e8537041a1a740c8912721d2417c85f82e30afa1544398861b23ee1dfc17f9013067a129c972848b23b50cf619e84208aa306f478382631e6a3e7c891433d8d421a9434e9127047a417c2be82e3217e12541068551099a14cc29590130efe0c043ac873d067a46cc1df8f07034e05e479a4551893a2c6c28995712245064635282fd0d421d6cac18b1b0b06100c01983e1092a519411e8537041a1a7420290f92afa412c171857d1cae1cc439b861b0f7a193c2a892eb1ffe06442668e3b25c9064620290f9032205947da41918806412c171857d1cae560c01983e1092a064471d4e57837a3c1c1318f2b1f3e43d20c8c7310e6e186c3de864f0aa24bac39f8fff1ef6064479f4e3b8806560c01983e1093a33d4289862f21e933d672b8e3b080a39b23adc6a10d4a0bf4201905119ea4c140af91ea8eb31d6c3ac92390c3655ca67ad00b2026104c9828ebe8a6f0bf420185830d3a16a435286a1069e1af435f8e6f1d3639642b78413080a06bc0d8933919ee38f46ea8df901f24144171868d1b5e0c0444742fd81e21a84352858308063f1401e83e107be127422485371dfe33dc67a815f0a2a0bf475f453782ce056c7378e6d2026145417ec53f099a063c17e8536ab07560cac290e908124412ac2c40d08264382ac1ceff1dee10147774fc59f8a3bfc0b28eb09f8b059c0b08fc49fa30b841718fd0ab03057c75f54658b0616a4a32557f887a1162abed305214d55ee108907aaaf3057c8055575804255d2abbc0472aeb0864038522f8b4a48baab9c64f0aa24baaab8c62f217d55be1418ccca27b0f9c62641e3873644f40f1556d80ba01f2ab5c52b270955a6281854a9daf55a476582111dad55a6114821d205d559e11782292075559602d8206a86f004ca1b5563816e09eaab0c5eb14f9557e1be9533078d55762779158a55b16242fd86bf2559556e15f9340aab31bd49f455578cc254d2aaac6370f6a1e62a47c6e7290e1c442f6948ea9971bd4a6546df87721b7aaa9ccbb037207aa2d5c5ab07f153d68ee853a8bbf17b42ef54df8be619a436754a5818a4d8a3b3c24d0ece33e29d4c38d29bd34ce12b8d329b9f146c6e7535b874a4d6a443c387110d0b5616a94a49993019c664435f86be000c2f0834d04f91c169d48704a5fb04a497e502980be40a296ac5c925a9528627584e71865475e0b794a08b0316048eb4ac189d6139c560508d85ea3da69bf82f29ec342347b08f8505123da2846d08d29ea41c2aa8c231045e088c764554fa3ba4f92aa6c3470641552e0088009018155264cb921d1269551e28e8519128d55162c683e2aa87127c17b554187321e72a9fc06524a554f62dc856e9a9f115c6a7553ba0a61342a9cc22d04264212566c5190a2e2b32a9bc50b094d54d61c486ceaa670d441a382f481ff03fc090552b835e54aa93ac4fd087549ce93a9272aa63146c28c8ad2aa5f146c28e89b29a7f0e1c69f4f9d89163e72a96c48b02a54d4e16793529a5705b46955275845e49d2a8dc6a905ed41cea8d9072aa5706cc13c55298a32145c61e4b898a32145c5c441e386de078aa93c3871c4e05fa797c26304c23cbaa92cedd043a41baa91c5810b0a0bd2a90c58307c11d5e28d851718a90c363ab830caa3f139c2718c50aa3b0ea41d590449373147428c8517137119ae1c4866b0d9d546e118822f042e3b52a8cc3871cf20bdc17a81af1c4d541e0d79506aa2f0f7c007856e816302c400e4f9d859a3e72a8ac3990781544e33782f4aa23146c28e8519137d543e17c82f7070a075a6b1c3851ac5543628d851d0a2e2742a85c3470dc954266018d2318b5541e0d8823eaa0b435487d840f1de1540e2c483da9a9f16246a75501876a1a3ca5554ff86da0dac1b789669faf1aec1658fd6a56753fc11a821f256553fea7f821104524acaa7fd02d043a3b22769d4ff2a0208541168ed2aa033b1c110902aa9ff416c77c8213211541cea7f9073046a3b3aa7fc21d043e3b82a7ec05f00c24a62a7dc51b0a32292aa7cc51b0a32310aa7bc38702d6370e8b68dc306c9423614682872119) (q (ReplayFast.packedGroup 6 0x19ec3258d7a8b37100c2cd84bd1b22055c6b384a50d6504161f880510806141c2868b3907e2017401883610a220d7428681af01d60394046801d020a1dfe2c88cc087e3014420183f10efe130626090608eff0fc403f905f0b621dfc3cdce050c4e39923bfc3f120be16c4028807f082203c438fce0108ab189c72643f180fe014411b820d0e3e100c22a84bd098612841f8445586ae0d7422a831f08421c7c1f8cfb5080600c41b0834f06ba164425e83df2506125417b81db016e09f4595877f080e39541f88f311bc235ac72883030c7a4c8c17287be8eff37f43188e208e3f166c712841101e2388222ac45520be100c0188361069e14342ad859b1c4a10443458e21084212f45958f51094e09f433381da8b37102c20380f11c81115622a86a31c79115620386a308a9133e7a8827c88ab03c472c43f18ae615d47288b2b1d0d031e3138e9680ff014411b823d041a37a4704807f1c5201542d280c708aa0bfc1818e7f20be156c2d78e77251a1d0c3b183f1084242042018361069e143472e84051c8a12f45958f51094e09f43338a8887e312a41f8845b211d11561ab835d08aa0c7c345905e88ab38a47048de906c20d5c0788e4501ca0a946a3828708ba2d92063c23d046e37a403f8e290b4a3824106836106ae1ae41ae831d1b3a1dfc18087430ec603941528d47050e2dac74080c70a92151c7228ce91cb9031e28d8b6880ff08f470482371bd20144201807f018e0a241438e772242351a063c0e51bd23674180835d06ae0c741b082a507fe03c406343ff8d7e1aec606407f847a08dc6f4805108061afc1b083570d760d748288e7f063e0c0c03f80e5054a03c460680c79c8a351c73b845f16c901fe11e8e09046e37a414482871cee301c6a34051847a01fc06380511c51031e03f823d041a1e6c30d82371bd2382490486bb00aa169466691f7245e4a3439f828305fe031c25492911ced014603f823d041a1e6c30d82371bd238240288d9d0d7a1aec1ff8d47050e013439f81e5246a164c17f84cf1cfd0ffe11e823700fe3824106879b0c3637a435f851106c6141c0d78c071cee167c14481e707fe0c0c3228e7e87ff39dc704858b01cf188c73940518d7e1aec02892eb06024a342c981e5209639da03fc79b2412186c11b820d06ae0d7422a807f063a039c2cd8cbf07fe4bac35e85070d76143469680570e3e36ac7878d9109a6015434c928d0b5e369238fcd990a0e1434339830325ce13540f38d9105123cec6d243ff997e166c1ff8d2d0e3e36ac18191f703ce364414484292242369238fc6bb064a364402a8ccd245e4a3414184a9252236921ffc59b25d5039e11b835d06ae01fc18e820d0f36115490486bd0d7636241ff8fb51bba014c3c983ef07da37dc25486990b5e38ec6f88d3508b6039c6f043ff80fe08dc6c4835d06ae0c74106879b08aa4b3c1b083ff0b6a16c46fb82a71be20c1438f842916c60a3484443ffa1f2017435f86bd035e15bc2c78df31e3a37dc182863d0cf612a425783ff0852379287cc5971bee3c76192871f82be379203fc07f0b26417a03fc20d046e1e6c22a861b0d7a1aec38f807f197e4c8c17f80c71e3a16d4267c4cf0d313c76904820d0c364a3499182ff197e144435e85070d76143478e86990b5e03948dc4f1d89520fbc0728d3c818f08343cd861b246a03946a8407f8e3e083411b879b08aa48241ab835d00fe37741f784a91e3a3cd418f80c69e6b1afc1b083570d7616bc049861c9e3b38ec84440c7846e10846b08ddd041a1e6c22a8f1d0f4e48e49048df72546379403d84bd250612546f985750c7a0b94327407f846e1c7c106879b08aa4c4c018835706ba06bc787831f20be01fc6b0841f20c213040b28de480ff16c46f8805908424644a0a818100fe033c69a828d018d1c7e38f8f3500f6414279ac20d046e1e6c22a861b21f2039479a50f9846e3774027908981ca34d238fc20d046e1e6c22a861b0e3e039479a8ddd009e34d279accbf00aa34f2798cde100aa388238fc0e50e3d301e03d91208e3f1c7c10682370f36115430d8f35197e0c0c6a8471f86ba0d5c11b831f041a1e6c22a861b0d7e0d8435d871f054a3cc46038cbf051230346a64c078d7e1aec69a828d181a37c238fc35d06ae08dc18f8361180e3cc438f82a69e6301ec5b14c0d8b621872603c35d06ae08dc18f86bb180e01ec8908c0d1e6237c2603c07b041a08dc3cd845505120d741ab831f01860f9435d8c0d180e4d6c3ef87090c6211a222ac61b06ae0d746ec859b08aa0c7c70c8303246a47dc0f3804d1bfa34e435d841f0e3e30347088f318c1a301a22ac61b241211546fe8f0f8b6a417a22ac6bb199a47dc917828305fe12a49488e1108aa039469c479b846e08f410681af0f4a1e6c7048dd91e6238642cd8f0f1c2a1afc94992851c1a16bc59590359c2218947004f318b363c3c70a92931c1a417c9418b2b1c0a380497386251bfa16c4708479b8f4a08dc11e820d06ae0d7478e8de91e6238a402a90890ce61e6c1819235063e367481a87430ec648bc254814d0316351c22e908f81e23912844c23d046e08343d28f1d1e6238a473f90890b5e417a844cde91cee11540d68d4701ce3912840c6a31d01417e35f86bd035e16442b74f31847a08dc798504b85061872798cde90d7e0d8428886bd06c6) (ReplayFast.packedGroup 6 0x49cc3df8e57004639cc73b881915f6345a24bc6bf0d7a1644038922520be16b43df8ce280e3417c2c8807119a635ec3148ce30b4e33aa038ce5720be088401180710c6218a43868e771d0637c478785a91032347c74a8021092e33ec2398e65086631bc25e470da0be164c11080230d76169c7398de91032345c01092771b3901c60248e5720be008c11086bb1c1a376440c8d0b00423cac70487bf1c7201c4386861b2ade1862795c5a71c22492457d4d1f9a1606b468f4f1f9d2232ea6a6c45d08b6353278ec21f25cd3c3e70882191be13a4605b91b49caf417c315862f0c4238242d38e109c7301b49394df789420bda1ffc28307fd1f2e1ab835d0b5216b471c87cb1bb937b63168dfc9b4b059c7374d9d8432011c9b495769a5b4a246964d918d7e0d841ab86bb0c2618642d982a49aeb16cc30e4d39843e3762680c6a91cb131be27e84fb15891f2e18f821d240d1f1602a87ca8e27087496444238c1618246374221880646d420184bd1a021c4c011803b0b0a075c211822108060d841a787d90f8a34966928cd71c42104c7124d259a4a336c2028cde9a4b10242068e409a03008ca268cfd869e0d7433382f68e2733f4211822119c638a42068409018e1c4c7224cfd8442108c3c984031983008c1b0834f197646d43e2c0b70f891e4e90b8cdb081e3882211c0f10f260884011905f06ae0d8402b805b054a016435d8619084638846fe8bad8c5238c2211c35706c20a9435d8619175a0b9c6c68d950c523692173c50706ae0d8415286bb0c32064c1ae850d05ce382469c8dd91c2216a419384db08450b9e35d861905ce37843148df085cf141c35d861906ae064c1738d410c523532173c6bb0c32141c1ab835d0a1a0a1c6608e771c9a16a422e832709b60b9a660c28708c2085c5454bad880e1c7a3c9c403198115ce0d5930c899f10442028e28897f389472e84071cad08862018221099e127e0118bac84430884073c64b0046039c65d42218806105420b8573093e08cc11081af0b221e4c6ec449f87ca008c35f851106c6141c0d78591289a417c25e87930c8a0b642d88495097e33f47268e651d2a127c748863d0c9e1ee430d926d228a369267ec5910c3e189c67e44bf897e187c6f8457387ca100c011944d097a199c2b944cfa0be16c467584030c96338c3128cdb004632ec2c88361069e35d426743f199d6333c1b08357054e334c10d83f09983008c9a74bad80ba4d3a325c1af0b0a2daa1f8c2891505014635e86bb0b6a0fc2011ccc100a2008c5d681af0b221e4c71087130c9533065d68239004606bc660858f0f2630347144cc180a2008c5d683610a2206bc01f859120be1e4c0fb81f902b636440b381611c4a359c25091fb01f6464495291c924065462606c6311bf91e4e35f86bd2a7901460118bad0472014435f86bd035e338c6698cd70b7215bc2c5862d19cd008e0288023175a08e46718cd30d7e1aec313943d19d51c4e1a7835d085a1c4a082c10509791c4e38984bc820b1284aa14023975a08e41a7835d00460414201840d081212f472e8e450e27127c25082f7198104165d682390046382402483e50d7e1af42c892251cee1e4c3c08713020a008468b8c071e3e30323c9c023175a08e482f85b71cfe1afc35e8591244a39dc0fb81f30b2635fc8fc87930952351c84a8d9c820b2eb411c810480472eb410686bf0d7a16642078591244a008c003c6bf0d724a4c3df8cfd0c4e39340038e8299fb1afc35c8e0d000e38023dfc6310c4a3842011cbad20be16dc0fc81f703e61afc35e8591244a083420785990f4a48246bf84a90f5649ec3df816700451efe207859900921e9490483ed1afe12a422d845d02b6353484a8da480470124038802100463404094814f19fa03ec3df8f1f1ad534066f68d250f2634026f6cded0f2639ac78f8e549bdb366478f8d9499fb33f48e18d009b571af435d85b706361a626bdc6bf0d7218c43168cdb000e339a69accdb0822337a660ca89007e0d841a78cc08ae715cc2ba8e871ca235d471a4c299a721eac93d804700e200840708d0a81c735340718d1e8b3f37a40238e091cee4a343a1927b2aea345c01b87630b3e06bc2c88f1f270e397471491ab08c23b146a38d9d1852017c01080231a2e491c6b94d2d8d7e0d841ab86bb0b624484152861c99833c7ca30827c985337a40238e09244639da073d05f1c1216c473b8c291a2e09d40734c29a0be16c473b8e0906c20d3c047827d1aea30363148e44975b01445d68246820b38a41068071080610340b084bd020a3972603c1671cb92eb62e4905e96d71afc35e94889673059c73347bf82ce05846b7479b82ce3792325c1671c49166eaa184bc897f37846ee8d751bd90fc625f8698820b12846b940c79cba103c66f407f8cea37dc1808daa80a308dc028840300fe0fc408292bd018e0d741ab831d0d7a141c35d850d09a61a642d7859b1e5637f22cdc40b0f35031e82f835d06ae0c7435186891c3a1af435d86990d4616bc063410587e201fc0288403046e08f410681050b36141c28684db097a4a0c24a84a10c9636ac0ab8d7c8c970d3c1ae82f706ae0c747da864b1b1237746b08df3060a12c41728bac8c970c0c3258da71ab236442ba82e50c7a1efc8fb464b9e321d043b0864b0962055c6b3464b86061ae40ab8c29175a)))) (q (q (ReplayFast.packedGroup 6 0x143411d92d528ce37e23a0c0071baa0b8c34f8e9a851f3a0470e828f0c6239621ffd2891c790a3e3168b2b1d1d079e0f38df9251206c435f86bd0a0e14341ff828f09a216dc829856f047610be2c686b6851f39bc71e828f07fe001c6ea8e1d044636ac74e84ab297a2b0a1ffce6f02be36ba147c1b10d7e1af420582859d0216b42c1856e83cf39bc0038dd51c3a088c0f38daf07fe38f4142828f0e7a46cc5b143ff9b5e0c041ab835d03ba0c7435f86bd07fe16d421781910b0622d42b7442f83ba001c6ea8e1d04461afc12086b710824a121ffcdaf03ba39bc0038dd51c3a088c283850d1d3a135425787cf04824bf20f3ce1d03ce1cf43a091b30ec20ffc8288e9d0b460c0c35a80071baa1f3c254867b0a9e3c1c0758d2887ff387473781e70e861d8c39e91b3000e37541118e3d1e6a10bc74b8b6323f20ffa5b1c0071baa10142058e591d024e045958d29037e3a3a541c00715062d8c0c8912a9e6b0774737850706ae0d74286831f09a210840b28d80885f077479a41e7800e375411181e71c7a169439f83ff81ca35520f3c0071baa088c8288e9d0b460c0c21781e707fe3a5a93bc24f0e720ec41b288670006017c2f0942d04f149be1d8824f059636f471b817106be194400e94fd28d549b61ac834b05e50b9e01f8cbb26864c62058c0a5016102b605692b08143028408f422185ce0882911d51f2445498e2c58844a48f0034937523baa0234ea917c0d7034d488e62984df18b1485e2f58964a42b271c8a989dca29b4d6c8a691f2a40f15ec3549166a407035c1db918aa403118479e51eb876e4c928f3c52d0db9476e2fd827aa3730e9c8d5c79d09c61c928b1c3a926e145167b994c921a1449e1d59178a22b02cc13b4ee38dd6458a765cee3207608bc7654ee3aace088c77150f9874e1e7285ed03904523b82856d2630446084496b4767874a1d9a84ac3832931423e13382612159422e1118edca113098c7025081800e07ac1318e009e570d847954ed5844a083c1138ed4a097035c96f417f824a05fa7dac37d1e2d3c861318f209f2b0e64aad4f33816605fa798d5550a753cae00382789c530eac7144f1d87124f3a71cc6eb070638e2787c1611f293a568ab91c69cff4d7c0d34e778dde0ebc7184e71875e1a1c19083491caf1bbc78b4ddd8716377272ad04d0d46350a728c6e70af539361df81a69c770eec1564105820a07aa71cc3af078d38c61be83c69c530dfc1e34df79ce20f1a6f8c6610dea50126eec0b322d536761d8868d2395365605a8d3e9b1b0b2c69c4d7b816a05fa6b5c38f02fd35361dc91789a7319841c482f69a3f0b2c1da92e09a030b2c67ec3a9063933ee0e182f899a70ed48f34cc1847a0762637c36d228130a629686e90a95303629584d0975b19c435b4afb844e083c84544d989b2426a3e2c52b09a51efe1d592148f371a6c826477f84c23cca39dd5332395192e29981a68b3f0dfca56459b89d614ea29ec2b9238d136685e84b11fd9125e07880eb08ab3cb40f582612151111e2ea85d9055510c62ad9474885f0c0c14481e685cf043c085894884432a740868940835b09840148447037e4804a2e4109a75a129a082c22b044642aa038c4510b0e0f6c24d86c5255a14f42424023807e001ca13941c800f1af435f82210b22417c0388105000e390401184951c02042472281ad244a11520d6c1ad09b2059c66d41ad9bc208c471092e70c4e39542d78e4c8213001c0388e01020a390482f82210c9616a42d68e211caa1cec6f04023800e01c40828e4120be141c1ab835d0a1a008c722864b0b5216b4268831f02be05946ca81671ad6108466d4023800e01c40828e41004604249cf81651ad5042603880070442417c011944d05b204147208e510aea1c7c2d885b30b5e388479882e71ca9038e34484d0800f008c65d80072732114c1b0834f0211001e82f81ad0b6e16bc660842f0862088493980070b3e338a003ccc1086210bc939905f035a16dc2d784190b2616441108497000e1e9430d80e31bba38c4a208dfc81c71e94904822101c638446ec91f91851038e11087a500921eac93d861b020a38ec2cd8df12aea038a2cdd28d0f35125e669862719d506b6660842f004651348e68105804651341a7835d035a10b408241ad892e01c40d68e44892f008ca26834f06ba10cc3ec859a835b01c424b8e510aea06b224bc0711a0106b6038905f00465134110834f06ba192417b877f1c4238043138e4d0b6616bc6f087c51ca901c6011944d069e0d740388497035a4a0c6fb41ad835a2bec82f85af0f7d2bee24b81ad0b7a008c8e6944c903308c469c4497835a164435f86bd092e48943df470d9c623a542558e64893f37f470c84ab1c09125e0d687bf0b2201c490881ad092e18c470244978b2201c426c905f0b5e06b411086311bfa376478e8e1885cf18f4951923b0c9d06b603882e7086e382421a8e5d092e38a482f859104421afc35e81ad1bd248943148e7685fb47349cc42e780e2125c82f8023289a00fc11084bd0e1a11ac67e82fd00fa015c02d82e71b2235346c48d8d042e2afa0d6c21725ce06b473f85af1ced125e20f849e87e30c7c679830307e1039e0b981a680e301c482f849701ce1c367148dfd0b4e2eb224bc071181a417c2d887be80e3125c82f80710d7e1af42c892250b5a) (q (ReplayFast.packedGroup 6 0x35bc9bf8e670e1a4dd40de80290faa3e7c8448e6081274a2402b4071835a015c03892890b7a389406384bf0c5a3812038c417081610449448cd71c422cac6f68e2c80af06b42de8051000e0d841b1834f06ba206402b824501261aac21181e7085e332c677858d26fe01c47a882f31986339c65e827f084d10be00383610a220d8c1a7850706ba143420b8dc11cce16349bf80711ea20bcc6b78e6104fe1f54213c2e104ce29aa211cccf082e37920f3c00706ba0d3c32482f50b7a091440c835703ce332c66f82e30816108c66b9051063a331c1808a9483cf001c1ae834f0c920bd440c8417081e370471280250e1a4dd40f3873120a2186c78c8d98812706b42de800700ae091440c834f06ba024c17a8a99084e0b8c5cf4427967233ba049c1ad0b7a001c02b824510320d741ab80510d360c7c553809306622aca049c6b9158e014437b807f8a362b1202bc1ad0b7a01440038361069e0d5c1ae88190482015c213842f00fe29c434d82f515322a1c15a809315e910be019835706ba015c18e80070b7a090440c85070a1a10bc34d84532ada134a229c00706ba0d3c17a8033084e0d5c18e85bd0482206435f86bd0d721aec34c855b0b5e0f7c2fe84a308a60a3c5358741150d128e2889350885f16f4359850d0a0e135401984270b7a001c35f834f0d720d749bf93ab05e6128c9958719051e114c322842f0986466a38cc6bb14da29fc53c8a6b0cea06ea03fc6bb15920d5c1ae831d154e141c28684d500fe2b0a02bc0070b7a090402b470d85c6399a2f2c2e31c69127e1828d8883cf0d741ab831f1bca079c735442399e6001c665835706ba333c18f81e7842217920d6c1ad00a21cd435680510b06079a142c0070509079e35e86bf0e32079c2b385d0850b088c1178cca83cf1af435f871926aa1a8435c8b910d4e141c2868b6b0ade13442d684270f9e079c543849f24922a7a0f3c42706c20d5c2d682a70a1a141c26886bd0d7e1c6435d828503ce34949c0828f045e29fc5348a790c121c320f3c5ad06c20d5c15382850d7a1afc38c86bb15ea1f2c21181e68e33541c38c4b9f9996059c6e04b91800e0d3c1ae8b638d4e0bd2543c0071b6e0b8c70a4a83800e2a0c6e882e51ab92a0e17192128f9f15fc2fe428f800e0a3c6db8d0b04ce383239ac73503591eee2d6823b23451cd607580f10b0614441b0834f000e09dc35f86b90bfa116458d47198b924bc20ddc0071ba60b846be41ad80a2001c1a7835d0f761f3c0d682f301d6001c6e28e0906c214441a785070d72143468b8277234e0984588852912a906b63e787bb000e37147048223000e371407280eb01e2351c68b8e45035a00a41308e7303761cd438c945d088a44d23e7c0071b8a0b8c1708e7b26fe35ca3ddc0071b8a3824111834f06ba09243e782f51cf60b8c70480071b8a109c535826304c21eea3e7cce30d52301a3ddcd171f3e39ca3a0c6270c5a2cac741473d800e089c10d8db28e27001c6db46ab9a6a105420b8e408c8b382470084071bf9165e113820f1bd1133e6a38d41080e34f2261c42f04c6133c73044a38a1a4cca217d0811c910a3e003842f051e3722217c26304c2346a213c00706c20d3c13b8f9f1e550ffe0758276851f0994682428599d6188c67341e7800e0d841a782790a1a141c2688e1119d6399438681e7081a2cc2100c2010c16181c5cf4201994618245c841e7800e37341318e8280af00cc93c405180ae33dc1008e8100a2079c71e9051051d079e0038dd50aee08a4012840f24be059c3d38e6f2366109a028c0071baa0804740857703ce014402b8cf704523a742cb8285251238f4207925f02b605843d28daf1b02482407d93371afd0a161008e9d0d5e3a040038dd500ae33dc6fc87130e7a46cc8c3937f1b01080602b8cf71b4a08043528e9c8403079c02880071baa015c67b8229004a1afc1ae850d0d563a6c9ba87310c361c4c6fc81b10b5a4b5410441e783ce0ffc0f381b10d7e1af4142805719ee080414744278e820702100c599000e37542bb805719ee103c0288229004a497c0b381610f4e1e947378d812366482407d9375038235fc74d82d90952128c0a585010332048a0f3c2ff000e375402b8cf7045200941ab835d1bf20c7c18e9051084d01460038dd500ae33dc114802506ae0d7402882ff03ce08046fc831d00ce109e71e91f70e7a46cc9ba81671d3639bc34e874128763a02100c051000e375402b8cf70452009435f86bd0a0e0d5c35d806103ea01a4032820103f6064c71e92330b063a04207859915922a1c4f3914d2435079e1ab835d063e0194190405180ae33dc0288065051d014600a86bf0a220d8c28381e71d3a109c71e80510c8a160c21744279bf216940f38e9d000e375402b8cf70452009435e86bb02ce39bc34f8e9b26ea1cc430d8ccd25d636bc02f84c31aaa1a6414985af1d2d079e6fc8041000e375402b8cf70452009491a873d0e8646cc3b193751d36109c03381e71c79109e02b8cf7051f056c6d741e799ee47a494e8e6e80af001c6ea83610a0e0d5c1ae850d1c3a088c0f3805700b6017402c8d55054a37e471e8daf063a0a1c1808a831d3a136c2588b6683cf0d5c1ae81e7051e1f3c3dd86a5084e0c7a3e7c0071baa0b8c3558e9a8f770a3c0f38007069e0d7435582f50f761a9474e86bf06ba) (ReplayFast.packedGroup 6 0x73c01b87050c0a1cdc3a086f70d421ab40cf819b01c24f0c15282e900ca135c3b98cb90a5227723b9ca5d1d9a28a419989ec8e83093c3989143039e15b41ae83ab1c6e0df48b68741016e03ac07793c305d249d49544741849e1cc48a1856d06ba0eac8b0870f1e3d1cc62b680b7013e15b413a82f90b0e0eac2fd80e1088d15b61ae8dbd07564584127837d22ca09dc0e6856d1cf203449b5456d86fa093c1d58d650ada03542f1456da47e0184893409f849e0d741be83ab013e381c1af8364813f02dc04f42e980c601a4152409f8756093c2b6914306fa0d74174836501ee4adc0e1952b24de00d471b870502f20f1c07080ef054a0484032878d0a12181441391b508764e1437786a10e62027c3a08e03045e33723a0c15f0e6b059c662409f8e6a027c66e473582da1cd40b38cf08e6b12ac0af8aeb1d9a27aa398ce2302be363a2b6c03506ba0eac71b824f0e0a0df42f085d5000635942c4856c8e33554485e822b046a3b0a1aec37d06ba001c17a86670e311c7e12090ad10711c661d5837d078e06940cf871906ba001c17a86bf06c21ae435486a70d361c7c795813704ed1c7e1ae800705e60bd435f83610d724eac38f828f0ca24a9407580e102424dc4124801326d51c7e35c871f0e6214a45a784e7168d1cc67028e5d0c5a398238fc9610a2e259238cc35d000e397a386c2cb24de1af40038f2b0a1e0bd237ec2cb0e051b762d8848307f9177e12b85de8d5719b46e594248c8b455c8f9445388a61b8205dc38f023602ea2f1c24f0bc51796127918b0bc70a948b5926304ed1716295854b290e197caae9385007a391a109c52d0dc2114c3714047a94a47ca012c0250426011c3b993228ae309bc13983648a23152c281850da8a2129a267c5a912b5130e9ba863d0e624b3c33d44bf8a5a1862182c305060241e2251cff506063f8224fc563059615942ad8d1088bf0e34a5b93a9230217bc2b744538b5e47bc8c0442f8d0e218a213c5a72605108e03183fa87e317542d8856e86af2a240f5430d86de0b04a8a427f8a563f62101c0391a9e0f8c0f3c58d0d9d06fe2eb81bb810e110a0d6c37d1bed03661fe85630885031e29886850db902860508f8508ba439a050c45b08be3dda049c05d0f8101fe0188cc080e30c0c24f4051800e374c1718e98805700ac03886a300a101c6049807f035a01c405080c701ca1e4c89080d9082a1c7a06cc0070b7a09041ae835707e1031e6f0841501ca333a050c0e9012706b40388819005616f4028800706c20d5c1ae86a30d520c7c12082a50142024c003835d069e0bd406c8a95066e2a92049c00706ba0d3c17a86b91b6637cc1718547012502861b08357054a001c2de824106ba0d3c17a831f10321bdc05081bb1b6637cc17180c68377001c1ae834f05ea036600383031c32374c74c8d5105c60a1c54040a18d722ac428d8aae80ff01c40d685bd000e09040d68071103201fc0154071835a16f40038071049200ac050927300ff1ae456380510a8e01fa038c1ad00e203c481a86271cd901c603881ba814301440158547000e0d741a7802b00a21aa417a86a301b201c40d692890b7a1afc1b085070d7214340df80eb01ca09dc07884cf01422a0c0cd81e7051e16242fe41e795e62c2406289ee837f014435c86bb0df106ee35f86bb1ae9036602881ad00564a242de800724e609243c98543000e0d741a786a905ea1a8c283850d018e028454140c78d72024e551851b154101c6038809305223642050c4a12392140407d84da812700ac028854700e206b494485bd06c20d5c35c82ab01ca49cc074879300fe2b1a038c1ad0b7a001c1b083570492512c35e86bf036207cc2b786bb22e5015e01983dc805700ac0d68007045608c46db4041a3fa0c84101402b80ae4a24049807100ae06c40d685bd000e1afc28886bd0a0e14340158dbb0b32028406381bb0b6e15bc94285711506497c01e87a524123b141f78d850082013c920831b01f634c406c91908377001c359937f02ca3572063c057012600ac2868511000e141c6dd80a1035a01c42de834f06ba031c33984d1178e3da435940c780ae024c015850d0a22001c2838dbb014206b42cc83c900e206c40ee86bf0d7a0d3c35c86bb06ba374c2db856f250a15c42c482f524be37244498bcb179a2f1c3d284d30d1a04a49208ba71a060e84582830d0bc60b2437e40a1800e12a425584ad1ba636ac6c2402b835a015c03881b1000e1afc35e834f0a0e1aec1ae850d0aee02842c6937f0ade0bcc2c985b70b8a13443d391b3018e2a645e68bc7038207dc0158ba70cea35f2063c1ad0aee015c03886bd0d7e06c4050858d0ade164c2e287a90f221ae4003835d069e4dfc1798671092a143428385b709a2024c0dd80c7095631dc28d84ec818f0b846b340a1835a015c0d885bd0d7e1af405085890ade16dc35940a1835a15dc02b809300e216f40508e2d1d0e166492f82e30f4e1e948d992090d66070476280011b420fbc2548daa8143001c1ae834f05ea06b42bb8057012601c406385e51506166492f803d0f4e1e948d99209037e3b1405041bd81f64a5a050c1b105c634846d3806501f6028400e40c7800e0d741a782f500e2031c7958b04818f01c435c85e91795024e03881ad000e1444283850d1b8215dc11580931c4a497c3d391b3230e))) (q (ReplayFast.packedGroup 6 0x6bc1c986a50656128c1d687d905f10eb63c983ac894751b435281b1001e006c0da81af063e0c8c1a383b32a660ed446886c9064a15b4a5c81a706f204946bd889b11fe3ebc81d432b836206d40d7885d06560cdc18f953310b10e4ea3695070b9e0b8407880eb00a21ac41c9819110bd0e4e358946d0b9e541c2b0800f16360f8422c8505219a521c1c98731066217a446d4393a90e19cca3685cf264e06443b942e181d61584007869d09460b8433383e086572174198885a85c3192400a804500a206c40da8325034e1c44a5181bd06561ae41708347063e20643c9839285c315ac2b394a30c2a006c007811f036606d40d7836507661b64447887d11861824170432b8ad6159ca51861500a206f42b085fd0722165c42b832b10f1165e00a8045036606d4147879306ca0ecc1d644a381ca03ac02881b10366005400d81b5032a503c1a38387054a0c7c0de8149060a0eb64478393866e22c20dec1bd10ae0afc43f41bd856a0ae442e405180a20ea41a381bd033e1b62182c305094506f60288347037a06d40d783a910b60bd41d5887d075e230c2b585670ac219841c94267836206bcabd9042837b099c0de43938c2a1cc42fe940086571c7c30490d10d4e433a0dec051075a06f440e83ad07520cb441041bd837a01441d788ad07520cb4461431d9eba3dc41858f42837b01440de83ab063906f6195805107520e4c2cb81bd10ea53ac45441bd864a532c0cf81bd10161cde2918912837b01441c981bd0a2e53ac44f4597917e532c45c8523033e1fd2195c1b100a21f6c1c987270656061a170d03d05c23eb2195c0c307261b5c1e18284863b21ec1d483ab065a21f2142c605228a0a341448f6484cf146c192805107560ea41d6839310e220c445d8889114a0b14a5f872723e906f643485230fd501462cb832504ce0d3c35c83c700a20c74a36807190a6146c42740518ad6158435c85fd005606c400781b50d4e1a842e7831f06560a3c39b8285107a21045418051037a01c239bc6b9150e1cdc706428581d60a12195c85910720cac42d459784ce0d3c0da81af0b2e2d8c1e34597a8da099c18e86b90703214c0cf895a863b06c40d7831d1c1236dc10a8dd8863b06c40d7873d0b2e3712133c1b3036a099c1c1836500061784aac4267863a1ffc1338875070214a43f5471f836206bc38f4267863a099c3ff48ff8bd217ac47f47ff836600540da811106c9099e1e2831d0ffe03ac13347318bd222fa133c1af04ce3c847938267835e099c1329042863b0c741be95070e6227aa18ec3c7036606d41e2831d06c91ffe00187ff22d929a606b82a4924340ac10d905a8fff0df43ff87318672066c3988333111d1ffe53489eb07020df42b58561078a51b419285cf0bfa24844058a990ffd24862948920953303c423c9110924314744904a8182163f241718fa294db146c4054a69836206bc11f89eb90a60e044adc5290fcd23ce2fc838d2a5523be1d6838322d91dd63ba88ac91a306c400a801b036a052c98e814e9137224445691411135231e0d881b52581225623893ca8e6306c400a801b036a0ea439881b1036a33f2449c6ed1c751f562e786b28eeb181c44d4325834206943ea81a50eea0c9419b87f18a52236a192c3250eeb1dd427d84ff0ac2003c1f047d591261fc23bac1a10eea003c00d811f0faa225429181a5066e234244ac8950ee91f5637987d4912b0694449c3370ff11f5632f84a70faa55a2431c47d0a95209e16091409033223c36c83830f251dd60d087f10eea148c44f4775801e006ca04811f0ee91f56379856b0ac21b1c9d784810bfd1f2e32f92e48eeb1bcca43865f09f61adc25387752ad11f0629894928db3006c17980150db205240cd8793865a0cc444846d98036003c179811f063a06c40d981b50f261f041b28393065a0cc444883ab075a0ebc43d881d115a04bc8fa8f8f0e5a0c0c3f08f9105121b623e0cd61060235623d4c51d11491e4e19682f30fe20cc40868891113e532c192c52911510c760d8800f002a006c0b6816b05e6047c18e81490f261ea440e87f1025e361c6ab830302c205940868da9198a365c44f832501e21a9427e8d8f1b26366c20388948f53006c00a816d063a05240d881af0f520b846c183011b611ea66af83011aad1e4e00d801502da0c740a4800f02d60bcc08f8355035e1fd4447810b1ab6355c19b82e302be22c46bc8d6d0d520f1a18ec35502da06c400a801b036a0c72179c00f003606d40d782f505e6199c090477391de23cc0f188c68e6f17a44544733a55e1daa18ec31d0e63533c18f456d91520cdc46d435d868e0c721adc3b1049e0aac0b5838b06ca0b4416985e3014e02e400e42e988da119a0e7c1ef239503de0b78171003a1ccca0b409f87560df41e3824f013e073c1ad816b06be0bcc17b81c301ee1a9c95b8af7034a02dc07080ef054a01943a0954715a211b456d41cf8ada02dc1ae83ab049e1cc48a181cf0ada38dc01b87050e6e18141748dbd03361dcc2398477181e29148878c848ee7093c1ae856d07560df48b68e37013e03ac07080ef27860a9403287418e823ae40b08f928e83055c0ad8eaa8e6315b41d5824f06fa359404f827505f2161c070870f8556211415242e987560df41e386f50ada0eac1ae91611b7a0df48b68e37049e0f1c39891430e1e) (q (ReplayFast.packedGroup 6 0x205c1cc81b105760f043b591550dce0a1483d884122760c2c69190d30d0a21321c0c1b3035e0dac1b688390f261f9a15dc2bf01bd0a161da828480e30aec0d0807085770e0442182bb034d22260d981af25f60142322c645238d0eb6239860b018a0eb2142d04f0d0e43cc142487f86aa1424371477381021dca39ec3b90e7921f624384ef09a921ee29594528cab195443cd18d25c921d63c6953a90e3073473c4869848e00c4120485f862a0c3c1b2485d835e007412a92372696081a3f8c0690fe1216e34082d3064121662c1945490af0e3c367483187be0f84410c4490932145240ec27104da0c42399c00d0012053a386c03126ad17961cc87332ab5119e0b793c306bd0d6e1d89417049e0a940fd85e5103220c41af836506fe0d6c4078739103a0ec4a0b824f054a462c386880f0e72119c1d89417049e0a940fd881906b6462c3868739104120c61d89417049e0a940fd85e510324f0c0b7836506fe0d6c8c5870d101e1ce440e8467103a208629483371281207655d8529128520661d886bd0d76462c35f824f054a204e8b992248bcb0ec41a482d105a64f0c2f2480f8762093c15281fb0d720e3440793c302de51a2407c38d0d720ec4127835f239e1792386c3850e191b8629886850dce0ee4370480b82523b323fcc0b31a7d11be251846f2a8e2b341c791ed08de1464aa38acd0ff229cc0598d3f066e2a6a3fcc5e108de14642519547159a0e3c1cc82bf1596278c36c8ad488df128c28b851d073211bc4a4838f017e29dc40586cb2ab61dac8a587f915ad202e1cc851708de14744a484a3071e02fc53b880f1af64e7c40585e10d8a556c15f876b22aa47d43ce8aab15be413c57289e315ad203e235847f158214ec378955a901711bc28b851d129202d456b84a3017e29dc15f847303d61ffe8478f228ff3128c28b94450dce2b9205fc0bf1a2a17e48b3939f04f511be1df846e8feb0ed494d426b856609aa2b8c0070ae11d6615a87588ee30ad43b8428b800e0a2a3f8c007267909fe277827e889f0ea48e5436186a60d82217c00726b10d3e376842e837f113c0df407f8b0a01fa1a0c34f1e550b7e2f88d3683c30dc416f41ab83560782161c34105850b6e15a82da8fd70ec468847a9871653523bac3b126f509ae1cb826a8ee30de4729459ba0be4cea2c0c57f0b010d861b08df488df128c91e838f0cbe459c237876b066e3e54535811d1af511be91e84a30cbe459c1c786d90eea29fc7ca87710eca0f2c56e8ac908de166a3bac39922aa061c06181850252452c91e84a3071e47b405d88830ce61dd427983cb09ae114422b956d01e51dd61cc9155030a452c9e3813115b11d56298845387060ebc229473785a6191a229c6eb08a63b8a36cc6e70135165e7cf8d6a8adb0ebc37782ac8947146c28b8ae32a6214744a780b5033e34fc55d8467866e2a8a1d6c39708ce1d543c3833f1a5d0a160d894e084271ba410941a9871a17e49b740df8eea15ac2b381b1036606d40d780df03520dfca9582770bc2000c1d68137099a18541d483c3094603841428f8d050e425a251c37f036606bc43e87930db10eb60d981b50d760ebc1b2413786fe04da0d4c775036606bc1d6952b22860e341c58597035254aa1d6c0df0eea06cc0d783ad09460d1c13b80eb05720b04a83883a8947178400181b3036a128c266c6b92969128e0d781b30f2604dc1c2833703c50eb63ba83ad0946236c29480b30ff1128e0d981af11e6232c3c985270ff10eb63ba81b3035e09dc0d4c38d0716236c29487f881bf037c3ba81b1036606bc0d4837f037b1ea43df41a9835e06cc3c981bd0ff21fc439b81a681bf1dd40d781b30f26037c19d87ea81bf06bc0d98793037a0efc0d88015003606d4a36950700f600ac25183ad0e7249dc4639255071a15b406f81a90296121c13d84cd0a262c6a3f5c337094620f23edc3b906c91ea607082768f270e2c88a4775803220e4028833b10b904de2b58561036606bc13b81372a551dce014948524091cf629686e28e6f14dc192473182da1ae4477471f8c123b32324d39b27c9078e0f188908b2f0cdc0f1c2bb0f52078a2b6c1e30a3a0aec39b81e2892f12042a542f38dda0ab215dc32505e60e1415d833b0032214a15dc52903c7203c24b832503c60aec251c38505e5125e536880e83c706c40da833105e61fd41a3831f19a619cc0f1881285771fac15d80190fcd0e4e353946c86cf504c9e293e4865714ac277854a85c30a4c146906e837b06c40d983b714d10066a838051036206cc00c81bd01ca0a9415483b9293d0066a3685cf05c21ab435386a12a0e06c400a801b01e200641b3814906560674859839308e611e4471439380a20cc446b4367a8da0b8435085cf0d4e541c07880e50ad6159c0d881b3036a06bc39c831f2a660ed4192861506ce0e4c475847311c50e4e23c847112150d9e0d781eb215e42c417187748657005400d81af0292216c45a819d117611e42758496803301440d8800f002a06d40d7801906460c141d6951905ea1fd41c48529117d0b86a3685cf2a0e01440d881b3035e0394170832b037a0a9439c953307590caea3695070b9e0b8407280f100a215ac2b081b1001e006c0da81af065617f4a0286cb1e3a0d1c1b383ad023e0c7c343868d019a3ebc44d432ba8da541c2e782e100a2) (ReplayFast.packedGroup 6 0x212409688c311ae0db429488db0de615ec46888c691b7247427288f091af2024272880091a3139448f88cb91822422463c8e511ea4cc443048c391c2139447d48c188e220aa45dc84908d61204481882b11ed22de32f850c90f721ec47348b180561452444c6f30af520ae1e4888884272124109882a915f0fe41fd855b00120f7a454d2d10c9d16d62da926a90df21dc404481b90de21dc40d488591821f9243dc5231001212643d84fb0a3e21ec26e884910ee13dc488487b888a21240d0821290ef212c8f2954090cb118c8cf91f490ab0cc43fb4849833a212225bc3c908da12dc9cb4849909206843f248498a5206744614659818a22e2109c8551092149c4088877042620521a6c337115d084e10986e9025a1962109c355069a084a424c8551202200c1b683990a4623e442483c10ed645548a58399030a04a4454954123ea14ac943887b0d2a22da424c2b9110a0b0415f884910ca0e34458890329520cc445b48b18772084a096c8bb025a067445888c3918620d2462c8110a46245a461c537066e207a460c523105d22fe16590ca91770694096889b833a2092096c12d09fe226c2418c2891730f248d08186916b1bcc2a5489b9136068440a852312320f2c2938902913704b4379889a8fd31fb43f787e929521fda44dc483113622d447b81a1100a148c1e58904916b13fc2a5852b074e068445a852310121e7426f88b8916b13fc0d2854b0a56226c1d388b50e5a1f8445d9445119922ee27f83a71136152c29588b50e5a1f841e581a5288a234a45ac8a90f3a0f2c48848a98f3a23ea44dc12d113606940d08f1d0a4e1fec3f9c3370fe521361e4884c91371bcc0964889896e511243bc3c9100a21362368785a78e12de303878483671c24231412d890606cc09684ff096e21342a5852d0a4a0f2c481484d8a9614b42908918896f21dc25b8131036614a442644b78da206cca14872d0a521f8444494290e521c1c43b81b30a4a226c45a84b703460f2c45448b5879623ea25bc3c90cea12da454c8cd066e22a444c489b83661484294889a90ef04b427f852b0a951bde3978184836704b427f81b3123a14ac37b41b38366249c296812d09fe1bde241854a836704c445d8ecc825b06041e488b10dda249c45a891d02621bdc46e9541066e4874766872922aa22ac46086090e0e1dac165888d096e212c7ca83b10ce6137c43b91cb0642245c0f18e6300ca491c8d8812d036522d645886ed124e22d439687e127ca22ee303890e916b14ac45886ed124e13fca1491f5025223043469287122e148c45a48b98e521c1c42548b583422042458c529034214942908878915b14a40d087fa9153221c1e588b6914b22bc44388c4913f181c402489b8342201a43dc90311f621ec3c54891a85206141cc88de911f14a440a4889902a4f1c402487990060f2c40348558a52149440148538a5a1bb42a5484f8f1e1cbc87c484d83422022425c3c9026212ca423c37d24550c2e2da8092804b0c2c012484382f2531c092484183624dc241ecafb12410876782821d212520ee1d881ef054e0d6493345978cbe215c1e58596907317b400d47ff9e5e1ffa365c211044641ba334c211246916062e481c32286160432182530cae006a32ccc2910721964974800b0cd21b2c1c68e93232d19a629686bb280e474232cc52d0d7646043638347232e19a432c91d123aa16bc2ed95169073205ca4583da902f1144a81480f9dca087483d47eb84aa02323f3c1651d4d1eb601d945a8eeb035c15447558dda479a398c0c322a62afa0f2c7ad0f650136143804d03c907067e581c08e1b08dc38646558aea193a007c00f0ca91b3600788788cd7003c4074467801e119a229c00f08a5198e007875487e3003c1f8445f801e117a109c00f0425127e007849e8adf003c93740ad801e02b2058c00f016115ae007923a8acf003c79c4561801e523a2aac00f0cd50f0e00795268727003c7134367801e4de20bac00f02e90c9600787748577003c69d4267801e198a0f1c00f1ea506d600785548367003c3f541b1801e34320d7c00f282904de007918c824f003c9e140df801e40a2028c00f2509007e00786cc803b003c093401b801e15ba00cc00f003900562b881d6801f037c00c81b1036a003c18f801f00a21bd409b400f836200540d790ad00321a9c1a39533064a078c00f83b3076a069c0d981af0f260c940d88015215a0064353820d0ad6159c2b0800f0036174437c88570bfe35ec1e5812483c70f0c00c40df836200540d790ad0d42006600a81b1035e006410b8223206101c610b82231d81007e00a833b066622c200cc267002b1cc41b380df00e200642b081b1001e06cc00a801b036a06bc00f81a70576459413b811f068e0e340f18241047e173c07287e707261a8437c831f0aa60f84972814e8fcf06bca6c8fb085770aec038401f80e206c40d7801f11111cc60388019036606bc3c943818a5610021b3c32500e206cc00c9165057706c40d7801e81bf01c400c825d01bd0a163428d42832f0e948ae407180e2065c429819512b5065e0cb884300e206cc35c8337107a0e2469583311081065e038873110a614a40cb87e680e301c4142884300a223cc0d288470a32213a142c2bb102e0a1442a8381073206c41e0876b22aa452c1b3883b229a212a142c0710702)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b4229880d023a084a0d7c533035e064a08ec12d08a6203408e87e4896f04b4229880d071e532c36c88d9124a0e6c2cb88fd096e24322cbc12d08a620342cb811d1006229a229c453069a139c27588010a3221e2229c6ab08a60d340cf86d709ce204236bc4e711a51aae229834d0d56139c48c46ab869a146c22986d70d551cf639e86e7018e0ab42ea83b91a311cf637393d28daf0e3c26e86e7280a080c41f81750b8e1a0c35a46ab89ce245a229c51b069a114c355892709c6247436b9307100d1aae1c786d909d623d41e585191205114e28d834d08a6138c27586ab29962054983884b0e7a1fba355c38f23da197ca6588091f3e1aac40ac8d50e7a2422355d30707961aaa404cd3f0da21aac8b383cb10c2232444b8371118d1aae35588cf0fdf0cdc44e46ab909a1cf4466445388a6138c48e4453a60e22ac0cf833711b90d363f7851b0fde114c355834d123a0e3c28c88fb0a2e067c6bd891111aa047419b88a28f0711cc232d4f5278d0d36229819f069a1fbc23288dd0f06146448047838da2145c3c18916900f0cdc4554783879620b2232c34d0fde114c3c188071012145c23248118e7a2412232c4450e7a11e4232480990121e7c29d879522960cdca22889c901314ec28b87952296511448248078a32145c47c879f066e22623c1c34d0fde233c30384730f051fbe1a684530d5604b448d87ef100b04b440188a71be2198446c8331067622f442882cb219633b4419887324ce3e5444594810ed5200e0968337065a2364a6688bc8ff7229c19b82128fdf04b448d812d12461fbc453832d0672148445e8851122a121c279941b121a20cc8a6947711151fbe09693070fdd1e7e3cf94251f3e34fa3c2d44512191e0e3c187848fef0ed496d47f389b613c4890479f890e19b408e84f1094d19661dd8695208d119647b8905079623921a6c4530d5604b41a684650cb21b5c28d891b0ada236236bc91d0ada237232cc79f123a201c1cc890f025a248c239853b0cb21e5444691831b8e181436b479f825a146c48d879f0fdb149447e479f825a065441987f30f3e1fb41dc888a8fe704b409487c10fdf148448a47ed816a1aec0b5812d0bca21cc1c58d150f3e222c12783651c0e1f9619b88a68f3f04b415c864512191b5e1e4846288cb1aac229834d124e04b428d8924869b1b5c3738465069a247a3c7c6b9090e144c8f6434d8f1e2464983834c8f1f04b428b89248daf0e3c096809b0dae249428b89188daf0e3c04d812d0dae246c28b89108daf4f4c1c7809b1e3a1ae40b585310406353c2898d6b091e4722232c6f50dce237a229c12d101a114c36b87e50f1e119236bc453074e1b5a3c7c73d10091b5e36b84528f0b0f243c246d7825a20341e4889f0dae1f7c38488050f0b11cc231446583361fea229c6ab1012205429884650ff604b4406851b08a62042232c81508ca1f941cc812d101a0f244028473110a14ec45c87ef0f2a1e7c06183b923061c2c2318f950c0a462c3f64465900a1194096847310191196355880903361fec096880d0a7620143ca918308ca030c96f88548f071e0c29d446587921192397c0d3019e0062355c6ab02621cbc42486ab0e5e04cc3fb81290f0a201439e88151a3e1fca39ec47310551cbe0ca873d0d56067c0998131105e20944118337110e207a355c73d0f0a200c39786ab032a067c41246ab8f0a146c39e88030e5e1aac3c78865100d1e3e0ca882e8d571e141e484b30a36146439e878f0e161aac48c88f9122e0e6c19b88a10cc2459caad886a8d571e1428d873d10061cbc3558807832a20d2355c785079212cc28c873d10061e3c38584a9071e201c19b91ed10361aac2fc88989037065440d4807aab60cc41cd83371149200e39783c909661e3c3858807106e1fec28d881110ee20541cd85190cbe200c8b3955b0fd921de28d88110fca14642b088028e5f0f24259878f0e5e21dc28d887b100e1feca65881090f721ec0cf88d290f721ec0cf889090f7067c46e8865871e1b623c2c12d101a04b43c2812d10ee084a101c38f040635ac01e843907c6162442b484b832a209239ec73d025a212c28b880c9097145c0968785832a20ca39ec12d10ee145c4068213833e2362096c213034a226c39e8213034a23543c288df025a2324272884b0f1e1cbc8fa834f11651cf627b8213079206943c288df10f6067441288cf110a220443e8549209e1cf4459860510c922161d1865890fb0694109878511be30a445688dc90f70694109812d119211c44674785842604b40d288c9033a209446783c908e21e12437c43d003521263fd883783361f92416c8d1124d20a6295887c8fd30b2c9334213909206843f4819d105a084c42988291205084e2408212905b137427b84fb105a2212414c48103421fa40ce812d11ea20a427484e51232247c19586f3111e249a414c837102a148c43b8919123e0cac3798529124d1fa646186d11176068409688290fd221ec416852b09ee152c37988c1118a14a4402482d90ee2444291886e8fd320a446186d11176068409684fb105a14ac243832b0de629d43b58f9511a214a418683310a7a1fa2416c877025a232c4744829833a04b441488c11059230e0d0812d118614a440088c11009230e09686d1117613740d088c30a56152c37988d191e2230448748c38da2) (ReplayFast.packedGroup 6 0x11cc4d04927865a2eda492c183123f11cc23b8c3a8307060c45589250306247c28c8b890f3e0cdc5aa491f8792418a38bc51d0a3225ca0c1c1830792247c28d85190e2e53ec64b914d19051c5e493895b0a2e14644ae838f12da19fc38b83690bc247b45e8496da9ba555a4aed14d0a3214744db495b8a32147441789350cbe537442b49278a3229341a68c848307256c455895b124e14c428c86850a36322c24387c109e604a42688c8307ca03140c1495b92b61b9c15683470db22e224adc519124e249444d8941869a0cc46074927924a0f2428c94fb11360cc45114925923e14645b749238dce031a490c1c3239607dc119491f8792146461d8a31123b47cc062860b26c5246e4d585271889246628d8c8287930f2448bc1952a2124561988b64922714944e4490f8662266a1e4c195079122661cb89128793222c48785330a320f2428e89728793226428e895d136e0f244e048998a3a26e419b8899130922fe19888bf12d9244e1599340922351144bf490f832a243628c851d133d242e0868bba92132fec1968bb8920b146c64b4903a4ca199400d49018d5a090245dc3931ad500de0ed803b006e35aa278c4f1250d114e0a2869508a500b6018802f24da00b2407c80f045e22ea116c22d208523de01983e2846723dc30b40258b460092112c233044a419a47fc62d222123f62ea85a70c2923ee2c382fa91f33d347b582151eb923de1298e0a91eb0ea40d5417f89ae1344938848702fd02f612780bd049e45dc0f882bb23ae1fb2479c1651d5523c62bf945691df41cc945843a91db11040464879a58a21e2475c21f20dd23a62988f8a91cf056c80046978d2e0c8a472c251011921e643c861691c7016402e93848d231a4400d44d3a482134a470c27d117217ea46fc5ad0ba120f641e903720e2085485b48dda8be09f2460d525045e230246dc43b00665512115c1eb0456084484248d9a6ee134246bc24f06fe4e548bf47e7a88e059c3f348d58ab63d52469cedf02be3ad2468d245119e441c313910c919f188c3169108919b05bc8d448cba3c609ea464c1c31bde4592463d0452486135a462c63f1759230e7d581571fd9230610b8ed0917b3edc7788155200122ee10b8ed8917309f42c582769167475c2fb48ad83f6051c98048ab8a3614645c548a7a5161ab42d68e2b25f1229682286ad0d4216b48ca84d68b7700cc21d43f387e616ea451c2cb0d1a0ec49b882f7285e47ea450d27123f5227e24384d100ce4a1a44cc4f324ca121ca1288990bde0fcc071439587360e54516489d8bee354a44dc5310dce4c9a44cc38d0cbe1f2c8f691672269225e28d851d1351224628e8517134520fe279883f29a121ce34a8872911f12f413d488d9866148c4ce488b8dce38ea442c03325d122060b7934490fb12342fb47ed8fda02ac00c43018602420a43dc43b0b060f8a43cc25304f91f6e35d824f0fb521de13e827b007648da439c4d71a8644842a9486b8bb652c241bc147027e00622fbc5f70be2006a3f6c837003108763f6821c90c319848b348558b2a1162428c69b05ed2136003920a90970234a058441040505fe247817e9093171c2e5801a81b3036428a483f87aa080a41bd2372635191e24686468173005c247921e814f029c05c482d8a2e20b241ac3e509ad20ce6218521187920be28b8519148d20b628c8c8c905709dc13d857f22b520960e1916504f61b146f741258026002409248238b4e0aa240fc16b049e210c07e84cc9037098479648158bda06c2408c38d01350eb61d682a48dbf06d436f480d8a2e146464340b981720062404c2d100311a0e1c786e7280a52340ba865305761a0c36f467d8cfa0aea403c10326212016305925c9007147428c89ba8bdf17d42f7801a9003198468742e98c160ba23fdc3b127b11fce2db86988fdf157c91845518d62154435b47ed846a50320d5c6bd239d047608e81aa8e0304743804557823a155a3f2c10b021a2f8a3c2c47d09fe214a0f0c7d303c2483236bc33b066e2a7a355c51d13ad1a3e8b1953f089d1a2630580c523e6467c174467f87360ae489f8cf8875b04041d643c987360dac9ad82b3227d0eb6032814e869b0ae41d6412d896e006a08ec12d0a3a0472194c50f06450b4e169943484071a2433f801a825b04b4355812d04060d344914203825a0f2447e820311b20ca4492839b0d1e197c8b3955b10e51a3e3b5914b025a0ca449282030f0a23621e4c5270239080e096811d0406149c47e4203825a243419489250c0e080c347891507924e5c3ef870908c611c41e588ec840704b41948925074e080a194c12d06521aae48a868f8a4604722cbc43125890ca6096834d1246532c46c86d9071a21cc1a386e70cbe0d248ef9367114e521c2cb8833065222f434391d3121a1d644458deb0575165e096834d1246532c46c9367114e520c19488bc89bf0ed434786e4896f12346f344539a86121c29a85530fe6135214bc60b07460a5a1a6c5290239080e0cd8832823b04b4229811d122a080c2908922840704b4229811d122a20341a684dd071e080c27484df11da246c6bd84b71e3a05d434483f32556135a25bc12d08a620341a6811d122a137c48d86e7100a2492101c12d08a60474101880c84270e2c799411d88a604b425b89230fda04b4229880d023a35ec1c387fa823b)) (q (ReplayFast.packedGroup 6 0x3fda4c2c3b103de06c4a55493587f2108c482c5b125120aa247dc00901b922b6465835911f522ae0b5838b0fb520be37693fa8eab1a143aa480d85820f0232ec8350cb9198e416851926ce1c5a28cc80d0a32198ca7c8331159520b64068519105a06540cd882f115a2eda417c51d066e267a416c905101a1c5c28c882d071e067c36c88ad2a5120b64068115029a1c5c28c85390dce20bc48f81a72996048c7cb882d115524164829510923f04cc0988a22905f304c1968bd2901b20bc406871726be20bc40688871915245e33982c2905f145c28c8717101a245c417838f165e197c61e833717a1245e40689058a32067c28d94f9066e2f5a417c19f101b1c5ca889483101920b6085810d17a12036a888539101a069c38b86eb1f692036a8887170a3214744c28337133e200e1c186eb1e2d0cf63438d4319a616cc165816d076a1aec19e47178a321c5c4018c4515921c5c28c8803188a241419b851d17b227044b6882c9007146438b851d14191c5e57587170a320454401880d096a14740ca8996896b138c25a480d89c61464406851d0a2e552419b882f096a288c87c921d22aa30443b58d3f1f2a02cc58b482f942648745d4480395ae30fa38bc91715d61c5c40181950a32203448f896d105e04c4766833b0c1211bc3f48b88923f146419b8a1302623b343038bce901b28c4098891f1d99200e28c8aeb0e2e245c08a8c3f0a32045419b8bd312da203238bc80315d6245c35c85190e2e05b41d9893507120b2c6958af5137124d628c8ade8e2f2b7c28e8935133e04c4766833b0c1211bc3f4871695bf147456f899e900704544014af5a84a19b42ec82f50ae2457a575c19b122e146408a8aeb15ea1464271851715ee12d45114af7a43a532c6084af5a996145c6434aeba99a245a572c47319fd245e48b8519022a146ca7d8c9102623b343038c82896b335409984b495bf0cdc4c24ad78662304a56ac2550031077e30581de959b0cb45ff465d87062cbc8e9865d258e4fa24ddd1d319a626ec68f4ac386fe3c5a560c1330262287a554c33b14f925ce1dd83ad0aa525b61658e12924f1bbc718490d865a264a3f2c7e51316043c4e6484b870a4d9241ac37f1cad1f5605981c322ca49b4128839300e607d49e047cb8d720f2225ac67509691b368b1844f248e0194929938e8bff13f43ea436384fa09ec1ac8251038a0bae1b3832085a707ec039823e855f1ae41c2816d07660b2c6958e6904a21984731942f03620d9c9b841e39e7e0c8a0c1c07501e5046e0f18363079104564868183022a1b8464586851b8e14c424384f304ce129c268811b26c21aca08ac519121a20d40c182eb022a0abc28b896c855f4c1c456411583a2249c08a882d066e2c1c48c8bce822b0e3c35c83b102d6121c279865f0f9647b41698115086216242ff83610baa29d415781fb10be1b34056884a924f074449348ad866e25ca0e8c68d076205ac1c3849f0596499427088ad2572006c09f8325263e074400c82f504aa0bb2493c3370a362f5a175c183121a0bac3708dc70c1e17ea175c183049e243405988350cc6146417584cd124d29363038ecc85d7093c05985390df2249c12780b3071609f42fd85d50ac62a1c003816b07621a346de94a706ca293417586af0d6213e49814927866e0cec1988ba922ca2aa248fc607187520d648686630a322b040c185190cc6243441a8bf90a2e30f49838926906b1a3456186e1188a30ec48f93c70c0e1f7c76695290e1204a423184f310692b060ca8a30921b060c28c890d1582035c96f851d158d2b2e28d8c16921b198c4864ac986623062563c331132d2b0e28d8c429583198c8314abf8dea3c72331c19f0cc52ace8ee93c694ef0724124486b90d629dc2214aab8bae17fa553c07b01e52a7e198895695370ec491545fb871602cc8b585fb15330e2c12780b311712a1e127879294ff073ca194a7784ae0a9a53ac11b022a29b606880d50031207e0f7807b28f11336266838f0d720ec40b580b31b7a207c6b544cd876205ac127866b099a2784404c0d101aa2022526c38b049e02cc4f0879322d622e49c885fb0baa529a158c3b102d60e2c12780b31bba06ac45c870e83bf0e740ef82b0948f220400c406f80de3b0a522c077048522ae4c2832d132d198e5369510830714640c188ab148a22ac28c81830336146c52384730c16011c526866329f5291e6418663190922ae0c18a471712532c4554a478a32060c28b851b148e066c41794cb29f5291e0c0914d148e532c63f4a6da99626e208ec11d0529291e641914d149529162b68b8c941b067c4e049eb80ca0522452c77709a10b8645282e11ece0a247af49bb8b6638aa4a0c217210924962f385eb1401134e26984d0919f28243038a0c914f43fc854828d1ef922968579087050e3e022c5c8a7114900562c58014903b001c40e48738c5e233a426c14510e50bb6176884c908f0ea4423491986d64cc223bc6f308ed1fc618794d6872b0e641ca42d38d020b4a2e2c24f0e7115bea1387f0839f0ec40e7449f8762127a07bc35501ed11de27d85c487930e142b74183923211dc1e4892503062e1c52289411136321433f836b06d20cec59b8bcf10022b2a0c1c4730305246623b8919030525ce1988ba892db0cc4608491988e624624aec36d0cfd11de23b818292b7) (q (ReplayFast.packedGroup 6 0x4f54134809501221d9c67c863505920b1c3ef85770ea2174c08e43b3aaae17846308b77074a09341c4816d0d720b2c1d9866126161b1c3a3474ba6ce0b762ef819b01522ef416e86ea8a1b197c27984870a190b760548bbd0bbe0b7432e8c4106522cbc44542dd81522ef437580a90bbe520c6308b77292e1864a418c61032a2ef44d3810b056a0dc47d681230cbe433c16e87668e23177c0548c410cbb06544014641930a006a2efc6410bbe27fc0548b250da62d4456f8afc8bbf19742ef86d3875642522efc65d157e177a363d14b0e9a1d7448b86d28bbf19042ef8a651416182415a865d1432532c52b810f0c32067c0918fac8bbf177c55f865c8bbf19741c185df075652622efc7110cba1904363819f2996048c3a58619292e177c0858fad065a0ad45b446c78c821b1a388d4cd0cb91b1e5d18759194d197632080a91472318432e87110152190451c80a918c22bec05486c68e2302a43208c6114721c4432ecc010cba47d2388c0a90c82318451c88bb0e211b1e3638b76917702a45de8c610d1a22ec6254a7f8d1a284e0f794e701ca08fa45dc75916ee181c766812927f2222e19c8ab88e2328e462c90f90cbb1cb43f08ac88c8302a432e8e390c8202a43888b7711160ca4620488b81524d7c401c527134d1c460548a390d8f1d646254641815219045928b0f10060cb458e46418c8202a4363871106521d2a388ce390dd51b1e363880301cd1b1e40180a90d8e1904625875906522dda32ece391649190632087110cba149c1968c148e23149c5ea465d8152200c2938c408c8302a438886410cba067c375c32d1801197619689988c8302a432089a70dd61972320c0a90d821902388d4f117791b1e51c819f127119068c293cd23a518de5478c408c23172400d45eb8c1a452c3a6941f0eb902a63088b550c8217ac3088b3b01523d6431b8b4106522d448a08b2f159518de320861113fe18dc5a28b508c6f184431b46418c222bf415c80a91eb218dc5a89141168118de19b9367161d18460548f590c2218dc19888ba8c6f18dc30885eb06522ce231bc61101523d642f58641167235a415f8b8b2ab6555c3b5876f0bc21b1c3da8523170e2caca408ca70c1618dc23883cb18f51b1e4ee948112f519069b386408d3f11fc553464194fe284c29a816d057e02a435c86e711161584388904d291a048c2d781b5258a10f436386410d3e154c07287e694ff2dac308ca130bd602a453f8611076605b458b83890596555c95c8b638be6196a597c0d703de1ce4a73877515af095c8bd4611942602a456b83b302da0afc7ac86b9170e0e5caad876d0e92184458b852307120b2caab85e1165619b49854b2b99624cc464d4b1797162b5ea418a1294ff3d64a418b631929284e0548e4c8e971d2c50c44dfa612137a36fc45907ae10fc00c465b8cc20b2c0d88a7e8c23277433f897a896f196c25b45df92f61d644e3432987721b9ca46832902ea0d2430882bb0bbe006a308c6e70ca6477a194c5630c221b7a0b9c3b50dce1a1c597885b23a60ca48c040a9815206544ff817316a22dbc5098b1c82e702a49af8b16815305cc56b819516560654a79955b0ed645541b580a923ea22ee6169331183d02a60ca94f32ab61dac8aa80b5030e0614061812917122e1c05488ba97170cdc5c548bb866e2e2c165870311752e2e1b58bf326622f725c4c36b0eb219fc6534b8786d62e8c9988b9295af05cc2f58ad719292d8e9988c8082e705cc5b14b6b8bd62ce61988c1482e705cc0ca935f0d070cdc50c417382e61a0c9af83370e972d6c3ac8bdc82e705cc59c45558be6155236ac24d11321d2ca2145eb8bd61b54293896496ab0cc458e46d58bd61b545a88b6b163a2d545b7c12f26da3b325b5c5eb0daa2d445098b55832a27fa509ca1315fa2d1657d8b17866e2c3a57dc2cb0cc21fa4a194a1387360ae49f386090cfe1f7c766833f0ea204a4098829506862d2236ac38f0db2147c5a245eb8bd60afc5aa86d514262bec9f88527138d284e0ca8b550daa524415f85eb2ab61dac8aa8afb27e2284a57dc3311859284e59591f5183d1b5636a8b5514251b560ca86d516aa53cc1c782bf0bd6556c3b68749162e0b2c33081d105ea06dca21824d15f52c5e5aa8b2b16aa53ccaad876b22aa1b5434682bf0bd606140948b1727f22d9419c8bf327e22f725b2caef27e22b6a58bc337162d2bee5d193f117251b565aa94f3071e05ac15f85eb06d61ae4aad876b0eda45543a486d50596198498582f5076206dca21824d1746282c87c8b9c8dab2d54a79955b0ed6452c8aa836b16561e7457d8cb717d6504c06186d496ab2d545b18527066226625b1d35f251d2d56373844526ce474c9e68527166d2ce6373936723a64f3459bc3371319284e2938a129657294c48c8a649427284c4ee4afb95f62e7258bcb5b161e2fcc583c36b0cfd1b5665b86d528524f9433981290c0a0ce48b78ae6864f4bbc1934037871e4f5c01b4afb8cfe32da57bc35115eb0d64575c2cf0e1d2b7e8a68b4095af246464046c58d8a4bda565c2c1057e29ea564d3c718952a3e5bb86891895288e8a08a529427485c4b289c7057e4fc2506c60905724342382c38d049e45ac1dc86bb1c6e1c14308860f0aa927061da94ae85d3031417449b985820ae454741978c1a03140cb4997829a) (ReplayFast.packedGroup 6 0x21243594877a6ce1d5c2988685079621be24384f3113e13448d691cc90af215c434c51d1261215e983884b8a2e28d2392d1f308e61c923fbc51b12751e7e3cf87f70f2a158628b85610a751fde1d19155229647cc0c28cf9189e04a409787f717f520fe15c82b513e520b62398a32904b25f4a658976900b147428b8976900702dc07947dd8fba20943ee88052996200a402c7dd16a620b44028b5f104a1f745ab891915e6145c8b3865f16b120163ee851d12d62014412c51b16b920163ee838f0db2200e28b8b588fbb1f7455f819f0a3614744be47dd8282418c33188031b2a1f746ca88610a2e2dcc5cd8af912322e3a401c66326ce36543ee48018e4a47d23eec51b0a2e2e6205fc0b70bf23a2c05f433d857e254a0a0c141067a066c0ca87cb8a3a25ba3dbc2b510090cf60cd833d0282065428e89808b2f05840ad8f9683a742b40e990728b03090443494e4874b3afc0ab8eb0867b0e940a081950336165c2c0833d0a3a264c19989428b030cf43db85808c73170c31c475f88e6182c15a8f308b2f066c2cb8195112d1c4628d8c5a8de3072ca8945d39f52058476e4581838609042e98d270b0115862398c468a3331245728b22874b050428e819b0e2e14640ca89ab074a2184aab89590bc2268415a89e28a330654286c51b13510a163058c4e82830a140a0851d032a25aa0a0c285105a05042868195050a14742b085188a1b1474142850c82831c5c28e82850a1a06544c881411316261c388935a82830a140ca81410a33145c4c4450d832a146c4c741418a661ae40b691bf087a143441f40d381a60502142c195050a147437885190a3625f2378c1950de225e44ba89110e2347743af46f1832a22fa364cf9d022e040c2534285850a1c4228cc3890cc21b9c4258518850b0a1442582850b2f0e2433086e70a331b2482693490b2d0a16142851b067a065428e890e850b146428e8285072e0ae428d819529fe275c4e483c10de21d7a142c5350d7605b40ca8685050a54348df83cb09e6227c3bb92f28edf04ec7ce47118e221dbc43086628edf1f2c28e81952aae25a42f082b31132272c3b784730c1645c23e5c95d071219840ca86cf0bc21bae1cb82b90cfe278c37547118e2214740ca86fe8f67094498d478f913a006a3a5c6670916045ca8d84a68e231c444ae81950a36146405b8517067627444a7866711911a0e27584e70d0631f2388c1950a3a1c4458386fe8e23146c4b346ff8a36277a37ac51b0a3a263a375c36b12bd1b1e33392e48d070f2c659466b8a2e2f6a32ecdeb22f90dc61b8824d07464cbc3b8463783de0ec4343950129ce4fe49fb831f0576034406a81010b9a21a400c463584ba43349ee94ec83130e8c0c445ef86c20a9a2f5d2c50ab645f21bac3752975177e22c83d510dd054e006800902a5174e82686a11a85163e02f91c50009147e779950508163b9a266c03d07bd0ece2ed91d0855f002c47d41f980f201d400c4095a176446431890fe8123024404a81f90bf255620fcc09501222184048809522ce02dc2fc827b0b1e0abc0fc8195071a45ac90391ed0c32486409183b30062076403d888e87670ecc0b281671d5d0ece7e181611df90d0e07d922683f302441c68095016e17e48b5857b22ce0abcaab86ff03f204940918877017e005c06e869f281d07e60fc8090855f0244728809483f3084c0d340958686066c0fc8091012a0d0c157902686d302bc6a24343812a3c7437a8343204e07e604a80910cc233ec67688c9059a02cc05781210ed25094336882519da049c16780730bde07e49e04343812a02443e594cd0686069a14ac9b905290d0e04a809110020d0c51c833b13d90d0e04880950cc2215c2f09367100218dc4dc833b16ca2b4214acb77056e2ae204ac295012a024437a8e28852b02540cd8343299a0cb45b4829514510d76004811e86872f541a18b5a812b02541ae8bbd1882200c04884cd0dd50d7604a835d251e0244917866a86bb025404884cd251d025604a835d0dd62ef21aec095251d0d0e1ae8a18852b30543448c1e812b0a5404a8c410cba28e204ac295012a0d0c1d982b9066e26346378bdc8687065450c8a0b06d20ae451142958c6e02541d983a70c1219fc9f383371d9a0cfc3ef812902621d445f58343052905ce30c8a0c812b05cc04a8c61290628e204ac09529061a0a0b9c091071a05cc6308c410db2147c629417381220e342e986d902e62cdc291833717c905ce04880b302e635aa2e9cba3194e1a2464a4173871a1b64373889b264e049493e817287670cdc5ad435d8d122f7214ac2b905290b768f982b91c2d02a60548c60858f0344a08426986920d7208ec0b10dbd02a68a68c4a812b0cdc5f940918152177c048819b164902462ef819b05ba0e242ef816d01521d2c0ca89a701220254388811d0a661e3c2918c52823b318462586072aae17cc2f68c01076e035c0ca89a718b204cc33a93890fba1984390852318a6409c08e91750c263a34422870f0b4e0d6435982471a721374036933e823b3c746008c59026604746a587331b3e053c73c81171a71047681086a320220f2c2728c34812b177c04880a905ba06544d383890d7234ac12b852718822d8caab40918152177c16e874b032a269c1bb8c6116ee0ad412683a50c12555c2f08c4b076630042f587470f66)))) (q (q (ReplayFast.packedGroup 6 0x1c17a41178cc60b6405f87a7022d01ae03981f100d5045e33182d9017e053c09e80d70cce0edc29c83d70d06064c2a9888f1a960eb408b904d1bae0aec3788e4f274a470a08bc5350d76199c06b83d7027a05b421980190e96122c08b86c906964b741e58e4f106208dc0794433a74a367c37882bb0db646c21d6c2d9017e4dcc65d8dee83270edc33380d707ae1a0c36c813d03361be4219864d06b20b341d682a5032607c4282801901620232326c3b70cce035c1eb8683027a193408b83cb05f20bdc1a582a50556415c45d464d81ae1da49d2864c8ed30edc0b692b905ee0bd41768255003201cc3fb468381ae0b2c3b793b30c9b1a0c00c4433886647ac1ac834b0c9910ce21988ba8db30edc33380d707ae05b435c83890ed2509436c94df107e2bd447d836504aa00640398d9f0f3e467209ec3d7027922ee7ab86ae8c9b378c362864d1b7120fe166874a8fef367c3cf86128d3f199434f442181d6023211bc3b7054a1ce42a9823708420be234fc69f057641323e7c6ef0f8d1e7e0f985c9048d053e0a78662845b10248714225a5720c920a1c143044a33420a1d0c5045a3b9209ec0d7076e4b8c0a1813d035e1a0e05886828e6701dc53b414f832a053a2cbc2a9054a169c1b043a58b2e0e920a7c14f1e3a5432362d5231bc510ce96c8f5708661ac234fc6650cae1a6c3fb414f85b202fc29c81950336053c34f93672a191a7e16587a70df20e24aab8b2f0d89053e0a782d9017e035c34f855326ce1e9c0ca83b70f3e111c2fe938b0f9e22ec6f79372829f0b6405f869f1a66035c2a981950a7220fc48786a10d4e17242e6891700360b3c9328de70e66053c07f93a505ed243e06b8553117606d46a182bb0cae499416a86b3029e4e9448748bb9c9e344c01791fa907f0b6405f83b701ae1a7c2a99373069606543d3883f0aa60edc9328dc7028604f415d83d9117524f601993b68d3f0b6405f853903361be41db95570be6035c57a866107121e9c362942f0d3e4eda48bc6a10b920b5400d469f88ae1a7a488cc470c0e315a487c3b702da1aec44783650aa63954280951b053a1084a3c48fb83ae1b146f78aea917f42d49ed8f72806300c49d148bb95aa4daa44ed0010962435244cce2f29ed223e1ac82cb12e5221e8cc88870c46189c88b4887a23e18b488c41c9839250ac93648578a36253a41fc73328620eb61ac83ac8fef0aec6a147c786fa51223d3c0d7076e05b41278385240602dc6b285e28f3f111c9d54699849e0e14a38468384aa4c6a326c55f0ab61a622d0cf0f1d75061e2ec85fc817f061c05f87dd0b420e8c3ce872d0fc2147428d8abf1cee067c67c89de8b4302fc0a085a1157e193444388768c9b2afc42b45a1817e05040c38abf1cee146c51584b514cd0ef639289c8836f0e1c6bd40bf8fba05040db80bf077a168443b851d0a360d344e445a18ff2146c28b833b06622b8c3ea8c22877b225c3fc8756817f06dc0a08539034e02fc33141b7830e1f740a081b7077a418a28cc479186d0ef61de86631b2a0e8c3ce91550ed6145c28d875711322d1a1dec663046b365442b41b7828214e40d383bd1b1a1f740db83a30f3e061c0a085390e2e138c098879d0d06145c39483530f8e1c1c25983e51b1a041c09883a30f3a1ca4390816900da555c1c4866105963c74362896d02d61ae42548519046a0ae43884519a4a6217c02f9479048e140447e8f60877b1e7c0c384e30fba06dc1d1879d22aa1e5429d846b02621ca438384b307ca1c843e385170a72555c38b85ed028236541de84a9029a3c74330816b071208d46bd80b5020e16840b486ad00da08bc0798d4905da09242378ab4846b19cc36084a91fe6136432685010d5a48e42018fef1af61e9c2ba810720b208d40b441b78f3e1984aab85e10712061c3ee8141107e14643fb82cb05ea06dc42586d50a2e27ea3fbc1410fba223c19887f6911f287c25a8a3c8fef27c45838a2c8f3f050429c8e7e8d070e8c25481310f8e19cc9b8953f239516861d181310f3a3c547f6872922aa1f1c39087070f2a05a4259853b004208bc20485a108e6486a28ccd950cc5061e28c8187157e067c35541878a321e7c3ee856d0a36067c0c380c5157e1fda0c3c1150746061c39687e1111e2afc9f38682911f0e8c0c3872d0fc245543ca853b0a3a1d7c67c83cb08f226d2445c60b0c1229523cfc51902822afc42b930710ed0c1e82284d285330c1c14c475f8a3a145c4e9914d13851c46623914d18ad1bae28e8517126d146633186eb0fba05043af85190e221e7a355c51b0d551e7e1a6851b19411c4643093670e2214744ec8b0712c51c466ca851716862c1c65645198e220e24330886126ce1b3c62e85e10a311d7e3af851b14bd1d7e51b886126ce27f45838a608dd71f740a0879f022a1d7c1a685390dd6145c445851b19391fde28e89c88dd70d341c4866110c24d9c36785e10a2e1fdc28e8d950dd6272a3fbcc9f160e2cf23afc75f0a3a215c6ca87f690ef14743fb48578a36145c52c475f8712198443093670d9e178442b875f0a3a365449e485785720e5c33f89e306d627e23afca5514b6280c273875e8f3f04540a087dd10ae21dc3cf85390eae222e6ca81a68c931824324479f8f3e14744d0914d13551e7e1c486610d9e17cc93285ed04064c1c3cf84dd2942) (ReplayFast.packedGroup 6 0x1f7419b84328653011c194834d0fba0cdc331819f07962dc45b6847309d611921a6c7dd066e145c402819f16e50ca60238125065214744bf4329808e04943ee819f066e2dea023c51b0a3a0ca48a68047069a27248a680bf130e0cdca658704869b04943af4329808e04944ef83290cc652744b487591395011e1a68047229a02fc331864507960cdc5e18cf909d611e4a7a4645a29a067c33183cb0c121a0c61893e509d653d21a6c047229a0d3419b80bf0cd50d360cf81250a2e1c42023c19f017e04941a68125050a313c2398046869b0cdc1a68be0877b02fc0928a1d066e28f2194c1250a3a145c4e94125822e04920bac331160104960ba81250dea04940ba8329032a1b62194c175024a0ca41de851b02ea198c5f6800f0a2e2f9a1dec3bd08e61b821dec39923550ca60ba83bd024a191205ec3b90d7602f40bf4125824a0ca4331412582ea050405f81250db205d405f8141024a147449788650a73145c50b41258a7205d43ee80bf024a0d340ba86e18a362f7a092c5390cc61b9c28e80bf02ea1f741a6898706622eac44d81248a7305d43ee8141077a198c05f8a0f0a72191628d8bbe8a7339443fb41758a3a05d2286c3cb0d0505d619b866302ea0ef429c83290a1914e61de81750a72225a2bdc3cb133914e60ba83bd0da21b9c2bd443fa37e13cc21e8d1925e506d615c864482eb0cdc0ba40bd877202d41c5821313c22a1c127916b14ea4e4415280bd279105fe1c58213049e23343bf41758cc606d4007819502e9003e342853102d61aec24391bf09e6134421e843f113e003c09b85b12a1635ea0bac3bd0eae06d434285310cc60b641de86e7071e226c49186e10e7a05d48c08e510b66169c0bf41b5832a146c0da8865077a28ec62d84e3189a1c942398b790a761e548aa883f0c6e0ce455d41b5877a14e491187570cc60ef43738329036a20c451b483faa1228ea418cc490e4a2dd2411c21314ea0ac21dece39022e067c37a851b033e0ef428e8822877b38e428d83bd033e14742b689d6877b146c28e819f12fa066c27183bd1275209602c814a819b039406647db8c0a0b0a0bfc0b5006e05fc27c893d048a4acc54287db13c9208e40086370672215a400c32d13351fde3fb8bb88af702fc4b789ab1302198c2bd895913421d6449890f312191f3e1a4954c84373f547e9821b1fb9194e485810f8216043c4d141b590ca15ec95a80bf0952212c09287db0f9d049695a838f1af62194092925327a617b4a028587036a194c8e9884506451f6e48487db065a1fde3ac8b028fb71d6458a47cf8fba0cb45b045f9816e17e41c6916a8f670cdc4c947a98a6a2702142c60905091c164d0895b123917d635d83b90d3238dc3828a6d0bc217d457b800322c11b5615986d483a316140e8432589f20c920e9c20d03a51e9e1d893f48f3f157c4c24699815e1a623cdc7dd16b502fe16c80be815702ac3d9478f839e248205ec2a301791dfe42181228ed3083447740b982de02e20e0c57d03811d2e44588ce8e071c0c79282651b451c0e82e877f21711b6628d8a1a8d3f1a7c51d4345858a0d1469146c9855607f41b046ab8566191234fcc4d0eb22de2341c47908e630c232dc9590cb62602332c2bf058229aa1cac9d3072a2582330c919149d196eaa989428aa32c8455a835783720d5a25aca1513de246450e4267896a099c6a144b584ce1e6a24fcfeb215212b484c446fa012440c25690de886720944b7433d85720cf21d6c9e31891054e0a9954b231e030209ccc5b0272300a1cac91913850e262398c4e86970e541e04325a4ca1a146e380db057507fe32b869e83a308e42cb41938d760ee471b8385016e07fc1af87da822f064c08b86bb05b202fc1dc8e370cc6074445581ff870a093c05b80d10d3209f445c84330031045e29c82d9017e064c04f8663022e069c68e81930cc60b6405f8385049e02dc13e85f1117245940688539013e218437c81d11a2a1ea419283930aa2140406a926504061e3c35781ff1045074616c80bf032614e404f81d0864b03440db80b5072603540c14255867611ba11ac33b129d074608b81a68327198c28d81d106960e240db81131b2a08d4717838702d6064c1d6811705b202fc29c83b105964ae4192813d05ea095400c81fb0e06334c8e581291e7e1be433981b10b06087493481cb15e1074616c80bf03260d2c1c48d9503a2146c1d6c5170eae0cc46114235822e0d2c0c982348713067c1a5c1170a72069c16c80bf0f9e064c1c4834b0cb6064c08b82d9017e127ca3b83ad0ce6146c28e92690262275a24fc51b0a3a1aac25a899a86970d2c32d43898a3a1bfa1a5d26505b202fc330849f0d1a0e2400d86bf069519860c9950d0796146c28e952f133613ac23c88008cb7064c08b887687131a34165837d0cca548c45184f32399064e331819305b202fc1c486610d9e17b432d8abf26ce1a0c6ca86c90db20cc428b8c251632246460d46d98db21bc628b8bfc8db304bc28b8c570d9b244476646c9822e365442583310a2e289a341cabf022e418a326d1571f2915560a68f9c80d70354035418388fe060a068c25501a210fc052808c8867035457a406b926a01aa1d6c2cb06fa1b321a5c2cb07560df4227916303fa07ec09f8d8b046f02c402241938ab615742aa414f82c23ea209ec2cb1536)) (q (ReplayFast.packedGroup 6 0xdc62f8c5b05ba30dc1f384710a8a151c87043f7806e317c0d089a9021a13bc1fb410d806e317c0d089a9021a117e2408527188510ce956827a821b00dc62f819d021a31542438a3b0a56214c6318c4d08be181c40584d4821b00dc16e8c3718be14ac0d0849509d226a40868465005611cc2198c4c88e703ac9c68039089a0f844408583244e3f047db84151d5910ce16e8c37005612f421985e12a06112c001885508e23eda232c2dd092a12f461b84e901de205c219c70304f62c9a1d6c6931d110b7601b8c5f0342313401b83ad0252317c0ce8a3b05ba293463143ad806e317c1d684f5090610cc0ce8a3b0a5613c4626885308bf318c303868d1d9a04bc60142dd806e317c1d684f505b910ce4d483f78a4631521dec08d03f10eb601b8c5f18b60ca46268c63071e28ec0988a4c871f00dc0ce8c5e871315fc38d4357833a28ea1a6c6bd0d7e006a194c4ff05bb120c42942558dda0954169c3b923a9095633e93ee82ff0d1c98a4175806e2c7433a8b4882d30e641b682dc828300dca628ca4826f00dc59294db177904961c59237014e09da08bc037293502a601b8b77015228e208ac525106502fe379845e817700dc65340478c1210ca01bc1170a3a00dc05d86f5017600dc0238981033600dc05d80471302045405f892e822b139ca658988817f00dc09280bb13221e0c4c34047817600dc02386630bf2255409289911232261a05dc51d017e02ec28d8663006e139c27589d1079626ca05fc0470da6147405d8037022a0cdc05f89a4822b138c05d40bf822a139c275857b134502ee28e80bf017600dc0a08137033621da09bc0bb026d050601b81370336532c3754137865a00dc3d940bf817600dc28e80bf0a36200205fc0470da6050205dc51d017e04dc05d819b02d102ee05f80bb008e51dc19c84a2826f02fc01b813682d300dc43b4137866e225a05fc0bf2996198c02385f90176049409b8b2f066e198c01b895912b626844a1853b0cb6181c15e879908fe1ed431c899c828300dc91e4137806e418a05fd4cd006e0ef205dc51d006e049437f8125006e0cdca6689aa80df24645e1403782d202fc01b806f022e02ec48c86e0817702ec01b806f022e146c58840bb817e00dc0a081250e2e02d402380d100de045c0ca8213150e208c4f080bb14ea04dc9c881f10552146c3028a1b221e2ec205fc03700de045c092851b17e900de0b481250e2e011c03781170bf2065425a81250e2e02fc0a08047022e01bc0b481750bf200dc198817f12322eaa0bfc1250e2e034405a8d6b026e0b4c12a4175824a1c5c2fc81750bf20e6c06880b51ad604dc1c7803723da0b4c2f0866513c62c2205fc141008e049438b80b51ad629d40ca85f902d201bc08b8b13143a3e54198876b1766455489d9541025202fc5f74141822e01bc0a085170a362f9a0a0c16900de045c0bf83290a2e0502194c1250e2e011c2fc806f022e145c585417f824a145c5f44169833e01bc08b81250e2e145c5dd816909d60f2c5da4169822e067c03781250e2e145c5dd8195141e2f041e58bb508f211945dc414192322f6a037c33700dd02fe27983cb07621a3497c9289064d01be0cf851b00dd02ee1c5916a80df065405f80bb028201bc0b48c03147604bc7668607189905a60928717016a01bc08b8047071e17e401b8acd07961a0c27991ed0bc211440f58169143e28cc4f98a2f0742278c275881a82d31a0c0b484eb065a2fda0b4c06f0a760cb43ca940317f502fe05d832d0de102ee0ca814100de049438b8117008e02fc05d8a3b079630dc28c84eb0a762acc62640bb904602d4068838f006e02eca6f8d6b0cbe47b409b85e10bda0b4c0d89189003605fc51b83a702d105fe279883707ee4be20b4cb23156e0af41d640bf808e0ec40a08117017e05a451d8a37006e29fc0bf4169808e045c0928717076202fc0b484e7294211fc40f8c4708e615420b4c12500de145c488954f0ac10506037832d0282065450f851702d22ff20a0c195028201bc0928717022e011c06880b5104605a451d80371ad604dc169817f867227920b4c1250e2e14348dc4141832a01bc0928517146a04c4366406f8a3601bc092819f071101be092806f033e0cb4602406f8282045c0928717008e067c6318c5d0bf200dc346806f14262af2037cb2903720af41ab847f01e201bc61c4141824a05040cf819514790506271853b0f2e1c843ca9155022e049438b804702625084061819f016a0ac46318d6b006e041c0b4833900da4ffc55e40bf950e001c0bf4047869a011c0a08337017e0ca43e544338c0e2dc21dec33711210ca6023819b024a1c5c1948047028202fc28e8cf9077a1f843b2833712b614ec275857a877b145c19b89a2869b066c0234329808e066c0238141017e0cdc092851d135502fe0ca8047808e02fc194851d12590ca602380bf0fba067c19b8a04817f146c1de834d0652011c05f8433125e286ca65895d141d10ce1de804708660cdc4344433877a0d3402394cb10ed0ef628d819f017e011c1de8a0f069a0ca43318a1b0cfe0daca4e89ee877b0d341948047066e067c3318a3326b620b43f087650a7613ac1e58a2e869b011c3758047017e14e40cf833710950ca602381250652146c5334329808e049428b8a5b29960ef2023c51b0a3a0ca4023834d092a) (q (ReplayFast.packedGroup 6 0x114489940438122010c30288ef2406066c0ca889b92a614a444ac7290a721bac48c84728743146419d85168087066c02183a08e2b147444a86648b2f4344132859689d7186404886f90a3202ec50684ea8c67121423a91128b2f21dc22f8a0d0db10e8604881950df2186486883a105722194294850c84cb0ad415f84e68087024437c8043240643440ca8265057e0e8639482798a5219aa0c7d44f1059010e048819512561be41db80d722e645d413c826522fa010c14e83610b2e24142d783a101e208740eb818f09320afc0e78142874306bc15f87290a3217a42389110835f4334a7190c4808706541db80d722e645d413c8265035e010a132c6750a521e2a0d7d17322ea035c1db82a5244a176c075808d0e1a02448be81950df224ac0d792d9031e170c9f141af81e203ac06b83b700ee1ce40d780cd0ffe11c40f2c5190662146a021c0d7076e0a949449173012224ac37c917504f245f40ca80430b7a4b6439c891102860afca7f889b1dca429c1e084091b7d050e39484a30a3220b42f48471074207943194043a512035c141892b0302050c0798485088a075c24c8f05225a3cdc7c4804304ca0086010945d010240fc38a44998c5a43d4316840f1e11075e77290a7081e43120c7c6830a2e17b448b94ff2281050e015816d01de00e4ac183e107be126425092dd031e3e7405881f103ae050c48b927e84f3093c1c2870f0bc63a4413c49558476165a4a9c51d0c0e19924a6c51d07ce1e5a49fc6f9127d250e4518601090a11d4888493f852a434223ac47108ea215249ed4c3127a426c20b909c927b103420790b69257067404884b3032a14a433148b7866e1c82406c1a112e10c3635e8a7d0a6e29aa0bac1750f1614dc5a5830d29fe20340ce8a00901b1e2c29b867f15fe0e6c90e8b1f05960ec43f48e7d14fa1dac406430d8f1614dc5a5830d0332280490e8b1f0fd22aa2186c30d0f170244375430d8a6e2d2c57f8cf903321f84500872d29dd05d62948675032a14a433a817503421b9a0bac5290cea0dbc33f8175061a1e2c0d088770fd21af23c5c1a10f664874378417586de19fc1cd876b22aa452c0c2878b025219cc45b84e1034205d245bc1a110ed11de45b84768ceb24f4495819d0ce924f633a893d034a256249ec93d12d2250c33a853729fe19fc198895312ae1fa419d893e92870cdc4aa493d8cea14b43769327153d24e629485210c7124be1d5837d0596089417a45878b0e0bd2367c6bd0bd21b3c33e43098ab60c222d0c5a102ce05947514043808601247bd4925924a27dc2f48a4a89d320c427487f6921702440cf890a925b13743ab80c50f35248e3ac80c51095248628d832d09b924762948560922f1a0c15f86bc825b072c09649118db2243e19886f0921b0e141b28dc310e202bc3e4487390e6234431486312251242e25a89098a521d7a47dd02d04323b220ecc1d923b51f261a492288cf717a436c46698cca453428e40bd832602f2261c437241d0006181863d098619ec00087c90e8a19a201bc0371c1d23be01b9218852b00dc14a4091806e0242467c037242922ee01b8a5c915700dca6048a3806e376a44dc0372921225e01b9026912300dc6bb488f806e4612445c037184d21de01b8afc90d300dc5054865806e2e8223dc03708f5218601b8c9290af00dc4ed4855806e3202276c03709d9213e01b8ca8909700dc5b44843806e266241fc037175d20ce01b8c14906300dc604482d806e300240dc0371855202e01b8c2c900b00dc6384803806e3222400c03714ad1fde01b8c208fbb00dc62947cb806e2e5a3dac037195d1ece01b8b488f3300dc63a4797806e27523cac037191d1e0e01b8c588eff00dc65a4765806e29023afc03712711d6601b8a288eaf00dc50c473d806e28e2394c03718bd1c9601b8c408e4300dc61a4717806e2c3a388c03717a91c1e01b8be48e0b00dc5f54703806e2ef237fc03717e11bd601b8bf28de300dc58e46eb806e2d3a373c03713fd1b8601b8b408db300dc59246d3806e2b9a366c03715411af601b8a7a8d3f00dc4f64693806e2aba341c037157119f601b8aec8ceb00dc4b2466b806e269a332c03713b9198e01b89b08cb700dc4de4645806e263231cc037139d17b601b8aee8af700dc5704561806e25322a8c03715a114ee01b8ac48a7300dc652451d806e271a28dc037183d146601b8c4a8a2f00dc56d450d806e25ea278c037173913ae01b8b9289cf00dc5bb44e3806e294a26ec03717b912d601b8a62896700dc63c44a3806e318223cc03714c911ce01b8cb888cb00dc5d1445f806e2d421fbc03718f50e3e01b8c6a86af00dc5e442dd806e2e0a0e2c81f05ba07141ab88f107bd0d5e1ab81ef048d0716a5382dd038a09ec0f7871b0afe29121abc0e50b890b7607085c48273093ca59916a821b00dc62f810d027213dc62d4139806e317c1ab83f718060e7c2548139021a0b7461b879d0e521c1c89e838e87ef0b7461b913d006e317c086834f18c604c4427838f89ba12ca086c2dd186e043462d8c4d07ce0e3c51d847108be04c423280e901e20fda232d0d520c2400222fc2dd186e1374272810d18b50fde01b8c5f033a28ec62683f716f21a7c3448b271886120440143f7806e313462f81a113520b7461b847107ee316c49a83e709ca119422f90d488cb) (ReplayFast.packedGroup 6 0x199213cd163034a02440cd84b504f21bbc23942798ce60e9c44187e10d1a1cb43ce877e83cf0ec419341df918605940af8f90821f194c087898083830f6ca8181e68003168c0004195832a057c0b38eb2832b3f6c0ad8ec682e705cc7fd815b1dd105ce0af81671d6d050e381832d1059035e45b835681a7148c04cc32d1085010e2f98838804305cc021852902860e5c021836f04f20b640cd80d70132075c01083670bd209340ca91c70daa09ac421876b0eda1484014874d0fa61d7490682c90382077c28e402186d202440cd87a901a609e40ca80d70132010c2908dcf0c721dbc05885eb0dbe11fc01043698286010c1b781950cfe19920a1c0d7028606542864367832a19d213cc0430336065413c85290bfd0d0637c88ef0c32165a0e6c38506d2073445682768133065404c8dcf008507262c4871a8133010c0cd819504f2050c0ca83370c8a0e1402180d70a1a0ae405b836f0336024428e91410cca072443c85630b66169c04c847710860cbc725856083931ea41b3416d866e0cc441f40d782e619540cd81c901ae244422f904b02ea255a06bc1c902e60edc06b804302da480c0ca824f22e645d45348845068219642e28dbd0cb619e619b86f48cb70dbc19b84dd104e1b3232cc52906cd1956021852902e606540e486651232147230bc337107d0726021852902e607240ca83678662210a0e4c04302e6065406b85530286149432d80d106ce17fc0e4833b0ac117fe19b86448ba70cec35e41c983de072439c44fd86721c0a0b9c19b032a19ac0a1c5290085045e19b86fe8087045c0cd80910e52010c0a1881f0c2d050e04885d28087066c048872910ca010c37c817308e5010e04881170336050c021865500f60244343819510ae148c3da84fd079617fc21c87e68cab02440cd86338e52185e19d867c8ba70cc440d45c18a5613dc45a45bf8e9616fc545860915b916fe0628607152514d61c282cf0cae0bd228fc1651d8d14062ed845889d712642038ef889bf07aca9c94d31da11266229822d08221014775422d882a104c116447799a61be223ac4e70662212a229c51f2a0a105c20690d688a306dc0d342658122099425a4441850a1ca2210c4a106850eee25584ad202d0ece9239278874304c44d24363923e04bc524416982d212d2175c89109ce0e8c39e42858a4a1c92023c047050a2dea0b4c85710ca05a429c42e590be4f7a132c53910c21a24432423384a2028c046844111c107fe29b84f7090e11da0e3c52d0eaa1a14429889f0dba09fa04dc6f301350516333955c82770ae4067c3370f35008608b8021032a14a428e40218042033c0a2884d1256034c3d48777022e04ec23881ff032a071a0ffd099213603c40b38eda827700841dd8535245a1a1c3d480d303fe415c11980d70c6e154c2e8813b04ca099e48b82c1057a1b62132c12711e108ce69381d7046609ec1a480a3015e0baa0ffc31f05020d241688a6903ae049c43c41d784ca1b6415c8876819f00840a2892b08e2034c3d48777019e24f407890992152102c85540cf80421a1c35990f301221ea408b83bb0d7605b406780d7032a1fd413381ff0aa60a9442f839106b60b040c8c5210fb9033e34386b301a602443d483bb0a6a1aec0b684df052a064403b82e506c6033c2ed86170ab616cc8e581d686c7096414085b30c2d0b961b394950031033e067842083af0c7c19193fd06920b441b381270e5e02ac38d836283230924123858d097a0ecc91241458042034c87986ad028a064482592df1c660a5406780e505a247041244191828a008487986ad0d5224ac23886870f5214040c883e70f060ae416084f10c6e1b4a0c8c4950042034c3bb82ff0a6a1aec368892b02da0b940eb90df21ae437431e85bf0b820642172d189032a0084069877705b20e8486b90dd0c5a0b9417190d91f6607ac931803b0c060c8a1d0c0210a6a1aec0b681d7904212120a2c02121e61ab4354892b08e2034c3d487770d0e0bfc08b86d1028a140424a8195038e427485290a30b7e18f433c87c32472195417284a11f4d071e294894c828b1964229819525be048c07280e90ba5045e0108091125614e4238804301a6066c39487a90eee045c0e3877f0cb2114c0ca92df028a048c07280e90e81071e34390f305fe24ac36884a907ce139484d86a90d5a140424a909d214a428c2df85c10c7a0cdc0c8c8a90cf1045e048872902860b0431b867c8087066c048881b06621ca2010c19b0086024449586f9004223bc30c85970c6624fc27584712226114408b41438e520ae4432411785be02dc04886f921a224ac899817f2ac618b40e3912f20ae425c0c885c92272006c18194ab107e0cdc416402181221be4021892b05060edc06b814322e645d41d0824f054a1c3c94481d70042121423a91110c5a442c96c81c50df2126408b87288933121423a91110e22179c392402184ba24ac0c08445016e558c386905709323e248788f371e0a013c0104711890a11d488885e7066e1c420ebd2891256075cab1848508ea42d20ebc70d20ae075a1d0c091032a24ac44a85290e29050e04886f9008624ac901877512864a240ca87752406024437c889b21a243dc0a1904b03de0e8448b83e705821e0a38ac66b0e2a19d20a1c8950df2255c15f85e9028618c448249578e2e0cdc36c4905a226))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac0ff80d70a52068c521406f871e01bc16e81ff06da24ac3039445104e1f8433f872d0732454c76680c3025214a41e290f917010f161fb8a71166251cc1e243f78bf20d6c63b83c5a43a0f121ccc9f5140e17e42948a4280df0b740ff836d12560e3c413867f00de27d44f38a07016e0cdc1279165142101be0ff836d071e19fc3038ecd025214a406b83bf06620cdc1e2806f17961a342708b84871f0b740ff836d165a19fc5bf85f90a5231b216ec2dd03fe149c29480d70346319216ec92b03fe0e6c29489192ab61dac8aa80d70902035c51f8c6d0f3a170463441ff8a6a035a0a3c1a101af035c1fb80910966143c49587650732051c3cc879d0676455429d876b0c6e14f416e414783fe201424380d707ee143c34a853111d21f042798147114907fe04885210965035e495876506620f141df838f229a0b7406b833b0fd214ea0d1c3bf066e01be00f8537178a148c29a401f8a6e50249de801f03fe06640d18b0500de2ed20d1c6f3290e197c27d940909ba0cdc19685270d620f146178859102906662cb84dd0ad631f40d18c3907ee143c0cc84528347165c26e81a307ed15ae1fb8537179a0cdc2b545978a5231f42cb852318e5165e1fb8537179a532c19b8c388ad7068c61c456186720ccc5d24553a4023eea27ec553067613f22a9c683066e1b3229ac1a109b9007e24c834f078a007c29b832d1769143e19883c489d712f484644dd8cc613740d2899c89bb13744da8331078a198c0ce89ad1266453419b89710676260c3f4894489bb198c24cc331069e0f12229c453034214a44994453805614a4229853d1f2a0cdc4068499160a0d3c0ba8b34893306841e4898288a71dac8aa9541034226ba1e2c453078a2fda229c1a510610f164188337174e14dc60585290789113e318912c87b30f7c67a83dc878b06844ca43838f42163402891d1087a0f7a1b4c20d19763392197c1c30a69064e1c286bb0d320ee40c9824f0bea38dc536918b054a08cc307813906d217ec0f8811d00ca154c1c181a5065e0f141ec810d133624ec4a789bf058211b409780ef1fd50f660c985f507721a6435d8e3714da462c30785fb049e0e141198369023a0e0c0d2832f0a4a2b1c4cf43c5922626da197c5290706069434c86bb077238dc536824f054a17d40c9838504660da408e81f1021a149c569832f182d0e0e34c86bb077238dc536824f054a17d40c9838504660da408e81f12316183c2fd809f1b9e1ca440d832f0cf90da6233890c86cf0dbc1bc86d8827b0ee415d85ee825b0e1c0b582cb076a3f5c34a88e905020c842d9813d0bba01941038903025a0bd2116c453093208b42758ee886c746941fe4133826204cc51242c986c6247c609402f834a00ba147c2a515ae0aa20eac34d1b1503de0ea8716805f00bc0cd82c906ce0a3c07b86730d0e1a341b487050dea488487c4369833e0ce448e43678eae0ce434f42c98336067c147890906ce067c147947705910d9e0f78fa0851f024407b828f0cfa066c25a94770d0e11ca147c091005e0ce437f41bd849e06f20e7d0c10c42430a07bc19f005e069404881fb034a024407b81cf27ee14a414741cf834a03dc9fb819f039d0a3e19c867c839f0ce42b040f78762067c07b83c7034a0d241c1831f03de0c9c1d880f7078e0d2418f82a303de38a401781ce84f3191c16a814a839f0f1c1a48321063e0e0c0d2819b039e494483486ae839f04a40e7904f25420ce438b84dd03aa0af432e8ecb20763db484f80f101d611743ff41cf8c0a0ce40e742258dce3b3422f41d58bd21bfa07bc13d023a0f1407b41d383a6558456941d38bd2179c539411d87624e9a07bc1a5012204f40cf802f01ee003413c811d03f6074c0f7822483a70694048802f0762067c09e82a501ca074c544823e83a718040e9907320d2228c76b41d38ac2149c2a8413d853a0a0208ec0f7001a02c40228279005e0ec40d5811d054a1ce40fe81d303aa157409e41d38e72067c01981a5012203cc23f83270e321bbc96c411d81ee003413c81a50122066c302819f005e03a407282a3064604a4544823f249e047409183cf07b24d542b5867103a61b3c2b08a81039d09e60d28091033618141d8819f049e119c09381ab22d609dc45c85e324c615ac061890b22a2233c294847281ef067c01780f706b20b4400c8a6d01a21ce40d2809103f6089619c85610a4e0ce42a841fb8dfe14a4322413d8dde184a07bc0f7034a02440cd86050762067c017831f064207bc151829d0252180c1b281ab0d76001c40c81cf15061a9c09e80eb0e320c9a0e7c7571d9a1bd209ec50f051e0eda017c3b106fa0b2c0cf8fb5034a02441128279089e458c0e781fb06ce0a7409e939f0d4e0c9c38c80eb005e01148fd92b9035619bc912436784f2113c0fd819b044a1a3c8b182cb06fa0ec416388370ca200ec022892e84f33ed41b3831b06d209e21dbc6eb072f14a433a436986ce08947da837d053a1a6c09ec1fb05960bd4436813c86cf08947da82cb06fa0ec494c80fb06ce1a3434d901d05ea0a942ee859103610d9e165819b044a4e741abc68d24a508961be8fb5059621441be82cb05ee49641d8844f03f650b41124327923a19f213cc2cb273a09e4165886722c634040d2819f06fa0ec4428869b05ea50bca1682ed10ba3e7449c42c98a52) (ReplayFast.packedGroup 6 0x46498385310d0a1b946ff83e082f34a241204153a50e121c46c40c7828a4994298856d0d0a1aec06382ad1c760d441a3835502a605e42d3801b0bb646fc9aa81a71d0a0f820bcc0c70d0a4fec82781450ada1abc1789065112d054ea918db8828b14c437684f70a961a1437684f7028a1ad419487550b4e0bcc1a383512a46174435882f10cce224c417834f034203c44509437118e08fa0a2c4f70dda14c424b86850dda13dc0a286b506524762060c28123960c7c1a488dc81731bcc04840b18b0a377a053c843065a1912042c4d9095a12ac7fa408387764034258911a80d33fa426c84af2149010e7fe90e3095e43ba01fc0fb06ae0522011c03f0b22001c03485b9284e4a2404984190086008c82280f3010a0f8c041826d103a02cc138812710be0b44190951d0416069c4148400810702140418007007e509c9448419008616e404980f30046411454480a7033e211c12c80c0814f008c5448591007e0214021800725120f8c20c94270b72024c079904500d24a8424392df014e0064056808703521452053c13f1f390216003803f284e4a2420c80430b72024c0798023208a01a42b780b5016e02c422b8a8901123d3c4238085091e1002042c5b900d2029c96e4083800e00fca1392890832010c2c885b9012603cc0119045083601a400d8083010a02d405b80a501622a2412d84910a2a211c053c3810c961002042c03f0b220f8c0428a8926a63d2c92083170172114a042c591007e0f8c244800704da2074138873710be10e422940838b724a2420c8043012603cc22681ba8047010c01f94272512106420d80230b72024c03481ef014e05f4041829d054205e2041c591007e001c94484190086029c0be83e3004607bc2dc809300d208b4079854d04ea2bdc0c580830aaa02b2041c419284e16e404980f3045a0f8c0f7841b00d2054c0608f9d010a020c9a381a883171064079822d284e01a40df818b018202141639347068e06a492b91d105ed06a61c081a6831702b47ce84cb110105f62dc809308ae03ca0bcc0f3017200fc0be8452817300fc2c8800705da05e40ed811f04e22332053d289008610642dc809301e6062c0038591007e15bca13928901720a8414e841b0b72024c034845305da076c13888cd014e047a0c5c007007e15bca139289004607bc05c8cc9031606a496e84c7100d06a69448043083216e404980f2831700fc2b794272512008c02181ef01720a8414e84190b72024c034817d800e08b4079919302920d9400b827102f902e620c8088810700640588149010e0f8c92b8452808700fc94484190ade010c1518083011321cc468838d039d020e2dc928101724e64021829b053e001c01f94270b2216e407e8a6d0106076c13988b281070b3417693ea808702e49cc8007007e509c2dc8591208a020c0c5844b05de132402185331a12145443e81da8087001c01f942725120bbc05c93990316112c2c8856f0046020c822841b0b72126499080890086070c0d482730bee06ac47a848d076a14541c086f91189010e003803f284e4a249cc844b0992411420d85b901262a244239371076a0c3c25b8042861f114c09081a106810bbe2dc92808317164494480b92732020c20c841b0b724a0482285b901c24ec49dd845909aa10f43484083a08a16e4041813f2501020e01f94270172411418a830f24824e6400392890832106c034856f0032022442f808315120bbc35940fd898e132c2894083810615c499640b9800e00fca139289083615bc05c84a501fa062c2b340fd817200fca1392890832106c2c885b9012614d4151829f05360bb40ed8a6d01fa15c41cd84dd07ed14d62dc8069000e00fca1380b908021294944841b0ade41140c5801901ba0b44865418b8b7201a4200808b09921aca05cd289083616e40498453000e00fc2dc80932512106c1e5818b083215bc3f385350172126229ad42700d2006480e808b090e4afa05cd4270b7201a453682a30802040c26580b90a2a175c4394315853e0c54822438d91a2189431590c6870316e40348380838301dc0398018833b29b4154409b81220e3404d8091033a120c240838d0381143e006801300f913be0938f1a89bb18bc314901b02be447a1fbc8d302ce056c7f6439b8736059c4734163917a0fdc0ac81631d7112ce3a581310401126600b801301b910ee057843a88a7055c2d0443ba3760aba1fbcfb71f260574755419d81221bcc4088889071a46049d793a92a8a353c47b92a9033a002c00493b901e50f9e7f690010c5240420abc15702be056c75643c586a6093c020439b9de2057c75c43998a16123c4728018871f00840d342e7870a0ed48e986870f1e26ea16ec3e7003d0b0e173827a845b067401041ff8cae1b120e3c43b038d06660cc8682838f08b400f41a382da050a0ccc3310d25051e30493e70ece0ad43ef8751058501be27781c6803f06640378147034630dc446806f0332007c3904199834a06620d1c14703fd06660a384dd012214a42594147834201bc0cf872081af121c956406f8346051c0378c6701ae149c29a414780de035c0a38c7d090217040cc4147828e07fe29484dc8347126406b406f81ae07fc16e806f0a52068c599406f8a1e01bc1c781ff06da0e6ca548e750ed60f04160873106b501be0ff836d0cfe01bc2938b7c871f)) (q (ReplayFast.packedGroup 6 0xe740cd875f297e1c9c1ba42998352066c3af82991c621bbc33283f30e3d0a660cd875f014e19d412681a910860e740488857061e0ebc33291f50e4e1cac37d87510a3a031430682990eb5029e1bf81a903361d7c1f680a7013e143438f94ad0cc9029e05381a9812206a4017850c8353066c3af8669035220d433a4375a3e614720d4c19b0ebe0e8c42b83a906f20ad412681a90c8a0df4165840322aa1d3473e875d0f3a19943cb86950fb623a20d4c24d056a215c2f4875f07460dd43a781a90a39100e2f487470fa21dc46fd86c287e700841f680910a520fbe25a812f10350fb6421812f0ebd0fae04f8021012212d440d8865025e167c38f847287b33e644f540d381220f6406985210dfd034e06983d887d30cb440d43d98fee0cb43834369838e15241b483d904ca09b488e43e38c5e113a1ecceef21c243c42a281cf21d10f061a392ec8777007c86241b9857a06e21d6cff7095a429a0dcc1b902a90b3e237889d095e12ac7fc41ff859e07fa1cfc561154a0cb454b438d871a0e7c7bf81db1ef10e7e0df825b1ee90e367be8f77040a3e0a1b4ceff1e0a096c7774365aaba54b425342f185ba11a2163c32b2ad214ac28995028547026c46a429385263b7413290988527076c13a8eda82ab0494761815502ce40da0bdc7b105650496149841f206610dc81c859906ca055481b815f02ca3f547cd82a300b203ec3be8791058e1254913933502aa40dc0b28f9b02be3f5407d8293086e40e41b2841f20661664151877d0f220b1c24a922702f60164019812524964a943b187ab0ec2006407881eb05fe0b2c17a858d08724cb494f85d505e241043de854f0c764524422836885470d9407881eb05260a8c22e80e51e990e06027845d05b60a6a1b2c4a901990a4e0aa9037052640cc0ed835c86ab14ac8df429386ba055481b81bf260a40e20bcd5690f8905560aa842d02aa0a4c81c84351d86056c0b08fd51f36128401e817909f2037a0bcc1eb01e618ac6a7903a82ab0a4c81c81791d8609b4819836502f20a4c81c8ec3039607ac13690330e2636d41aa8449097205547cd85450ff90d560bc8ec327060d520bcc293207203c40bc81ea86cb13047ea4179840a40cc019805d02f201f21aec0f103d50b6e3c482da86af00241f0435582aa3e6a149c6ad208504b609681a8851b22ec144c29305120a341438fe485133d041448f4685273f847f882931e850d16491851a864b20041ab834514b62004192835486af069451a43459002069451a8801069e0d121aac1a1126d0c96192866113f50c9604d8324868b0cc451343258a52296218bc76b2a290c5619d869e861f0dec1bc867485e7129c178c5af00a105fe1a9945902fd0bbe01983d885db3ca479684ad1e250bae1c2827c85d329b43f542dfa13a41fc107904885b7100c23d42c7880613b2159c40307dd0ab620183ec8547100c1f4429b88060faa00fc5c3003d0a5e238801e84eb104c00f427189ca007a136c40f003d0996206801e84b7102c00f420b8812007a102c407003d076e202801e839f105c00f41cb882a007a0dfc411003d020e1cf83448087020c02141bb85964232000c211000106d60488476819b03c406641a9856a0a5a0c8c5690f3d062e2c184c2831314dc048417d85b218d20b6c08b10d505a61a68d62828b0cec19b8331152905065a18cad18a2246464c41178b061332009c01306b9031e923860280df007c8ec893c801f003c29886ed09ee152c037882f0eaa031c2408dff07b501be037800e818f0ca4007c0c70ada068c00786370289003e048800f0ada031c06dc6ff01220cdc394400f822e0084063800f066e1d5a007c117018e033c08b8021012214940da88550a52050400780da822f045c298856d0d0a1aec0b488e9032213cc44f8467087e0a120b4c0c70ada050a08bc56d022e139c36c824d00421cf41d180c70e06024439481d70bd20dd43a782970a31045e063811702a30cdc38b4117818e045c17f816c822f031c30b8021006e031c048815102d2045c15988e90c0a0f043b5876d0e9a0b6c496925c822f0244063811682d3031c06741458ada031c27e412d8ea6062208cd1f50de1031e0c5817d028a00840638091023206a40b44119825a04620d4c52901b504660db811883170514063809124ca14c42b68685064a371c43782bb1c9e18cc29280210a421144401417d828a15b4063809102fa19ac0db844082fb15b40a280e78042039a06dc50d0ebe06d428e40c7828a15b401081a7028a031c27c856d064a1a1406d8531025a062c372835302fa0084416873d0a3204bc27380210e7a0bac27c9265018a062439587510e121edc17486d90e4a02cc16f91650036212410283f28317051406384f90ada0084342812d064a0bac089838708ea05f4416873d0a3204bc06281890e561d4438487b705d21b6439280b308fe21e42d885a727c2498426b417d8122008423a83311036146c0da8758823300841328525066220ca063c145004204646e392650576160c08c8dc7018e0a8c2b68145251214c4342886f02fa1384096834282fb225c39981f12322136c285848f01fe006405687ea818f04640a28531075a371c307890324ca0aec342856d018e334c0be86b3112e072c480417d8b9a225a08cc1450ada00840d38387260e04641a884ea8233) (q (ReplayFast.packedGroup 6 0x376483d86a70d4241dc17180f706fa0d14a998def05f223340729261235e3d7418281e481db030459f815501ce02640489075042203a6294867c81cf067c000c897071e0304000868b0b0603a2000c0c101da4c1459f826702aa0244000822901ce003c37c957a81cf030459f802101ce0e1c0f1925881cf03040768b3f04ce0554073813681db02442bf830901d310dc2e840e781822cfc0aa809101f2000407b833504510006866907501da427c35686a721724324255800081830084048821901ce069c07480c103a241a49a68cd31c5e11420e8c1d1043203a4060826701ce008403882290d7a1a7c34190cd0bca1a849da41d1843203a406080910c6615fc30083090ba20f2c65d80710a4215ea060c0e9043200840d380e7016623c40e88295047e334c060834b0d5a11043f387ad0f250d2e69391d2818308fc07383b50d0e03a4060423f81d208640e8812e82770a5404886330b7a178447e893f047e02ec09d86090ff214843e5423f8042139c39e86490945074610c8021034e039c1d8847108864a9c8bc40e9843200840d380e70b9a03a41c580b3088209f40e8847106dd074607482190042069c059838b01ce1734220827d278217242e7809103a21be447e813b09ce1cf4251871f0c12056c785413b81221be40678a0d017502a604886f90042105409d80a883a3008400786872a020c8c2fb858f090a03ca074c0e7047e086401080e90322003c3438cd30646491c9f9419181220d02074c0e7047e17242e785cd04320ec40c88641069607441b080e901c21fec2ed84592369039e10c8119001e039c248829503ae4f040d1449180420534257837b8d5a0fda073c2190232039c04c847100d615fc1bd406b80420464007814d1176024423b88a301a202d40108119001e053444b81a30b9e01ac1e14477a03e3af43568167201d11c60488443017a353454c871a81cf039c10cc0210122067c2388477005e0fcc26284c708e6003c37784af029a38c47f38ebf0922086433e44c7833e0cfa262c19f0132008423c890a8987008404884b98a5212d223cc091149a14a429c4477833e026423c8fa108ee1a841918129096f14a423244b180421d5c37a871f0f351196010809108ca12d223bcfa101223ed4561880f064e11dc47786191f9e0584785447988e2008423c800f0dde12bc45d814d1c623f9c75f821909221b34196869289231bbc2cf8477074911e60cf8475867e0fba238c19f01320eac1d783a908cf14a41f7c021012212d41f7846588e61c7c432444981221e2c15a886486f7024418487ef02790dbe95394a68697024418480910ab24e2c3f785d9027a1fec08c4229812219f42f385e90aa2558c35e407180e208a40aa4071845e01c2114c21104523b3a1a2c6a10d4e1cea10bce1f21320d1410b907c868b4264111822f046207ac773842f21ad0c4e34094aa85f7219c40494728527024421f42138bc2000c2bf8af7055203cc21782fa83cb00841a241cf804202a20e2d18b14ea084a05dc0bb067617b205dc1190176073c23283b1004211e40f781c508be19e494c81290bc9071604881c5049e02dc8b28678839f008423c849902320cec2f681cf08be0cdc37a85290faa02620e7c6ab09310666a7394730626499a0cbc2931dbe082c84d418f9dba42a40e782930b5642aa097c0910df2119a08cc119025e008439e84a3149a0792089c0d1016a06dc1e1811300e611c208cc499032e079416082b9057e12440cc8475031e1f843968119049e0cfc3c981c303450cfe29480988233008408c86e6832f079444b8499004212440d1818f0fc21f8c396870b032e0d2c01084491059065e010833f06de0d9c1bd873d038602640cb8a8708e904be010812f105912be01088bb132d128600492fe8933024408684730a72036c0108091096a0cc419d881b229a19f43f4886481b7024406d4471848e1ccc238449189460cc4405448d81d6177a23dc33700421d5a01dd1b7229100d6466811f007600d43e4418fa88a063a23bc23f048e00ec9f9447183e2006216dc2db055911be2c488f683934e640e4827a88d3123c3e24467852a105630c841488af3b848558275216d114637c8267014d113e944869707f9101e203844f1c86073c66c444f84ea06fc6704407880e3372224d1f50e79110e1168ddd034d110612981b1050104be097873c851b0a3423a443f8fba1484394439f9cc605a210dc3310eb1021676a821a80d302140344145828a0e7a0f4c1e9252a0ab2216c217044640ba20cc5a72725105e1e09448882b23bc86844138a56131445844118a860b4e8f382d31bfd103e51b812f17fd05d60ba8b4c881b0cec1988aac861f156c187801107f9102e26886a1038d10262938c96880f38fc0e58e5a880b5094336913688071494294899e85e30a5c17843a387463bea1f6cffb2002082c75d43a38416439218bd54106de0c5a1cec6f3290d0de61b69514862f455418b436b86d60de412d826d1df50de677681cf21c90dd6295878d10ea1f121b5cf01222e0994875430f8aba0f5422142c586da0dac33a42998a72453423941a9914618040eb90cc83372194a77877e814f180445190cc813308b40d380a70a1a08b43af81a910860264322812f075638c4377866512a63b3204cc1a90131029e0d488430532191416280a70cea) (ReplayFast.packedGroup 6 0x24425c8037033e02641bb852901220fbc2398465075204c40a3868d0efd00de01a86d90122131c3754035804201dc01b80a7006a003c06980f70a5203a404c88bb0bca03b207bc021012212d4326819a81d30efc01a838f001e034c0108077006e029c07480ed90d209342f480212ab609ac3b68521011e07841928d3f0ead03a62f4800f1f2a17943b5876d025204c43a487d31a3e13c490683710e09034e0108077006e029c04886eb0dce21dc3d98e950f3901de01a80d300ee18dc2e94077806a034c01080770c6e0c5203bc03501220efc069800f071e1794098877f0a4a1e5429080b5109e34fc31b8a8900ed034e010890f01a622ec2f280210435034e0078034814f0afc48783bf03ae099c31b8035877e008408c80bb006a099c0eb82bf0dce1fa40a8403581220efc37c80a7077e024437c849906ce02ec08c834101a600d42f491410dc1034e00090c500424344303862509c642d423f883b003e145a035c62521a100d604886f922e645f4866400180d6067c01a8091000207ea01ac0990a5200d404883e88183130c04c406b806a068c000c035000216b406085cd069a08ec010809101a6046407481a7001e12440eb81f1077201ac30085fd01a2095c44c40e9800216b406980c1047217340109423034e02cc3c987c906a60cbc0b440d3806a067c06980990a520faa069c001018208e4010803506fa0f6411d80e92abe0dec0cf80990a520004060823906fa03a4aaf953301a6041c010803507b21e2c224819f01320ddc01a80911036008425a8001018208e411d94ad0d5a11cc0ca824b04c21c8c0bb40e9806a067c1f980990002030411c802106fa0f6429486a70f8e11247fb40d38002030411c8021006a0df41ec823b01ce06b201ac0c1000200d4069823905960df417a86a71f69034e01a8001018208e41c783870b9e06ea01ac0c1000207bc01a80d303ae08ec0768ee503ea00840ad81611fee3ec4074925281db030400081ef006a034c0eb81f50476008404886ad0df2003c3f3925307ed034e01a80c1000207d40f785ad0472008404880d3071602cc3c9882b04f60d4c6bd85f701d2494c42d40e9801e02a2069c38f006b03040cf8099075200040f785ad0b9a0d3411d80210122034c35686a10dde131c25a86ff08e611944328373028e04a40ab86eb0f9e0c841ac803481a7034c060800103ea07bc11d802101d23b9420a8161001e494c7d840e98182067c561800103de0cfc22440d381823c5c00081ef1ce21f3c30c88ef0d4a408c0af9124818300042d680c101a600bcab282071c56067c0748013074a16b4715956501cd03a67da86a122c5034e06080010b5a00843dd92d31ae21e3410483ab00120194069934d033e03b40748e310d5a1a8437784d7117612440ca84770c46098c11240ed812215fc22385fc81d300042d6820901a601943dd809100260c9c073927f057a0eda073c6ad08a5034e00085ad041200246b892d3018202441bf809f247e235ca3180b70711030627e80010b5a03049698e2b1a3e04ba060c001012202b413380c10d4e1be400780d30f761242069c2cb071e0e1c36240c1815a099c00085ad071e386c1c3889703fe0b2c1d8952303a902b608d81930231000605680d3112e03040cf8099000203943df837f01a6039c1e383af08cd039e00080c1033e026407287bf01a61bbc23340d3818203ac00080d306fe3c5c1d486a10502472c03f827681a7034c00080c101d623c407280ad0042069c1c582b10276110413e40d38182008407340ad8042030405680e7001e0534000859f0b92039407581a708e20e2c43c828c815b030411e85cd000202b408c837f033e06f423a40ad804211043c981a706fe0ffa03bc6d30f6606e4382400181822cfc010800100ee02b406980e701d2067c78b802f07523ed41a48269063e04a430184b111de186434e8fd120d503a601080c10002034c0738077012203a417d834081d30084060800101a6039c03b80e9027e1a340c88a6d29cd03a606980ad018200840488f3f01d20d1c1d881a91af60e3a074c0210182000406980e70b9a0c4c0c880e512a9039e34383b5001e039c19140d3815a00042e485cd01a6046400784af03ae0ee409e8dd70345034e05680c1004203c4072819f082e11d400794ad01f222ec0a6837d1ffe3d24805845d124102b6069819f0182000435080d301d21ab42e485cd0042024437c800f01f2053407b81d7027a0ee405680ec81ef0c14034888a81db1a848d8818a815b008406080010d42034c07480910df2003c0a688bb02d61ab403985c90b9e17341a4835901da02b407b8d65034503de09e82d703ae34fc18284e91fd903b61ac8349069a23348eb81df027a075a074c02101220c8c0cf86f9076a003c073c31f05a22092069c6a10002172406085cd01a60a041c783a9063e0c4c168801b0382039407588ec81a70264010809109720fcc06086ad0d42026459f86a701a6039c048833f0f160afc447847908e5039e04883050a52206a069c02100b205348c882f922b2034a000c0e70132000404880ed01ee030459f80e90c5e0d72074c09901822cfc04880e90afe53a42fe85d927da14a422440e98132024421680e881ef088c07440ed812203b42bf83090ba210dc06040ed81822cfc0aa80010042024407682290422)))) (q (q (ReplayFast.packedGroup 6 0x740d680d3035621fc07781150dc60d4c1a388b900de041c07b86010042015a037c55d0ab603dc083935d07fa36b40da4057a3b2015c0dd806e835b045435d80ef01ee041c1ee800b0012478402287770a2a041c07b83dd001a157c24981f5097606b20fac10701ee015c8ec801683e350dc22941e5820e0084078801683c30cec023417f84e2404a06cc34702fd007e06c801f0d4207840a391d883c303640f092e9226a007c0f1c22d248e039a0f0c0d91636007a0ebd0fb21523df465f908281b3034c04880d90139075680e816281b30314966401f910a007a050c2710142074204ec09d094246b204ec09d115e00ac2438139080e145418783df099a002406c409da3b20f6c02b83dd0ab602740e341d184e20b7486a41cf845a0eca0e6c34706c503660848407001603620e2c17122d1035e09c80d68387068c18581688047091c0118248837b23ac85541bb86d6221c316862321da099478141b9837206ec87f825b21b506ee0df820521cd06e688c90ed03b64422000c469000106de24b8000836b104c00041af86ea00020d6c411000106ae169800083530e7400041a7858e00020d2c2ef0001068eab5800082f305e400041a18f8a00020cfc3550001066e1b280008333218c00041918b8200020c2c3290001060e45a800082fb095400040bf817e00020bbc785000105ae429800082d320a40004155865600020a8c34f0001051e13f8000828712fc000413d8a22000209dcc29000104e62958000826f13ec000412f89ee0002096c4f50001046627f8000822b14b400041138dd20002085c52f0001041e241800081ef120400040ed88fa0002074c6ed0001036e2a5800081a7152400040cf8a820002063c53f000103161518430818706bc1f188ff2215030607580bd8b662114280801a812716c404940bb800214ac19586a102a502d6892911303b643da059cf0b0c523bda056c1a5000102ae22d859d05b502a66068000814f0a9440982aa813f06840004099a3e2059cac040918a8e000201ac05d1e7500b6746947d0c7d00862a28000803f00042a380178002071c23583688003007c0cf8099003e005c0178001012214a41f486fe802f024400b802d10c9005e0168021012212d400b8298805b131c00fc0170232126400f8021012200b439e84a3071e05ac1c58035049e0ec48a78ddd104606ac0fe85f7022900d600b81cf005b005c00080a9000211ec00b80bb0232000400f94a909f9005e016801f002e20d400080da805b007c00b883500020084016847b0e7900b600f8017106a003c01a802d0f060a4ca77872b0e12149439285190c1603141e582f0805b0cdc0164035805a0cdc00f8017106a0e3c059838b076a02442738293038a02f409c402d801e007c00b883500021c0c3828317057213f431b80ce802f007c2cf81a30003027c0008897005a005c68f806519a500b604f8035000204ba00bc01f015a02cc04f803500020a54053801701220e4c01681cd0fce54643548fb102c23b92016c01f015a005c3fc80a7005a5514a8c4001803e00040e18d0701d602aa056c38f013f02b401a801f0002027c7da82cb07524dc468086a30d361a043458ced073e46f4945835f01de071a04fce77033e027a056ce77006a04a40cf833f08c902ae053801f070a024413d87c90b0e232a053c017006a007c1c28001016e029c8b281c306a602ac683819f078e070404c88c91f3214a434d9163295a0fba055c01f004202dc05380170002341c03983c3034d029e0538021034e00d40538295015602b400b81b7072602d468f8065036902d60538896815b003c01a801f05ce12ba055c035025e029e01080a70252067c04c80ab029a003c01a8466815700d400f83851cae12da053c19f003e029c1ac835304a638c473186ef1082027a053c19f003e02dc1af838504ee001c42394ad013f00d423a4017806a007c1c2800b0022005c0b8825109de001c04f8847033e0264233809f003e0e14a56409f803e09441c280a322ca05c401a812f1fae225a041c0e520e500de0558232806b007c04f80ad003f007c04c8035012200dc03bc529021900de0418077006e00040108091005e029c377800f1176053480f90190c4e493c8114083806e02d40178083014f029c00f83f30132024445581850e5a1f842948539278e11ca05ac01f071d029e00f80c081071bbc00784ae803f00d4048801f033e043200fc19f006a0a1405a8367006a146436c80210e7a00dc000809101861be400787830262031c49a82dd003e1a0c08980a70e0620b40a680831fd2097c788401f806a1e0c28c86d9057a007a063c03501220f2c21f401f806e000400f893505ba4272061c0b5006e034401a86d900ee0004061868304ce05f438183c301aa060c1dd40c3806a00dc00081130286029e01a851900421cf401b8637103e128c14b83a7228e030c0cc4077806a024403b819f0cf6043203bc091006e00d40108077096a043429c802f07e6293423980010042003c447814d095e18b480c4077806e00d401085e90dce1b64370802f07560fcc3788a4d065a117c4938716806f00dc01a802100ee1cf42738191001e1e0c098812d0a3101de0488077098e219203bc03700420ad40cf809900ee0ebc377800f1c6212bc738858f018e3dcc7d8810b125901de0cf80990042) (q (ReplayFast.packedGroup 6 0x3cfc022805f055203e400882710142282409883e680c31a841918061014224545b8406196ce0cc45ba405f81ca0012022c00501ca00141168017003e3cfc022401f800a062c00f8503094e017c0318115002e03e4019801d00221a9c05680e50fae018413880a11ec22d5c19b8b7080c70014019801d01ca0aa202fc5a7000a2c6c00f81150a0a00448ce9350803f017c0028b1b036e03ac00f85830d42005c116818b09162094244849b0a1600cc07280ad003a0c8c17c81450382023412c861080bf001458d801101d6007c9d88017045a062c24588250936039405680f9167e08f403f8273084e084c9df81df008a014413880a102660f9a028cb7505822a32022c005006600747b0815f0511007e002818b1636129c35381b6802f001409c80171636062c11688e3090e0444015819f00be054ca9b843d003d005e00280330022005c02281a501d6018c25e83e1276e09042ad93b124f20142031c0050272238c2438045034a06dc01581110a264b94008869b0152024c0444045802e04e404f80050066015c02288e3045a01f4015805f236a090202fc13911c600cc0e281c3106e4642022c0050066027c02b83e10686156c0284017813e00140198045002e015e24380fe802f0014019805b00fa005c0f7822d008a46440f98051a59a0682022c0050066016c03e801703de07cc1168111027206940db80d101ca0064015848f1102144c21e92cd01520684028819b07c2157c012829d05421b6c05340258022022200bc0050272004400b81a501d60094243928909a5009609c803307c24edc2ad93b1259a134a00bc0050066016c04f8017068603fc0d0844f118d005e002803300b601f409c8487060e134c0fb92cc800b004400280f30072027c00b83e12a42156c0e383fd286e019c2294017802e01142d5805700220014079803900c60f5402f816b1f3e08b413880250b4e10648ba861906c21ce47ab814d059e18bc1d1402580be00440028271002e01142d58057004a03cc01c806307aa3e7c0d480b7013e08b4050809d055216b42e881ef029a04cc1f6409d867a14a415c8b9480c7027497f81c6804b004400280f31f3e06a400b809f015a018c012805f0022005c2d5829703a1018e08685291341017e008800501e63e7c0d48017013e02b402f810d0a52269202fc01700220014079816b0072011497f80b70b56015c15f8175066e2c3202bc011032e063a022c011000a03cc00b8f9f004b071c8ff8088802f004400280f30272121c05d802b002e101c96e809c800b004405680e1000a018c022809d235a108c09c802b004a0f5c8df80570116159c41b86c700460512012c005084649ac116855b07c20abc03191ad097a158c8908011011206442fe824f039a10ea00fc5a900a1001600881c70b06007c1168005004a0f8492380d2804b004407081c7045a007c0028025018a017c0698583029a163c3d385ad03de174202fc0e10022071c116801f000a009406285a901aa017c0a692530296163c1d8831b09160a9c253825700a10356008801f01a70e6c0ed817280c3080405a4025838e160c1ef8117001a491c0ea827503b63aa40ac8eb6800b00440e3858301c208b409c8025028e068c24385a900be0d34022851501160014030800d07ae49c40c6831b02d9018609c84870a2a022c02f88370706159c0cd40258022071c2c180e1045a47641f080c5055e04e48ec81b70b060f8425e822d0d42135c9388a7f11be1e9a00fc0e10022007c7788edf00c2071c069802523b1034e069801100c202ec0e340d3802201840e380d3022e08b42c183df248e039c00f8efe81a7004403081c7003e3b7c77880e1004b0094062c5a70b060044062816b08b210f43094061803e3b7c0088ef1224200963148efc803f007c0e5802500c6448400891ad08ae18a488c40578b6a05a200fc0e1004a018c02291210022390485490ff0c4643f42c4801f02c600f426683e10896067c211401f802243f472080e100c6011421181a701fa007a012c09f045a004402b820b004a420c030839b02c2034c7db402581c2004402b820b01aa11540f581c70b06027c11681dd099e440c012805f01ae05847db40d78686051c929402587da058c012937f0afa440206ac011038e015c10590a901c208b48da80ef21fa116406b8623087a035496190fe81df004402b820b097a46d471f8e410896067c07785130b2a122c0ea40ef8022033c88240d7802246d4854858321fa11649968623087a037487f817d28dd015e00890d500ae0e8c84d81c70b06031431490e681a70d0c063d253007e051a062c0110b4e1754953801b022a03a409d81b72261015e84d80110c5e435200ec05b262d0046083801101ee03c401080d3022e3f12008c1e5013e03c40638021003a03bc07b81072512015c8ff8d2d0eee121c0088009021247840098515236a1014001835f1442090c0e94057818e034c00e80f7020e015c0378003018a0ff41fc801101ae121ca0386b90a2901be0d6805700dd06b602b912c803b041c07b801d07b501be89986272199007600e917301a6160c02b810700de205c896406f803a45cc069858300ae041c0378627102e4332037c01d22e6034c2c18057020e205c899405780ae187c31690d080af44bc31190c4803b15742ad8115035a034c0d586e3068e) (ReplayFast.packedGroup 6 0xe043c08745015d0296052909c815f0c740f68f5c814b087c83640a1886a0174034820d00220f34041844501420a941278cbb0147049411588f907020b7c10a906c814300440604093879a0aec008801b8b5e006c8ce843d26a10216560840e810710dc0c581370005018602386a109ad017603583cd00c210740418093003610f4106805d0796106c07683cd069a0f3c04292a1251603440514085841a11642f0813500ba3b4c81280f3013e3b54940813901fa2204042812102b205747524093841a0174035841d010616e4959406180d60284075809300d6020c05080eb01da00e41e6844d014a028c9508060814704e49f083f5069a291a04ec01b0bee55fa041c06b083a01ac076820d013a32ec041841f0ed1020e035820d016e0b0c1e685f707e216e404182a8813b01ac2148093825a4a84048821c80d7004c001405d80ba4152030c4df204a3b5431888fa80af05bc11b4043a16a01ac862403180aa014c7f04025875a42fa00ec1331839002e0058025261e004c00e80ad0b9e004405c818903524f4c091806100623ec43178fbe8063088419d810e8017027c0128043001608b4492400b804a4c3c0218013003a173c1168061011a10dc005400d80ae02a2005c22d002600742e780111d9641a49a680b100160034004803103c6114c0a482911b3a0372046c9290a4e27a2030c013224600740b384371e11010e012930f0026007405685cf0302018404f808d00860cec0e9912302be059c0b2901f1e123f3403a803e811b100c08640438026027c00e85cf030a009430c930f0c0a010a030c013003a173c0c280ad004a186498786050d42018404f804380860cec0e9404380860234766812909ae056c0af93051df50236046840913bd023619d808c8087010c19d8af1011b14a44a84061821a027c20140439d9a04a4098840d09c21b5a012c013003a06140128618806b118c37b8786804b004c2d380bf012600941c4809f006a010c0578fc523f60262021c24f002600742e7808c806b093c2d380bf00260074049802500c20e242e7808d049e027c009801d0b9e169c05780a301c200d4a2d81230f46039c0339373106e100201ac0e1015e033c35386a1049e027c009801d0b96173c2d386430ade0a941a8950f23f603fc26a8034804b169c05f8389002600740c285cf00f203ac2d3827b008601fc01286148127004c00e84370126004c00880a1013a04e42058154813b004c00e80110b4e024c1e9822d013e172c1a68185016a1a8435380bb26a6006c30c83c9029a0e6c067809d28321cd46cb40bb894e027c08f816f05aa006c0679418816b004c7e28013003a169c0c2801101b6142430c85cb069a10e405a8dbd1eae1ac205ac0130022027c09e80a780260262050c013083a0072049c013003a169c05f8389030a172c2e7848b0912006c129808d0126049a04ec2c908da04cc29389c48127142c009848b00e6121c116849d0c32114c08e814c811b09ec175944c80e703ac07283bc80df03ac03c806385d207e2030c013002221ec05781c88047008c0e34035880200d40f8404384f64d0ca2d402584a60baa010c1830027010c0488021026e004c90885890185004e02180910042009408c8012808708b409b87d90316024402183a4804b04bc09b81190049010e0979247023204dca90804280bf23cc7784047827204b406d4043826e12f4048802100860914923814d06361e84357404389824ca40488013808e004c021820b1e09011e88590e104da3bda021c205002500b617b82f9070a2cfa012c3fb07f2156c1ab4005886a00cc90893b7012206ac002401782ca3ef2009d0f103963bba002d1730b0601ba001c0050022000c442803307be05ac8b980248007000c067801d0d6a005c11680030a0604540678011000a03ac9dd801300664edc2c485090a0e027c056801d0d6e06c432f86670be217641c883110b01005e00180cf022a00740088005002e4cac072822d029a00b40dc80470c7e1fcc1548042808f007435a402d802e00140018115019e004407593bb003a00b2009c00500664edc04f8017003a143c03e81cf00b6011c009802d805a1ad2009c0130645011e002801726560074019801103720674021c201096605fa009c5d50b5e0bcc30e86fd002500ae0af8ff88007001400880172656007402181b901ca027c0b5818300061c341548201014209c47b089750a522e52001c011030605ac00280172656007402181b9005600cc072838d01d602b411680250bc2162422593b700061454245804711ca1fb40e0805b055242b42df40478bfa176404681c10032016c1548047067616fa012c01d0049010e00e8011000a005c01980e501d608b4021807d0222017c9d8932d283200640b5917322ea186430983e1017a16bc1e094e722d605347ce93fd0d65017e0028043022200cc03e802b01d60394008844b276e144c24581c10fda0ba4927813b0c3101662078a3718ba29346244043800a016c01980e5002e00440b591730c320f8402180459eae0ec41474043800a016c02c8073003a039405681e7239a051200fc01100860b3c3188068803b001400e85a7163600440b5919d031645d4246401d800a08b400b801f1e7e03e4019801d002205ac022805f0552018c10080ad00c202d2031c005006600741168017003e))) (q (ReplayFast.packedGroup 6 0x513404f87f101ae543c7ad8089016e0134008806b0b76164411687f1038e01ec021804900ea166c2b2944d070a001c137801505ca217c14f801f029900b6021804d009201ac008820d00ba00b40e38105289a01d4003803705164e842b2800505f900de00881bd04622502016c05d00c200b4003820d009a010c024801107362304a2680650b5a4e82016c0430096018402e804900d6004403a8079085e01fc07280eb070a019c03482e1006e07e443880510d4e00b2028c0430096083435080ad013e013400880fb001a016c1678050806f026c01b40698b4e21e2033c3850552064c953916a80c301741068043009601ac00881eb00c201d411680e501d61f2413d88f10d42019c1278277068e1c3c9b5885b0d4e09e2033c20d002250e436540618022422a02ec0ad00ce013419d8061057a017402d4067841a004465d810480c3010c02580b9164e0ce45818333162a0b2c10686a70d8a0e1c1cb405d8086013403580111dba42a403a807902ca3ea4116809f018e47ea025c0110095016e0088feb02be42a202cc5a502f5013602180110122012e0018ef6809301ac008817102de07e466c404382b601b40088043041a2304024905300ca08b404f80d7002208bc0a74049802208bc7f5404382b601b40088043001202441cd404382c201b4008809f0086002c2108fbe8087027c116816102ce01b403580110122033c0e38fb71c8238fc2c1803d0c060d0c252849d0796495c0089101092a0b6471f90a900861a849569103028e43f431e814d01be54fc2bc864f05fe3df484187b90c360132021c09b155654d2015d2570116159a012c011005600440128ee702ce4352015c09121c10096001809100860094359801100564352012c01121aa009486e802b813e00440af81651ff23ecc2528342804b004486a806b00f60094024905300550126008804321ae15d484c806b20fa49348a487a50c3632fc0728f748087004486a806b00f2000c350815f02ca3fe47d9822d013e003479f40258022085a00ed39908de09ea001c01300920044009801d220a55e4008801d0026441404f822d000601e4021401d8022004c0018079013e08b4072801d004a012c0b2805880973ec43188fc6809310dc001404382ca3efc012cf3f02aa47ea005c00b02ce0092005c1c7013e000c88290bf0c52449404c8fc506860f2c0054025838e3b9477b80b30c5e3c2406d8115254d007602e817900920094004801d1ef63e1c7b2859919d21e043a28f18803b01740bc8049003a18c4853401d80ba05e40248025001218c422e80c30086036c08a810b0286467400e85af03cd012602e806b001244747c490f1095a117403d80ad218a2b641608c48804b009486280c30c52036c8978115287d009602e806b00b604440bc800900c200947bd8f730092014c2cc862905663e343bc807b0b6646cc2cd947b01990096030805d02f208b404f80250c620204004804b00d622fc853829b120e29444e283810ef204ac04b8700804b0174318802480c318c40758f2680bb01ac00484250856057c02cd105223a18c485f40499f0e12b47bd400980120044805400980b2002458d80a6801301240048fff03b60172004c061009211ac8d685ab00120554a904061809240640df805d8026404a024c04900ba4062024c3cb03163afc20e8fff0092004c0cc8115088a02ac7fb9023254e18bc80f405980b2406202ec011201601663188ff68047004c001807b0b9e0044011405780260614001403380ce494a018c3a11261001603580050026017407683cf038e083442486bf087a00cc01880ed0272011c03088810b1601940688018806300cc002801300ba01ac076820d038e160c2e38031197608b402c953f00ae0fda02cc7e7045e088c28f8ea480af088c0ca4033800a004c02e806b01da08340e385830b8e00c465d8070806302dc04e401b9dea3bc42558ee6800b08b400d806b0796027c056800505820adc5b9852312dd00160728011000a01ac03a8057003601740418013088a00c40218089019e00cc03480591c02127c289810310490166222805d0022006c002806b01ca00c40418013079600cc0348043019e02b403a805703c2022404a8e112142144c256849302060162034c2011ede42841c090ae806705dc035403180d6006c0bb8618800b020c00d820d006204dc09684bd000a46f48564031800603ac02e820d00220f342dd81390036039403a801f19760644018850b091e4ec40c380728063134c856401f827202741cc80e28037034411680ad041a017404180e5006210d41e681f900360aa401991a30b6e007c24781ae803f053400f833b06662ffa02cc0591fde18947f840598c5218c480a403385520ec4364403180660834001807d026e016c25e90ac8037004403a805701a207e41e6843500ba0aec049803100b2006c10680d103f20ec4034805d086a0f34008807500ae024c04180c1088a20f411580e5019a089c10782df1ec64244255838080b301740688435079a07e403a80570576024c116814d1eae02b4041801f06760162049c139091e506410180a880630f3400880c101a207e41168031029a0ec40808093063d01a6003944d1c6e32ea018c0e5086a01740498069079a083404182830022111405082a1014632ec05b809d0b2606f405280310566) (q (ReplayFast.packedGroup 6 0x267c02b89ab00322682001c09f00020014001833b0046251a001c525013e004400181910002003c00289df137e00644e440038002005404f80030012001c33a809b004608d2004c0030002027c4eb809b002e0b1400640038002001404f833b004614944a340018012001400a800b0262000c05680130002293462240018006002c0048013000a005409880ad013e246c236800107ca00541d386070069004e00280ad0a4e30ea004c0030011002e0018011001606440094019802a181c9e3915308da1f7c00c81b28027000c0568076801700140568527187d0026056822d001e05440748085029a0022001c003002206442948023000a0cec2938ad28007005400180b906760cdc19880230016001caa091550ed60de415c8529154629f4558811b1521002e0028527159d000e00180a70026000c11680111f8a00cc0054017822a00440104015845a0054002809f0676008c0464015815a08b40028a31013e149c4984005802e001405680770026006c04f8014802f0014056809f045a005c00e80310026027c056822d1262004409d89ab149a268200ec0170022064200cc3e508ba000200bc005015a043404f85210036268a002c017000a027c19d8023003214844a740198a46001200bc005092a005a006c675001a276200bc09f002600560c480b90246000c7e24005800a0054360809b003608b41928007066e0cec011830c802b006c00a833b003d001600e80170032006c6559265000a007e0118ae2803b02e400c8017031200440358047079632aa00cc22d00d6006403583cb013e048c00b80ad003a007c65587e501362d0c15f814102263ec200fc06b002204b400f813b066e2f9a00fc01f00d604b4012833717d100961b6809f024601ac5268827066e055c03d8a9c803f0cdc5ed401d813e01ac00889cd13a204b404d813b0729006e1e5806a80330f2c192401780d60f2c00ac529013e0cec0118948801b027c99889c4800f04c42f2400180d60044012804300920134000809f000e3b7466d80151d3e038401c8ea100960e6c02f80cf23f603ec92b80870032019476888c1050e003200ac011009a001c021808f01e6004466d809f0092012c1cd805f019e00f401591fa801b169402a81e8800f020c000804d004a01ac00881c700f601d407280eb000e43ec7be8f2d0b32013c04082ad0ef61e0438e87450196075c141925b114d001e008804d038e057c003900302ca00347dc4007809a0044003805b02ca00547d44007804a1664003804d0002004403581c701ca057c03d81650462005c7a28f93009e0ab43bc876323661eaca3d87af03d64e7c8034017804a1664003804d0002004403581c701ca057c03d81650462005479e804f01023f7c1568fa50ef61df43b190530e3a1d843d580170192032c8a484ab0e3e19da00ac011009a00340e34007809a00440e380eb02be3c4c0b2800d1e190006026800700b600441cd8001005a009407280eb002a057c029806b00220c048418f7d1e5a01642d280810f990056026800700b6000401680430096009403580111e8a3f8c02784610b4a1cfc80287430ec60acc25482cf0db6011495d4007800200b4021804b009a0094003800d00d601d400880152152420c7db85a500aa08b407280eb1efa3cb439f82870102009c3a185730ec603d4a3f82b2802b01ac00881651f523e942d28055045a039479e84610e7e3eec3a18763056612a4255814d002e1b6c18c828f25750036116806b00f201d4929809f007e0032003c001005a010c025804d004a01ac00881c71da201543508ef500360c0c02c4001809a010c0358011000e0194000807b00be08b404f91910636035a000c00700ca00042d6804d008601ac00894390412414c11680152a7e10dc02f4015809a010c008814725e604fc04f80151de205941a18eaa802b01bc0354007800200b4026806b00220e6c03d80750f7650e4017800700220e6c072835a800f01ac008804d073601ec02d802d0086012c350801e8003013400a805b000e01ac00881c700ea01ec2dd802d013e02b4075801f23fa00a400e81a10002142c0314029809a016c008806b038e01ec65d81eb005a0bb4130867514de14a419b830c803f135c167801d94f20afc55b40158022013403581c700f6001c65d81eb00ea00b40129053045a027c07280eb01ae0054412814d01ea0bfc00e816521f6461c2cc85770075007603580111f6e3ee47de8f3d1e1a16642bb91490956013c04080290aad00560358011009a071c03d905300ea001c116809f01ae03ac0728cbb005a00940a392f30152123c0fc80730fd649b492d82210aa5001e04f825d00d6004402681c700f616ec016800703d6005400f90530c06007422280b7079608847dc8f0d01ca15dc3b98f3c803b013400881c7006e03ac00e40378022026c02681c70086012c024822d028e209408180cf01d610ca00fc04d000e005404f806b0022071c03d85bb005a007c1e583d1013601ac03a807b01ca03ac3e4827b01b207642238040803f004409182211f6e057c7c9401580d600440e3807500f616ec1c284ef059a3e647ce82f511b602dc1e28276800f026c04f806b002201340e3807b005a010c024828b000e135c1678ae90a52252a003c04d002201ac2dd8591045a071c03d8043009201d42cd85b30516) (ReplayFast.packedGroup 0 0x2001404f80ad0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37635 : (runProg 6 (evenMask 217) (s37635,get4 s37635 0) p37635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h46 h56 h64 h72 h76 h80 h88 h98 h103 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4151,Z7370,(R u1 Z3 1)⟩,⟨Z982,Z5220,Z982,Z982⟩,⟨(R (R Z1817 u97 97) u103 103),Z5658,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2784 u120 120),(R Z6464 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4379,(R Z7604 u64 64),(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),Z5327,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u72 Z2071 72),(R Z5791 u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z3029 124),(R Z6672 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4615,Z7800,(R u65 Z446 65)⟩,⟨(R u28 Z1368 28),Z5431,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R Z2290 u76 76),Z6040,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3320,Z6869,Z3320,Z3320⟩⟩,⟨⟨Z724,Z5116,Z724,Z724⟩,⟨(R u93 Z1529 93),Z5545,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),(R Z6232 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3651,Z7148,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4206,Z7393,(R u1 Z36 1)⟩,⟨Z999,Z5248,Z999,Z999⟩,⟨Z1849,Z5688,Z1849,Z1849⟩,⟨(R u56 Z2843 56),Z6572,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u72 Z275 72),Z4443,(R Z7656 u88 88),(R u72 Z275 72)⟩,⟨Z1192,Z5347,Z1192,Z1192⟩,⟨(R u98 Z2177 98),(R Z5826 u103 103),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u124 Z3083 124),Z6740,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4702,Z7825,(R Z507 u76 76)⟩,⟨(R Z1409 u92 92),Z5457,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u46 (R u45 Z2335 45) 46),Z6092,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3434,(R Z6958 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5140 u103 103),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1566 29),Z5579,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2589 49),Z6276,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3765,Z7209,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z88,Z4266,(R Z7510 u88 88),Z88⟩,⟨(R (R Z1037 u88 88) u92 92),Z5272,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1917 109),Z5720,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2927 113),Z6604,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z298,Z4507,(R Z7673 u88 88),Z298⟩,⟨(R u56 Z1219 56),Z5375,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2224,Z5962,Z2224,Z2224⟩,⟨Z3158,Z6793,Z3158,Z3158⟩⟩,⟨⟨Z555,Z5075,Z555,Z555⟩,⟨(R u29 Z1473 29),(R Z5483 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u80 Z2471 80),Z6140,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3503,Z7055,Z3503,Z3503⟩⟩,⟨⟨Z907,Z5164,Z907,Z907⟩,⟨(R (R Z1630 u16 16) u64 64),Z5607,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u56 Z2640 56),Z6376,(R u56 Z2640 56),(R u56 Z2640 56)⟩,⟨Z3850,Z7272,Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4331,Z7553,(R u65 Z126 65)⟩,⟨Z1107,Z5302,Z1107,Z1107⟩,⟨Z1996,Z5746,Z1996,Z1996⟩,⟨(R u124 Z2985 124),Z6636,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4555,(R Z7775 u64 64),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u28 Z1321 28),Z5398,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2247,Z6006,Z2247,Z2247⟩,⟨Z3260,(R Z6823 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5095,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1497 93),Z5521,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),Z6184,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3593,Z7100,Z3593,Z3593⟩⟩,⟨⟨Z953,Z5193,Z953,Z953⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5631 u103 103),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2734,Z6420,Z2734,Z2734⟩,⟨Z3885,(R Z7320 u88 88),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4167,Z7375,(R u65 Z19 65)⟩,⟨Z986,(R Z5227 u103 103),Z986,Z986⟩,⟨Z1825,Z5667,Z1825,Z1825⟩,⟨(R u56 Z2796 56),(R Z6472 u88 88),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4402,(R Z7611 u64 64),(R u65 Z232 65)⟩,⟨Z1155,Z5331,Z1155,Z1155⟩,⟨(R u109 Z2115 109),Z5797,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3033 124),Z6682,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4627 u103 103),Z7804,(R u12 Z460 12)⟩,⟨Z1376,(R Z5435 u103 103),Z1376,Z1376⟩,⟨(R u109 Z2321 109),(R Z6054 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3335,(R Z6877 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z5120,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u93 Z1533 93),Z5552,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6244,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3689,(R Z7162 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4215,Z7493,(R u1 Z41 1)⟩,⟨(R u28 Z1003 28),Z5253,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1853,Z5696,Z1853,Z1853⟩,⟨(R u56 Z2850 56),Z6580,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z282,Z4462,(R Z7660 u88 88),Z282⟩,⟨(R Z1197 u88 88),Z5354,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2189,Z5838,Z2189,Z2189⟩,⟨(R u124 Z3090 124),Z6755,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z512,Z5057,Z7833,Z512⟩,⟨(R u28 Z1414 28),Z5463,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u46 (R u45 Z2339 45) 46),(R Z6100 u64 64),(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3463,Z7001,Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5146,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5589,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2603 113),Z6286,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3797,(R Z7230 u88 88),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4279,Z7533,(R u1 Z92 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5279,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u98 Z1951 98),(R Z5726 u103 103),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2946,Z6612,Z2946,Z2946⟩⟩,⟨⟨(R Z322 u8 8),Z4515,(R Z7679 u88 88),(R Z322 u8 8)⟩,⟨(R u29 Z1267 29),Z5381,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2232,Z5974,Z2232,Z2232⟩,⟨Z3206,Z6800,Z3206,Z3206⟩⟩,⟨⟨(R Z559 u76 76),Z5081,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1485 93),Z5494,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2481 80),Z6150,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3528,(R Z7067 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z923,(R Z5170 u103 103),Z923,Z923⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5612,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2663 124),Z6384,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3857,Z7284,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4342,Z7559,(R u65 Z130 65)⟩,⟨Z1117,Z5313,Z1117,Z1117⟩,⟨(R Z2002 u47 47),(R Z5762 u103 103),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2989,Z6646,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4567,(R Z7781 u64 64),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1341,Z5406,Z1341,Z1341⟩,⟨(R u12 Z2257 12),Z6014,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3293,Z6849,Z3293,Z3293⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5101,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1501 29),Z5527,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),Z6202,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,(R Z7111 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z959,Z5199,Z959,Z959⟩,⟨Z1786,Z5637,Z1786,Z1786⟩,⟨(R u56 Z2749 56),Z6428,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z4127,(R Z7334 u88 88),Z4127,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4183,Z7379,(R u65 Z24 65)⟩,⟨(R u28 Z991 28),Z5237,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1835,Z5673,Z1835,Z1835⟩,⟨Z2831,(R Z6480 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z255,Z4426,Z7621,Z255⟩,⟨Z1165,Z5338,Z1165,Z1165⟩,⟨(R u109 Z2128 109),Z5805,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3041,Z6692,Z3041,Z3041⟩⟩,⟨⟨Z478,Z4651,(R Z7811 u64 64),Z478⟩,⟨Z1401,Z5441,Z1401,Z1401⟩,⟨(R u109 Z2325 109),Z6074,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,Z6923,Z3357,Z3357⟩⟩,⟨⟨Z768,Z5126,Z768,Z768⟩,⟨Z1552,(R Z5560 u103 103),Z1552,Z1552⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6260,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3729,(R Z7176 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4234,(R Z7500 u64 64),(R u65 Z64 65)⟩,⟨(R u28 Z1007 28),Z5259,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u98 Z1857 98),(R Z5709 u103 103),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u56 Z2859 56),Z6588,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u72 Z286 72),Z4470,(R Z7664 u88 88),(R u72 Z286 72)⟩,⟨Z1202,Z5361,Z1202,Z1202⟩,⟨Z2209,Z5846,Z2209,Z2209⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z6763 u64 64),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u12 Z519 12),Z5062,Z7844,(R u12 Z519 12)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5467,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2420 109),Z6116,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3488,(R Z7015 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5152,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5596,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2613 113),Z6350,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3823,(R (R Z7237 u64 64) u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4295,Z7541,(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R Z5286 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1962 98),Z5732,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R Z2972 u60 60),Z6620,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u72 Z329 72),Z4526,(R (R Z7684 u64 64) u88 88),(R u72 Z329 72)⟩,⟨(R u93 Z1292 93),Z5385,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2236,(R Z5982 u88 88),Z2236,Z2236⟩,⟨Z3211,Z6810,Z3211,Z3211⟩⟩,⟨⟨(R Z563 u76 76),Z5087,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1489 93),Z5502,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2496 49),Z6164,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3540,Z7087,Z3540,Z3540⟩⟩,⟨⟨Z929,Z5176,Z929,Z929⟩,⟨(R u98 Z1752 98),Z5618,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2677 u120 120),Z6392,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3873,(R Z7291 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4350,(R Z7571 u88 88),(R Z164 u8 8)⟩,⟨Z1138,Z5317,Z1138,Z1138⟩,⟨(R u56 Z2036 56),Z5769,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2997,Z6654,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4583,(R Z7786 u64 64),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1353,Z5417,Z1353,Z1353⟩,⟨Z2270,Z6022,Z2270,Z2270⟩,⟨Z3300,Z6856,Z3300,Z3300⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5105,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5534 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,Z6210,Z2522,Z2522⟩,⟨Z3618,(R Z7116 u88 88),Z3618,Z3618⟩⟩,⟨⟨Z968,Z5210,Z968,Z968⟩,⟨Z1791,Z5645,Z1791,Z1791⟩,⟨Z2770,Z6436,Z2770,Z2770⟩,⟨Z4138,(R Z7339 u88 88),Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4194,(R Z7387 u64 64),(R u65 Z29 65)⟩,⟨Z995,Z5242,Z995,Z995⟩,⟨(R u98 Z1845 98),Z5679,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6488 u88 88),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z267,Z4435,(R Z7652 u88 88),Z267⟩,⟨Z1174,Z5342,Z1174,Z1174⟩,⟨(R u98 Z2164 98),(R Z5817 u103 103),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3051,Z6704,Z3051,Z3051⟩⟩,⟨⟨Z502,Z4671,Z7819,Z502⟩,⟨Z1405,Z5447,Z1405,Z1405⟩,⟨(R u46 (R u45 Z2331 45) 46),Z6082,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3375,Z6950,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z807 80),Z5133,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1556 29),Z5570,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2578 49),Z6268,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3761,Z7202,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4254,(R Z7506 u88 88),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1019,Z5263,Z1019,Z1019⟩,⟨Z1864,Z5716,Z1864,Z1864⟩,⟨(R (R u56 Z2865 56) u64 64),Z6596,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z290,Z4486,(R Z7668 u88 88),Z290⟩,⟨(R u56 Z1210 56),Z5368,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2217,Z5868,Z2217,Z2217⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6771,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z531,Z5068,(R Z7851 u64 64),Z531⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5474,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨Z2435,(R Z6124 u88 88),Z2435,Z2435⟩,⟨Z3495,Z7029,Z3495,Z3495⟩⟩,⟨⟨Z894,Z5158,Z894,Z894⟩,⟨(R u93 Z1594 93),(R Z5600 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2617 113),Z6366,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3842,Z7266,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4318,(R Z7545 u64 64),(R u65 Z116 65)⟩,⟨(R u93 Z1088 93),Z5296,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1974 u110 110),Z5738,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2978,(R Z6628 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z340,Z4535,Z7771,Z340⟩,⟨Z1307,(R Z5391 u103 103),Z1307,Z1307⟩,⟨Z2240,Z5998,Z2240,Z2240⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6817 u64 64),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u12 Z569 12),Z5091,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1493 93),Z5514,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),Z6172,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3581,Z7093,Z3581,Z3581⟩⟩,⟨⟨Z933,Z5182,Z933,Z933⟩,⟨(R u98 Z1757 98),Z5624,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2714 113),(R Z6404 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3881,Z7312,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4366,(R Z7576 u88 88),(R u72 Z180 72)⟩,⟨(R Z1143 u88 88),Z5321,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u56 Z2047 56),Z5781,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3021 u60 60),Z6662,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z429 u13 13) u41 41),Z4595,(R Z7795 u64 64),(R (R Z429 u13 13) u41 41)⟩,⟨(R Z1357 u92 92),Z5424,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u124 Z2276 124),Z6030,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3314 u120 120),Z6863,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u80 Z708 80),Z5109,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1509 29),Z5540,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2527 49),Z6222,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3644,Z7139,Z3644,Z3644⟩⟩,⟨⟨Z972,(R Z5214 u103 103),Z972,Z972⟩,⟨(R (R Z1812 u97 97) u103 103),Z5654,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2780,(R Z6448 u64 64),Z2780,Z2780⟩,⟨Z4146,Z7362,Z4146,Z4146⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4155,Z7371,(R u1 Z4 1)⟩,⟨Z983,Z5221,Z983,Z983⟩,⟨Z1818,Z5661,Z1818,Z1818⟩,⟨(R Z2786 u120 120),(R Z6466 u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4381,Z7605,(R u65 Z221 65)⟩,⟨Z1148,Z5328,Z1148,Z1148⟩,⟨(R u72 Z2074 72),(R Z5794 u103 103),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z3030 124),Z6676,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4619,Z7801,(R u65 Z447 65)⟩,⟨(R u28 Z1369 28),Z5432,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2318 109),Z6046,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3325,Z6870,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z5117,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1530 93),Z5546,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6238,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3680,Z7152,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4207,(R Z7394 u64 64),(R u1 Z37 1)⟩,⟨(R u28 Z1000 28),Z5249,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1850,Z5691,Z1850,Z1850⟩,⟨(R u56 Z2844 56),Z6574,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u72 Z276 72),Z4447,(R Z7657 u88 88),(R u72 Z276 72)⟩,⟨Z1193,Z5350,Z1193,Z1193⟩,⟨Z2178,(R Z5827 u103 103),Z2178,Z2178⟩,⟨(R u124 Z3084 124),Z6748,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z508 u76 76),Z4703,(R Z7826 u64 64),(R Z508 u76 76)⟩,⟨(R Z1410 u92 92),Z5458,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6094,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3451,(R Z6974 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u80 Z819 80),Z5141,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1567 29),Z5580,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2590 49),Z6278,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3773,Z7210,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4270,(R (R Z7511 u64 64) u88 88),(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),Z5275,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5723,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2928 113),Z6606,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z300,Z4510,(R Z7674 u88 88),Z300⟩,⟨Z1254,Z5376,Z1254,Z1254⟩,⟨Z2225,Z5964,Z2225,Z2225⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6794 u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z556,Z5077,Z556,Z556⟩,⟨(R u29 Z1477 29),Z5488,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2478,Z6142,Z2478,Z2478⟩,⟨Z3505,(R Z7056 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z920,(R Z5165 u103 103),Z920,Z920⟩,⟨(R u80 Z1642 80),(R Z5609 u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u56 Z2647 56),Z6378,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3852,Z7274,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4334,Z7554,(R u65 Z127 65)⟩,⟨Z1108,Z5305,Z1108,Z1108⟩,⟨(R (R Z1998 u37 37) u47 47),Z5752,(R (R Z1998 u37 37) u47 47),(R (R Z1998 u37 37) u47 47)⟩,⟨(R u124 Z2986 124),Z6638,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4558 u103 103),Z7776,(R u72 Z383 72)⟩,⟨(R u28 Z1322 28),Z5401,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u12 Z2249 12),Z6008,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3261,(R Z6824 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R u12 Z580 12),Z5096,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1498 93),Z5522,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),(R Z6186 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3594,Z7101,Z3594,Z3594⟩⟩,⟨⟨Z954,Z5194,Z954,Z954⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5632,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2743,Z6422,Z2743,Z2743⟩,⟨Z3886,Z7324,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4170,(R Z7376 u64 64),(R u65 Z20 65)⟩,⟨Z988,Z5230,Z988,Z988⟩,⟨Z1826,Z5670,Z1826,Z1826⟩,⟨(R u56 Z2797 56),(R Z6474 u88 88),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4403,Z7612,(R u65 Z233 65)⟩,⟨Z1156,(R Z5332 u103 103),Z1156,Z1156⟩,⟨(R u109 Z2116 109),Z5800,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3034 124),Z6684,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4630 u103 103),(R Z7807 u64 64),(R u12 Z471 12)⟩,⟨Z1380,Z5436,Z1380,Z1380⟩,⟨(R u109 Z2322 109),(R Z6056 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R Z6880 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z755 80),Z5121,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1534 93),Z5557,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2555 113),(R Z6246 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3719,Z7165,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4219,Z7494,(R u1 Z43 1)⟩,⟨(R u28 Z1004 28),Z5256,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1854,Z5700,Z1854,Z1854⟩,⟨(R u56 Z2852 56),Z6582,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z283,Z4463,(R Z7661 u88 88),Z283⟩,⟨(R Z1198 u88 88),Z5356,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2197,Z5841,Z2197,Z2197⟩,⟨(R u124 Z3092 124),Z6756,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u12 Z513 12),Z5058,Z7835,(R u12 Z513 12)⟩,⟨(R u28 Z1415 28),Z5464,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2409 109),Z6106,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3464,(R Z7008 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5147,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5590 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2604 113),Z6288,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3799,(R Z7231 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4282 u103 103),(R Z7538 u64 64),(R u1 Z99 1)⟩,⟨Z1042,Z5283,Z1042,Z1042⟩,⟨(R u98 Z1956 98),(R Z5727 u103 103),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2953,Z6614,Z2953,Z2953⟩⟩,⟨⟨(R Z323 u8 8),Z4518,(R Z7680 u88 88),(R Z323 u8 8)⟩,⟨(R u93 Z1281 93),(R Z5382 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2233,Z5976,Z2233,Z2233⟩,⟨(R Z3207 u110 110),Z6801,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z560 u76 76),Z5082,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1486 93),Z5497,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u110 110),Z6154,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3531,Z7082,Z3531,Z3531⟩⟩,⟨⟨Z924,(R Z5171 u103 103),Z924,Z924⟩,⟨(R u98 Z1749 98),Z5615,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u124 Z2668 124),Z6386,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3861,Z7285,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z139,Z4343,(R Z7563 u64 64),Z139⟩,⟨Z1119,Z5314,Z1119,Z1119⟩,⟨Z2030,(R Z5763 u103 103),Z2030,Z2030⟩,⟨Z2990,Z6648,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4570,Z7782,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1342,Z5407,Z1342,Z1342⟩,⟨(R u12 Z2260 12),Z6016,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3294,Z6850,Z3294,Z3294⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5102,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),Z5530,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),Z6204,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3614,(R Z7112 u88 88),Z3614,Z3614⟩⟩,⟨⟨Z960,Z5202,Z960,Z960⟩,⟨Z1787,Z5638,Z1787,Z1787⟩,⟨(R u56 Z2750 56),Z6430,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z4130,(R Z7335 u88 88),Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4186,(R Z7382 u64 64),(R u65 Z25 65)⟩,⟨Z992,Z5238,Z992,Z992⟩,⟨Z1836,Z5674,Z1836,Z1836⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6482 u88 88),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z256,Z4429,(R Z7622 u64 64),Z256⟩,⟨Z1167,Z5339,Z1167,Z1167⟩,⟨(R Z2133 u97 97),Z5809,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3042,Z6694,Z3042,Z3042⟩⟩,⟨⟨Z491,Z4654,(R Z7814 u64 64),Z491⟩,⟨Z1402,Z5442,Z1402,Z1402⟩,⟨(R u109 Z2326 109),Z6076,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3359,Z6924,Z3359,Z3359⟩⟩,⟨⟨Z776,Z5127,Z776,Z776⟩,⟨Z1553,(R Z5561 u103 103),Z1553,Z1553⟩,⟨Z2575,Z6262,Z2575,Z2575⟩,⟨Z3756,Z7180,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4235,(R Z7503 u88 88),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1008,(R Z5260 u103 103),Z1008,Z1008⟩,⟨(R u98 Z1858 98),Z5710,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6590,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u72 Z287 72),Z4471,(R Z7665 u88 88),(R u72 Z287 72)⟩,⟨Z1203,Z5363,Z1203,Z1203⟩,⟨(R (R Z2211 u41 41) u47 47),Z5852,(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z6765,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u12 Z522 12),Z5063,(R Z7845 u64 64),(R u12 Z522 12)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5471,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2421 109),Z6118,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3489,Z7017,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5155,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),Z5597,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2614 113),Z6352,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3826,Z7257,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4306,Z7542,(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R Z5287 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1963 98),Z5733,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u124 Z2973 124),Z6622,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u72 Z331 72),Z4527,(R (R Z7687 u64 64) u88 88),(R u72 Z331 72)⟩,⟨(R u93 Z1293 93),Z5388,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2237,(R Z5984 u88 88),Z2237,Z2237⟩,⟨(R (R Z3233 u61 61) u64 64),Z6811,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z564,Z5088,Z564,Z564⟩,⟨(R u93 Z1490 93),Z5510,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),(R Z6166 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3542,Z7088,Z3542,Z3542⟩⟩,⟨⟨Z930,Z5177,Z930,Z930⟩,⟨(R u98 Z1753 98),Z5619,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R Z2705 u37 37) u61 61),Z6396,(R (R Z2705 u37 37) u61 61),(R (R Z2705 u37 37) u61 61)⟩,⟨Z3874,Z7307,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4351,(R Z7572 u88 88),(R u72 Z173 72)⟩,⟨Z1139,Z5318,Z1139,Z1139⟩,⟨(R u56 Z2038 56),Z5773,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2999,Z6656,Z2999,Z2999⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4586,Z7789,(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1354 u92 92),Z5418,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u124 Z2271 124),Z6024,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3302 124),Z6857,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z671,Z5106,Z671,Z671⟩,⟨(R u29 Z1506 29),Z5535,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2523 49),Z6212,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3619,(R (R Z7117 u64 64) u88 88),Z3619,Z3619⟩⟩,⟨⟨Z969,Z5211,Z969,Z969⟩,⟨Z1799,Z5646,Z1799,Z1799⟩,⟨Z2777,Z6440,Z2777,Z2777⟩,⟨Z4139,(R Z7340 u88 88),Z4139,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4195,Z7388,(R u65 Z31 65)⟩,⟨Z996,Z5245,Z996,Z996⟩,⟨(R u98 Z1846 98),(R Z5680 u103 103),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6490 u64 64) u88 88),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4438 u103 103),(R Z7653 u88 88),(R Z268 u8 8)⟩,⟨Z1186,Z5343,Z1186,Z1186⟩,⟨(R u98 Z2170 98),(R Z5818 u103 103),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u124 Z3079 124),(R Z6708 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z503,Z4675,Z7821,Z503⟩,⟨Z1406,Z5448,Z1406,Z1406⟩,⟨(R u46 (R u45 Z2332 45) 46),Z6084,(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3382,Z6951,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5136,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1557 29),Z5571,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2579 49),Z6270,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3762,(R Z7203 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4258,(R Z7507 u88 88),(R u65 Z69 65)⟩,⟨Z1025,Z5266,Z1025,Z1025⟩,⟨Z1869,(R Z5717 u103 103),Z1869,Z1869⟩,⟨Z2893,(R Z6598 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z291,Z4494,(R Z7669 u88 88),Z291⟩,⟨Z1212,Z5371,Z1212,Z1212⟩,⟨Z2218,Z5954,Z2218,Z2218⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6772,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z550,Z5071,Z550,Z550⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5476,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6134,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3498,Z7039,Z3498,Z3498⟩⟩,⟨⟨Z904,Z5159,Z904,Z904⟩,⟨(R u93 Z1595 93),Z5601,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2626,Z6368,Z2626,Z2626⟩,⟨Z3843,Z7268,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4322,Z7546,(R u65 Z117 65)⟩,⟨Z1091,Z5297,Z1091,Z1091⟩,⟨Z1983,Z5741,Z1983,Z1983⟩,⟨Z2979,Z6630,Z2979,Z2979⟩⟩,⟨⟨Z343,Z4546,Z7772,Z343⟩,⟨(R u28 Z1309 28),(R Z5392 u103 103),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2241,Z6000,Z2241,Z2241⟩,⟨Z3242,(R Z6820 u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5092,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1494 93),Z5516,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),Z6178,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3582,(R Z7094 u64 64),Z3582,Z3582⟩⟩,⟨⟨Z934,Z5185,Z934,Z934⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5625 u103 103),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2719 113),Z6414,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3882,Z7313,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4370,(R (R Z7577 u64 64) u88 88),(R u72 Z186 72)⟩,⟨(R Z1144 u88 88),Z5322,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2052 u8 8),Z5782,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z3023 u60 60),Z6664,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4599,Z7797,(R u65 Z434 65)⟩,⟨Z1358,Z5425,Z1358,Z1358⟩,⟨(R u124 Z2280 124),Z6034,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3317,Z6864,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z709 80),Z5110,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1510 29),Z5541,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2529 49),Z6224,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3645,(R Z7144 u64 64),Z3645,Z3645⟩⟩,⟨⟨Z979,Z5215,Z979,Z979⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5655 u103 103),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2781 u120 120),(R Z6458 u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z4147,Z7363,Z4147,Z4147⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4159 u103 103),Z7373,(R u1 Z8 1)⟩,⟨Z984,Z5224,Z984,Z984⟩,⟨Z1823,Z5662,Z1823,Z1823⟩,⟨Z2787,(R Z6468 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),Z4387,Z7606,(R u65 Z226 65)⟩,⟨Z1151,Z5329,Z1151,Z1151⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5795 u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3031 124),Z6678,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z455,(R Z4623 u103 103),(R Z7802 u64 64),Z455⟩,⟨(R u28 Z1370 28),Z5433,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2319 109),Z6048,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3327,(R Z6873 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5118,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1531 93),Z5549,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),Z6240,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3684,Z7154,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4211,(R Z7489 u88 88),(R u1 Z38 1)⟩,⟨Z1001,(R Z5250 u103 103),Z1001,Z1001⟩,⟨Z1851,Z5692,Z1851,Z1851⟩,⟨(R u56 Z2846 56),Z6576,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u72 Z277 72),Z4450,(R Z7658 u88 88),(R u72 Z277 72)⟩,⟨(R Z1195 u88 88),Z5352,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u98 Z2182 98),(R Z5830 u103 103),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u124 Z3086 124),Z6750,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4707,(R Z7829 u64 64),(R Z509 u76 76)⟩,⟨(R Z1411 u92 92),Z5459,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u46 (R u45 Z2337 45) 46),Z6096,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3460,(R Z6975 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5142,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1568 29),Z5587,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2591 49),Z6280,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3793,Z7219,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4274,Z7531,(R u1 Z90 1)⟩,⟨(R Z1039 u92 92),(R Z5277 u103 103),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1924,Z5724,Z1924,Z1924⟩,⟨(R u113 Z2933 113),Z6608,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z320,Z4511,(R (R Z7677 u64 64) u88 88),Z320⟩,⟨(R u29 Z1255 29),Z5377,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2229,Z5966,Z2229,Z2229⟩,⟨Z3195,Z6798,Z3195,Z3195⟩⟩,⟨⟨Z557,Z5078,Z557,Z557⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5489,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u80 Z2479 80),Z6146,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3506,Z7060,Z3506,Z3506⟩⟩,⟨⟨Z921,(R Z5166 u103 103),Z921,Z921⟩,⟨(R u80 Z1648 80),Z5610,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2652 u60 60),Z6380,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3854,(R Z7277 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4335,Z7555,(R u65 Z128 65)⟩,⟨Z1111,Z5306,Z1111,Z1111⟩,⟨(R (R Z1999 u37 37) u47 47),Z5759,(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨(R u124 Z2987 124),Z6640,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4559 u103 103),Z7777,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u28 Z1323 28),Z5402,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u12 Z2251 12),Z6010,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3263,(R (R Z6828 u64 64) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5097,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1499 93),(R Z5524 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),Z6198,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3595,(R Z7106 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z957,Z5197,Z957,Z957⟩,⟨Z1765,Z5633,Z1765,Z1765⟩,⟨(R u56 Z2746 56),Z6424,(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z4123,Z7328,Z4123,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4171,Z7377,(R u65 Z21 65)⟩,⟨Z989,Z5234,Z989,Z989⟩,⟨Z1827,Z5671,Z1827,Z1827⟩,⟨Z2807,(R Z6476 u88 88),Z2807,Z2807⟩⟩,⟨⟨Z244,Z4415,Z7614,Z244⟩,⟨Z1158,Z5334,Z1158,Z1158⟩,⟨(R u109 Z2121 109),Z5801,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3035 124),(R Z6686 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4631 u103 103),Z7808,(R u12 Z472 12)⟩,⟨Z1386,Z5437,Z1386,Z1386⟩,⟨(R u109 Z2323 109),Z6066,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,Z6909,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z756 80),Z5122,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1535 93),Z5558,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6248 u88 88),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3722,(R Z7169 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4223 u103 103),Z7495,(R u65 Z62 65)⟩,⟨Z1005,Z5257,Z1005,Z1005⟩,⟨(R u98 Z1855 98),Z5701,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u56 Z2853 56),Z6584,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u72 Z284 72),Z4466,(R Z7662 u88 88),(R u72 Z284 72)⟩,⟨(R Z1199 u88 88),Z5357,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2198,Z5842,Z2198,Z2198⟩,⟨(R u124 Z3095 124),Z6757,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u12 Z515 12),Z5059,(R Z7836 u64 64),(R u12 Z515 12)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5465 u103 103),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2411 109),Z6108,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3465,Z7009,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5149 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1582 93),Z5592,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2605 113),(R Z6290 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3800,(R Z7234 u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4290,Z7539,(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),Z5284,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 Z1957 98),(R Z5730 u103 103),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2969 u60 60),Z6616,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z325 u8 8),Z4519,(R (R Z7681 u64 64) u88 88),(R Z325 u8 8)⟩,⟨(R u93 Z1286 93),Z5383,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2234,Z5978,Z2234,Z2234⟩,⟨(R Z3208 u110 110),(R Z6805 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z561 u76 76),Z5083,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1487 93),Z5498,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),Z6156,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3536,(R Z7083 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z926,Z5172,Z926,Z926⟩,⟨(R u98 Z1750 98),Z5616,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u124 Z2669 124),Z6388,(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3866,(R Z7286 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z141,Z4346,(R Z7569 u88 88),Z141⟩,⟨Z1127,Z5315,Z1127,Z1127⟩,⟨(R u56 Z2033 56),(R Z5766 u103 103),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2991,(R Z6650 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u72 Z392 72),Z4571,Z7783,(R u72 Z392 72)⟩,⟨Z1350,Z5410,Z1350,Z1350⟩,⟨(R Z2263 u60 60),Z6018,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3296 124),Z6851,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5103,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),Z5532,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2519 113),Z6206,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3615,(R Z7113 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z962,Z5203,Z962,Z962⟩,⟨Z1788,Z5641,Z1788,Z1788⟩,⟨Z2768,Z6432,Z2768,Z2768⟩,⟨Z4131,(R Z7336 u88 88),Z4131,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4187,Z7384,(R u65 Z26 65)⟩,⟨Z993,(R Z5239 u103 103),Z993,Z993⟩,⟨Z1837,Z5675,Z1837,Z1837⟩,⟨(R Z2835 u120 120),(R Z6484 u88 88),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z264,Z4430,Z7625,Z264⟩,⟨Z1170,Z5340,Z1170,Z1170⟩,⟨Z2136,Z5810,Z2136,Z2136⟩,⟨Z3044,Z6696,Z3044,Z3044⟩⟩,⟨⟨Z492,Z4655,(R Z7816 u64 64),Z492⟩,⟨Z1403,Z5443,Z1403,Z1403⟩,⟨(R (R u109 Z2328 109) u110 110),Z6078,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3372,Z6925,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5128,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1554 29),(R Z5564 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2576 49),Z6264,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3758,Z7181,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4247,(R Z7504 u88 88),(R u65 Z66 65)⟩,⟨(R u28 Z1009 28),Z5261,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u98 Z1859 98),Z5712,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R u56 Z2862 56) u64 64),Z6592,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u72 Z288 72),Z4474,(R (R Z7666 u64 64) u88 88),(R u72 Z288 72)⟩,⟨(R u56 Z1205 56),Z5366,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R Z2212 u41 41) u47 47),Z5855,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z6767 u88 88),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z524,Z5064,Z7846,Z524⟩,⟨(R u28 Z1424 28),Z5472,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2424 109),Z6120,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3491,(R Z7021 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5156,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),Z5598,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2615 113),(R Z6354 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3829,(R Z7264 u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4310,Z7543,(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R Z5291 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,Z5736,Z1966,Z1966⟩,⟨(R u124 Z2975 124),Z6624,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4531,Z7769,(R u72 Z332 72)⟩,⟨(R u93 Z1299 93),Z5389,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2238,Z5994,Z2238,Z2238⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6812,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),Z5089,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1491 93),Z5512,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2498 49),(R Z6168 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3543,Z7089,Z3543,Z3543⟩⟩,⟨⟨Z931,Z5178,Z931,Z931⟩,⟨(R u98 Z1755 98),Z5620,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2708 113),(R Z6400 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3875,(R Z7308 u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4362,(R Z7573 u88 88),(R u72 Z174 72)⟩,⟨Z1140,(R Z5319 u103 103),Z1140,Z1140⟩,⟨(R u56 Z2042 56),Z5774,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3018,Z6658,Z3018,Z3018⟩⟩,⟨⟨Z406,Z4587,(R Z7790 u64 64),Z406⟩,⟨(R Z1355 u92 92),Z5421,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2273,(R Z6026 u64 64),Z2273,Z2273⟩,⟨(R u124 Z3303 124),Z6861,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z688,(R Z5107 u103 103),Z688,Z688⟩,⟨(R u29 Z1507 29),Z5536,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2524 49),Z6214,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3620,Z7137,Z3620,Z3620⟩⟩,⟨⟨Z970,Z5212,Z970,Z970⟩,⟨Z1800,Z5652,Z1800,Z1800⟩,⟨Z2778,Z6442,Z2778,Z2778⟩,⟨Z4142,(R Z7341 u88 88),Z4142,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4202,Z7390,(R (R u65 Z34 65) u97 97)⟩,⟨(R u28 Z997 28),Z5246,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u98 Z1847 98),(R Z5681 u103 103),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2839 u103 103),(R (R Z6492 u64 64) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4439 u103 103),(R Z7654 u88 88),(R Z269 u8 8)⟩,⟨Z1187,Z5345,Z1187,Z1187⟩,⟨(R u98 Z2171 98),(R Z5821 u103 103),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u124 Z3080 124),(R Z6712 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z504,Z4687,(R Z7822 u64 64),Z504⟩,⟨(R Z1407 u92 92),Z5449,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6086,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3385,Z6952,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5138,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1564 29),Z5572,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2587 49),Z6272,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3763,Z7206,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4262,(R Z7508 u88 88),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1031,Z5267,Z1031,Z1031⟩,⟨(R u109 Z1905 109),Z5718,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2895 49),(R Z6600 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z292,Z4495,(R Z7671 u88 88),Z292⟩,⟨(R u56 Z1214 56),Z5372,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2220,Z5956,Z2220,Z2220⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6774,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z551,Z5072,Z551,Z551⟩,⟨(R (R u28 Z1435 28) u60 60),(R Z5481 u103 103),(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨Z2469,Z6136,Z2469,Z2469⟩,⟨Z3500,Z7045,Z3500,Z3500⟩⟩,⟨⟨Z905,Z5160,Z905,Z905⟩,⟨Z1604,Z5603,Z1604,Z1604⟩,⟨Z2628,Z6372,Z2628,Z2628⟩,⟨Z3847,Z7270,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4326,Z7547,(R u65 Z118 65)⟩,⟨Z1095,Z5298,Z1095,Z1095⟩,⟨Z1984,Z5742,Z1984,Z1984⟩,⟨(R u124 Z2983 124),Z6632,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4547,Z7773,(R Z352 u103 103)⟩,⟨(R u28 Z1311 28),(R Z5396 u103 103),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2242,Z6002,Z2242,Z2242⟩,⟨Z3258,(R Z6821 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u12 Z574 12),Z5093,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1495 93),Z5519,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),Z6180,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,(R Z7095 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z936,Z5186,Z936,Z936⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5627 u103 103),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2720 113),Z6416,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3883,Z7314,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4374,Z7597,(R Z191 u76 76)⟩,⟨(R Z1145 u88 88),Z5325,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2067,Z5788,Z2067,Z2067⟩,⟨(R u124 Z3026 124),Z6666,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4603,Z7798,(R u65 Z440 65)⟩,⟨(R Z1359 u92 92),Z5426,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u124 Z2282 124),Z6036,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3318,Z6865,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z711 80),Z5113,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1527 93),Z5542,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),Z6228,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3647,Z7145,Z3647,Z3647⟩⟩,⟨⟨Z980,Z5216,Z980,Z980⟩,⟨(R (R Z1814 u97 97) u103 103),Z5656,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2782 u120 120),(R Z6460 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z4149,Z7364,Z4149,Z4149⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4163,Z7374,(R u1 Z18 1)⟩,⟨Z985,Z5225,Z985,Z985⟩,⟨Z1824,(R Z5664 u103 103),Z1824,Z1824⟩,⟨(R u56 Z2795 56),(R Z6470 u88 88),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4390 u103 103),Z7608,(R u65 Z227 65)⟩,⟨Z1154,Z5330,Z1154,Z1154⟩,⟨(R u109 Z2110 109),Z5796,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3032 124),Z6680,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z459,(R Z4625 u103 103),Z7803,Z459⟩,⟨Z1375,Z5434,Z1375,Z1375⟩,⟨(R u109 Z2320 109),Z6050,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,Z6876,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z5119 u103 103),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1532 93),(R Z5551 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),Z6242,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3688,(R Z7157 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4213,Z7492,(R u1 Z40 1)⟩,⟨Z1002,Z5251,Z1002,Z1002⟩,⟨Z1852,Z5693,Z1852,Z1852⟩,⟨(R u56 Z2847 56),Z6578,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z281,Z4451,(R (R Z7659 u64 64) u88 88),Z281⟩,⟨(R Z1196 u88 88),Z5353,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2185 u110 110),(R Z5831 u103 103),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 Z3089 124),(R Z6752 u88 88),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4731,(R Z7831 u64 64),(R Z511 u76 76)⟩,⟨Z1412,Z5462,Z1412,Z1412⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z6098 u64 64),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3462,(R (R Z6981 u64 64) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5143,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1569 29),Z5588,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2602 113),Z6284,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3794,(R Z7229 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4278,Z7532,(R u1 Z91 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5278,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1940,(R Z5725 u103 103),Z1940,Z1940⟩,⟨Z2942,Z6610,Z2942,Z2942⟩⟩,⟨⟨(R Z321 u8 8),Z4514,(R Z7678 u88 88),(R Z321 u8 8)⟩,⟨(R u29 Z1266 29),Z5380,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2230,Z5968,Z2230,Z2230⟩,⟨(R Z3205 u110 110),Z6799,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z558,Z5079,Z558,Z558⟩,⟨(R u93 Z1484 93),Z5492,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2480 80),Z6148,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3527,Z7064,Z3527,Z3527⟩⟩,⟨⟨Z922,(R Z5167 u103 103),Z922,Z922⟩,⟨(R (R Z1654 u88 88) u92 92),Z5611,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u124 Z2662 124),Z6382,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3855,(R Z7282 u64 64),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4338 u103 103),(R Z7556 u64 64),(R u65 Z129 65)⟩,⟨Z1114,Z5312,Z1114,Z1114⟩,⟨(R (R Z2001 u37 37) u47 47),Z5760,(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨(R u124 Z2988 124),Z6644,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u72 Z386 72),Z4563,Z7778,(R u72 Z386 72)⟩,⟨Z1327,Z5403,Z1327,Z1327⟩,⟨(R u12 Z2255 12),Z6012,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u124 Z3291 124),Z6848,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5100,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1500,Z5526,Z1500,Z1500⟩,⟨(R u113 Z2514 113),Z6200,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3596,(R Z7110 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z958,Z5198,Z958,Z958⟩,⟨Z1770,Z5636,Z1770,Z1770⟩,⟨(R u56 Z2748 56),Z6426,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z4126,(R Z7331 u64 64),Z4126,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4182,Z7378,(R u65 Z22 65)⟩,⟨Z990,Z5236,Z990,Z990⟩,⟨Z1828,(R Z5672 u103 103),Z1828,Z1828⟩,⟨Z2828,(R Z6478 u88 88),Z2828,Z2828⟩⟩,⟨⟨Z247,Z4422,(R Z7617 u64 64),Z247⟩,⟨Z1160,Z5335,Z1160,Z1160⟩,⟨(R u109 Z2122 109),Z5802,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3038,(R Z6688 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z475 12),(R Z4643 u103 103),Z7810,(R u12 Z475 12)⟩,⟨Z1400,Z5438,Z1400,Z1400⟩,⟨(R u109 Z2324 109),Z6070,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,Z6918,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z757 80),Z5125,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1536 93),(R Z5559 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2557 113),Z6258,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3724,Z7175,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4227,Z7496,(R u65 Z63 65)⟩,⟨(R u28 Z1006 28),Z5258,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u98 Z1856 98),Z5708,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u56 Z2856 56),Z6586,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u72 Z285 72),Z4467,(R Z7663 u88 88),(R u72 Z285 72)⟩,⟨Z1200,Z5358,Z1200,Z1200⟩,⟨Z2199,Z5845,Z2199,Z2199⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6760,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u12 Z518 12),Z5060,(R Z7839 u64 64),(R u12 Z518 12)⟩,⟨(R u28 Z1418 28),Z5466,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2412 109),Z6114,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3467,Z7011,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5151,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),Z5593,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2612 113),(R Z6292 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3806,(R Z7235 u88 88),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4294,Z7540,(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R Z5285 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,(R Z5731 u103 103),Z1960,Z1960⟩,⟨(R Z2970 u60 60),Z6618,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4523 u103 103),(R Z7682 u88 88),(R u72 Z328 72)⟩,⟨(R u93 Z1287 93),Z5384,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,Z5980,Z2235,Z2235⟩,⟨(R Z3209 u110 110),(R Z6806 u88 88),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z562 u76 76),Z5086,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1488 93),Z5501,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2492 49),Z6162,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3538,Z7086,Z3538,Z3538⟩⟩,⟨⟨Z927,Z5173,Z927,Z927⟩,⟨(R u98 Z1751 98),(R Z5617 u103 103),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u124 Z2674 124),Z6390,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3868,(R Z7289 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4347,(R Z7570 u88 88),(R u12 Z161 12)⟩,⟨Z1128,Z5316,Z1128,Z1128⟩,⟨Z2035,(R Z5767 u103 103),Z2035,Z2035⟩,⟨Z2992,(R Z6652 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4582,Z7785,(R u80 (R u72 Z394 72) 80)⟩,⟨Z1351,Z5411,Z1351,Z1351⟩,⟨Z2269,Z6020,Z2269,Z2269⟩,⟨(R u124 Z3297 124),(R Z6855 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5104,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1504 29),Z5533,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6208,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3617,(R Z7114 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z967,Z5209,Z967,Z967⟩,⟨Z1789,Z5642,Z1789,Z1789⟩,⟨Z2769,Z6434,Z2769,Z2769⟩,⟨Z4135,(R Z7337 u88 88),Z4135,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4190,Z7386,(R u65 Z28 65)⟩,⟨(R u28 Z994 28),Z5240,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1838,Z5678,Z1838,Z1838⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6486 u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z265,Z4431,(R Z7629 u64 64),Z265⟩,⟨Z1172,Z5341,Z1172,Z1172⟩,⟨Z2152,Z5816,Z2152,Z2152⟩,⟨Z3045,(R Z6700 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z495,Z4667,Z7818,Z495⟩,⟨Z1404,Z5445,Z1404,Z1404⟩,⟨(R u46 (R u45 Z2330 45) 46),Z6080,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3373,(R Z6947 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z806 80),Z5129,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1555 29),Z5567,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2577 49),Z6266,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3760,(R Z7187 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4251,(R Z7505 u88 88),(R u65 Z67 65)⟩,⟨Z1018,Z5262,Z1018,Z1018⟩,⟨(R u98 Z1860 98),Z5715,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6594,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u72 Z289 72),Z4479,(R Z7667 u88 88),(R u72 Z289 72)⟩,⟨(R u56 Z1208 56),Z5367,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2215 u41 41) u47 47),Z5856,(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z6770,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z525,Z5066,(R Z7848 u64 64),Z525⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z5473 u103 103),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R Z2433 u103 103),(R Z6122 u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3493,(R Z7026 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z883,(R Z5157 u103 103),Z883,Z883⟩,⟨(R u93 Z1593 93),Z5599,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2616 113),(R Z6356 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3830,Z7265,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4314,Z7544,(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),Z5293,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1969 98),Z5737,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u124 Z2976 124),(R Z6626 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u72 Z334 72),Z4534,Z7770,(R u72 Z334 72)⟩,⟨Z1304,(R Z5390 u103 103),Z1304,Z1304⟩,⟨Z2239,Z5996,Z2239,Z2239⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6813,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5090,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1492 93),(R Z5513 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2503 49),Z6170,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3575,Z7091,Z3575,Z3575⟩⟩,⟨⟨Z932,Z5181,Z932,Z932⟩,⟨(R u98 Z1756 98),Z5623,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2713 113),(R Z6402 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3880,Z7311,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4363,(R Z7575 u88 88),(R u72 Z179 72)⟩,⟨(R Z1142 u88 88),Z5320,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 Z2044 56),Z5777,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3020 u60 60),Z6660,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4591 u103 103),(R Z7793 u64 64),(R u1 Z408 1)⟩,⟨(R Z1356 u92 92),(R Z5423 u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u124 Z2274 124),(R Z6028 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3309 124),(R Z6862 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5108,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1508 29),Z5537,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2526 49),Z6218,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3642,Z7138,Z3642,Z3642⟩⟩,⟨⟨Z971,Z5213,Z971,Z971⟩,⟨Z1811,Z5653,Z1811,Z1811⟩,⟨Z2779,Z6444,Z2779,Z2779⟩,⟨Z4143,(R (R Z7342 u64 64) u88 88),Z4143,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z4203,(R Z7391 u64 64),Z35⟩,⟨(R u28 Z998 28),Z5247,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u98 Z1848 98),(R Z5682 u103 103),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u56 Z2841 56),Z6570,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z270 u8 8),Z4442,(R Z7655 u88 88),(R Z270 u8 8)⟩,⟨Z1191,Z5346,Z1191,Z1191⟩,⟨(R u98 Z2176 98),(R Z5822 u103 103),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u124 Z3081 124),Z6723,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4691,Z7823,(R Z506 u76 76)⟩,⟨(R Z1408 u92 92),Z5452,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u46 (R u45 Z2334 45) 46),Z6088,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3405,Z6953,Z3405,Z3405⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5139,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1565 29),Z5576,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2588 49),Z6274,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3764,Z7207,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4265,(R Z7509 u88 88),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5269 u103 103),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z1906 109),Z5719,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2921 113),Z6602,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z293,Z4506,(R (R Z7672 u64 64) u88 88),Z293⟩,⟨(R u56 Z1216 56),(R Z5374 u103 103),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2223,Z5958,Z2223,Z2223⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6778 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z554,Z5073,Z554,Z554⟩,⟨(R u29 Z1470 29),(R Z5482 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u80 Z2470 80),Z6138,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3501,Z7054,Z3501,Z3501⟩⟩,⟨⟨Z906,Z5163,Z906,Z906⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R u56 Z2634 56),Z6374,(R u56 Z2634 56),(R u56 Z2634 56)⟩,⟨Z3849,(R Z7271 u64 64),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4330,(R Z7551 u64 64),(R u65 Z125 65)⟩,⟨Z1098,Z5301,Z1098,Z1098⟩,⟨Z1987,Z5745,Z1987,Z1987⟩,⟨(R u124 Z2984 124),Z6634,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4551,Z7774,(R u72 Z380 72)⟩,⟨Z1316,Z5397,Z1316,Z1316⟩,⟨(R u12 Z2246 12),Z6004,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3259,(R Z6822 u88 88),Z3259,Z3259⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z5094 u103 103),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1496 93),Z5520,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),Z6182,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,Z7099,Z3591,Z3591⟩⟩,⟨⟨Z941,Z5192,Z941,Z941⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5630 u103 103),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2731,Z6418,Z2731,Z2731⟩,⟨Z3884,(R Z7319 u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z194,Z4378,Z7599,Z194⟩,⟨Z1146,Z5326,Z1146,Z1146⟩,⟨(R u72 Z2069 72),(R Z5789 u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z3028 124),Z6668,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4614,Z7799,(R u65 Z441 65)⟩,⟨Z1360,Z5429,Z1360,Z1360⟩,⟨(R u124 Z2285 124),Z6038,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3319,(R Z6868 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z722 u110 110),Z5114,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1528 93),(R Z5543 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R Z6230 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3649,Z7146,Z3649,Z3649⟩⟩,⟨⟨Z981,Z5217,Z981,Z981⟩,⟨(R Z1815 u97 97),Z5657,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2783 u120 120),(R Z6462 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z4150,(R Z7369 u64 64),Z4150,Z4150⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37635 ok37635)
