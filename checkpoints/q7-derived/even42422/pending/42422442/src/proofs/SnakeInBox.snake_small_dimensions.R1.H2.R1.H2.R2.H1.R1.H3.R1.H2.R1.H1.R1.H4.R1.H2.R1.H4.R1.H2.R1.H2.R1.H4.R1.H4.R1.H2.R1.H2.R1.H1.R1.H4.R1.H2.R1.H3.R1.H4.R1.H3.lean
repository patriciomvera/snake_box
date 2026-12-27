import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s41194 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 8560181040999756775438) (lf 57349)) (node (lf 319523) (lf 963857187447791646) (lf 8560118009296671146032) (lf 319523)) (node (lf 4362575925) (lf 9297942725255005323292) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 7822320312737077985344) (lf 8389369933) (lf 8389369933))) (node (node (lf 9597722763) (lf 3506485) (lf 1071939182068498454) (lf 9597722763)) (node (lf 24741897609229) (lf 963869282075697204) (lf 1071964470836396100) (lf 24741897609229)) (node (lf 97926681079912863791333380) (lf 7379508364282998194206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 792718756500865044) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944596496403) (lf 3359067) (lf 1098975073886666784) (lf 15944596496403)) (node (lf 35737416622121) (lf 1135024764781297750) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707854109071898132676) (lf 1008911876090232872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930598572) (lf 1044926383417786406) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 48932092846103) (lf 918817891968114712) (lf 9002839860469435924516) (lf 48932092846103)) (node (lf 105015777091735) (lf 9297969744653746339864) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 9297978763947629002798) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1684411688424226870) (lf 8707601870102859120652) (lf 1684411688424226870) (lf 1684411688424226870)))) (node (node (node (lf 1335435) (lf 3375389) (lf 792714901499150356) (lf 1335435)) (node (lf 1026919682631049378) (lf 107215269134376) (lf 936845485422542896) (lf 1026919682631049378)) (node (lf 16980091061) (lf 7527136358968959959068) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 8265060189303468556360) (lf 6510338079) (lf 6510338079))) (node (node (lf 112710479093899) (lf 3506491) (lf 8560081966206000955414) (lf 112710479093899)) (node (lf 97318390243469) (lf 1008906378532118582) (lf 8707908146763358076998) (lf 97318390243469)) (node (lf 127008023060679) (lf 8265006123018195828766) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 891797948437413910) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339658901) (lf 3309929) (lf 1107993268392067104) (lf 99516339658901)) (node (lf 12148170899) (lf 8264843990133075312664) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879407054862) (lf 1135030259721961512) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449944145) (lf 936849887965347896) (lf 7449944145) (lf 7449944145))) (node (node (lf 1286299) (lf 89620666974236) (lf 8560226089090658467876) (lf 1286299)) (node (lf 35737953558581) (lf 8265042148516679974936) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917328870719638) (lf 8265105211006091182126) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577798329) (lf 8560172032700990390284) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 10000375941) (lf 3178789) (lf 6494001592850987663380) (lf 10000375941)) (node (lf 127005875364007) (lf 864785697394393132) (lf 882806687940509752) (lf 127005875364007)) (node (lf 12819292335) (lf 9298113862040845713436) (lf 12819292335) (lf 12819292335)) (node (lf 53332287299617) (lf 9298167937122211463254) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10671480971) (lf 3260743) (lf 1044917583902081046) (lf 10671480971)) (node (lf 26941189316623) (lf 1008911876090232867) (lf 1071984262045827160) (lf 26941189316623)) (node (lf 57730333810761) (lf 783720896249823272) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 5905842203) (lf 15638257831) (lf 15638257831))) (node (node (lf 30238650343447) (lf 3219847) (lf 1062977062656868384) (lf 30238650343447)) (node (lf 93091568025198314593222676) (lf 819738698689347608) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101206729) (lf 7896026213243641315372) (lf 15101206729) (lf 15101206729)) (node (lf 7986913395) (lf 1044943975603830854) (lf 7986913395) (lf 7986913395))) (node (node (lf 121506572181645) (lf 900827138327379996) (lf 7231916401692590342182) (lf 121506572181645)) (node (lf 12416639157) (lf 6715326497336932417564) (lf 12416639157) (lf 12416639157)) (node (lf 12691760790363645214744) (lf 7822320306140008218676) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 139104597409980) (lf 882783596853854222) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1630343) (lf 3440941) (lf 882786896731209748) (lf 1630343)) (node (lf 10920724719606218145828) (lf 900827139535339566) (lf 1062950674377670712) (lf 10920724719606218145828)) (node (lf 106115624304824) (lf 7379472335485979164702) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 747682759824424974) (lf 1892581) (lf 1892581))) (node (node (lf 14027202701) (lf 3375445) (lf 1107975676205760544) (lf 14027202701)) (node (lf 131403519221903) (lf 963882476215304259) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 864790088797028392) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 936838887815544859) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782161559) (lf 878288798956634136) (lf 7231916400593078714404) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 9297933715856727310360) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 9298077842039919706156) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 1108015261108060268) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 999903581552459918) (lf 774708756708950046) (lf 9002893904764476096550) (lf 999903581552459918)) (node (lf 1007679) (lf 6420241642551826022428) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 7896071254737473241142) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 9002749776382260445198) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548871) (lf 3424531) (lf 9002947934765865107470) (lf 548871)) (node (lf 1466531) (lf 1008913529518686238) (lf 7305793455477668479024) (lf 1466531)) (node (lf 4094074925) (lf 7527082315773431414812) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 7822338327135587500096) (lf 15101305037) (lf 15101305037))) (node (node (lf 7453250302387237781643) (lf 3424567) (lf 7305649325995941199894) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 1008913530995081268) (lf 8781695121958818873412) (lf 59926403915789)) (node (lf 125908377247941) (lf 8264952079822667284510) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 85222083985428) (lf 7315693637) (lf 7315693637))) (node (node (lf 46731190542357) (lf 3490139) (lf 936849882931986464) (lf 46731190542357)) (node (lf 3288703017) (lf 1135030264486920288) (lf 3288703017) (lf 3288703017)) (node (lf 8707854107422429315212) (lf 963880277192015912) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413527748780) (lf 882802294390292528) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 48932092911641) (lf 954870333587488792) (lf 8560172045895129923620) (lf 48932092911641)) (node (lf 135802102669463) (lf 7822239225953552613400) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 8265006131814288850990) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023655) (lf 6789194529629104635916) (lf 2023655) (lf 2023655)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 1062930883167911956) (lf 7158066364012550996100)) (node (lf 1368103) (lf 112163272884264) (lf 9002947953457562779696) (lf 1368103)) (node (lf 9298023808193998979228) (lf 9298023790048298139676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321431) (lf 9298113886230101524552) (lf 15101321431) (lf 15101321431))) (node (node (lf 13758472325) (lf 3440961) (lf 7231952421693516349462) (lf 13758472325)) (node (lf 130304007577741) (lf 900825489529700416) (lf 9003074066341757288518) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 7896107270340352737310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1062934734277804054) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 3375473) (lf 1062958370958917664) (lf 117110136316053)) (node (lf 8929043885775664726162) (lf 6420178589958019465240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 8264925065921484406828) (lf 5436448841) (lf 5436448841)) (node (lf 7449747505) (lf 1071957876786708536) (lf 7449747505) (lf 7449747505))) (node (node (lf 1286173) (lf 783715955829489692) (lf 9076734923155465437220) (lf 1286173)) (node (lf 35737953558553) (lf 8265060162915189489688) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 7379517383576880857140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16510779576) (lf 8707754992490189996044) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 9002758786880050085908) (lf 13221666949)) (node (lf 1035927981061849222) (lf 918828892922937388) (lf 9002893914660080746552) (lf 1035927981061849222)) (node (lf 1564847) (lf 774706000279437342) (lf 1564847) (lf 1564847)) (node (lf 123709958095056) (lf 747682759690207244) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11745353871) (lf 3375437) (lf 8781695096670051434518) (lf 11745353871)) (node (lf 25841409253391) (lf 1135012670153392192) (lf 1108015258624950360) (lf 25841409253391)) (node (lf 14027399367) (lf 918828887084204072) (lf 14027399367) (lf 14027399367)) (node (lf 16577781959) (lf 129749620097051) (lf 16577781959) (lf 16577781959))) (node (node (lf 84022336846697872777953286) (lf 3441021) (lf 1108015258624950304) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 954846689523728408) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 7527136367765052981292) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 1044949473161969744) (lf 16577880243) (lf 16577880243))) (node (node (lf 990895282651873420) (lf 954848888547205148) (lf 8560081975002093977638) (lf 990895282651873420)) (node (lf 106115288703129) (lf 7822131141761518780444) (lf 106115288703129) (lf 106115288703129)) (node (lf 761939) (lf 7822338320538517733428) (lf 761939) (lf 761939)) (node (lf 16577847487) (lf 1071934784021987342) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 8707754996888236507156) (lf 11208417415)) (node (lf 3020251147) (lf 1008901980485607470) (lf 8781713129760258621496) (lf 3020251147)) (node (lf 1597507) (lf 8264916051025648255006) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 882783600545136654) (lf 1876131) (lf 1876131))) (node (node (lf 1543675923) (lf 3539285) (lf 1044926379994693664) (lf 1543675923)) (node (lf 131404458746023) (lf 1135019267223158860) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162573) (lf 963869282075574312) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389500973) (lf 1044925283906158628) (lf 8389500973) (lf 8389500973))) (node (node (lf 6715326495144419672198) (lf 878296495538143256) (lf 8560081973902582349860) (lf 6715326495144419672198)) (node (lf 65424767508503) (lf 7379481339386699038744) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762089264516544363790356) (lf 8265105209906579554348) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547861) (lf 738667307118886924) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342749209) (lf 878300893987373086) (lf 936839987864404006) (lf 35736342749209)) (node (lf 1564861) (lf 7379472334386467536924) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 7896107283534492270646) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 6789194530728616263694) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 9003083042754686468110) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 107213926793256) (lf 8707746005082144538672) (lf 88253503491431971867082756)) (node (lf 8389107757) (lf 7084369465202851627036) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 7896161332227578953792) (lf 16980353237) (lf 16980353237))) (node (node (lf 42334217805837) (lf 3178809) (lf 8707601875600417259542) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 864791188510081078) (lf 9003083072441500418116) (lf 90673421238059478307651596)) (node (lf 7822338331541218279556) (lf 7527091324072197799966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 85222217744406) (lf 6778560549) (lf 6778560549))) (node (node (lf 83418980732527781374738436) (lf 3408225) (lf 1107986671322202144) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 6420169582758764707864) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436399631) (lf 963882476215304232) (lf 5436399631) (lf 5436399631)) (node (lf 16040943791) (lf 1044931880975925296) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268893333) (lf 1008889885857701912) (lf 7674737337554715590692) (lf 10268893333)) (node (lf 135801968320663) (lf 7379562404179991855128) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 8265042160611307880494) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 9002803818478277361676) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 6493992585651732906004) (lf 4630618117)) (node (lf 30239321546759) (lf 123156241842216) (lf 1098975073886994480) (lf 30239321546759)) (node (lf 4362592287) (lf 8265042150715703230492) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 7896161338824648720460) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049477) (lf 3195205) (lf 8560117995003019984918) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 918839882200670272) (lf 1062963868517204048) (lf 6936768500368374268044)) (node (lf 48933166964805) (lf 8265060166213724373022) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 96767425511456) (lf 7986864231) (lf 7986864231))) (node (node (lf 6641530511650192507012) (lf 3277173) (lf 1044949469739221024) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 7379409281792660979736) (lf 31339638464533) (lf 31339638464533)) (node (lf 663625) (lf 7379508371979579588652) (lf 663625) (lf 663625)) (node (lf 893009) (lf 107762542116932) (lf 893009) (lf 893009))) (node (node (lf 33537050976269) (lf 878300893853155356) (lf 1098968476817227812) (lf 33537050976269)) (node (lf 31339638497305) (lf 9298113859841822457880) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348809) (lf 9297978767246163886132) (lf 53332287348809) (lf 53332287348809)) (node (lf 1024123) (lf 9076861010750892507148) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 8560081965106489327636) (lf 2617368583)) (node (lf 57727112241189) (lf 1008900880973979692) (lf 8707755016679445807160) (lf 57727112241189)) (node (lf 35737953509409) (lf 900806791724859422) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101313232) (lf 936833944040112140) (lf 15101313232) (lf 15101313232))) (node (node (lf 1171597) (lf 3490125) (lf 828752495148040224) (lf 1171597)) (node (lf 91276186993368266130636814) (lf 963880277192015939) (lf 9076897092324469669996) (lf 91276186993368266130636814)) (node (lf 15638012101) (lf 1135001672419213352) (lf 15638012101) (lf 15638012101)) (node (lf 7047028777) (lf 747687708499165220) (lf 7047028777) (lf 7047028777))) (node (node (lf 87421443301523) (lf 3383707) (lf 6789149506826970382372) (lf 87421443301523)) (node (lf 134702591025301) (lf 6420241640352802766872) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 9298023798844391161900) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300533) (lf 127553751547992) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 86440483642843358226989070) (lf 1008892084880695324) (lf 7674674288259443916838) (lf 86440483642843358226989070)) (node (lf 864792845495992472) (lf 774704900767809564) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007711) (lf 7896161325630509187124) (lf 1007711) (lf 1007711)) (node (lf 15973728446) (lf 6789140487533087719438) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 1646727) (lf 3506479) (lf 738672804677025814) (lf 1646727)) (node (lf 11745468587) (lf 819754099167117364) (lf 8560181070686570725444) (lf 11745468587)) (node (lf 680003) (lf 7084333437505344225310) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1044920335231418382) (lf 1892515) (lf 1892515))) (node (node (lf 5570224147) (lf 3473751) (lf 828759092217905184) (lf 5570224147)) (node (lf 8781442908838841073806) (lf 1008922875703066708) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 918834384642424872) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639757) (lf 792724804284579878) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7896026205551489900678) (lf 819738699561877528) (lf 9076590807967389319204) (lf 7896026205551489900678)) (node (lf 93696104730989123407855638) (lf 9297942723055982067736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400518164) (lf 7379508373079091216430) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664330421) (lf 1062926485121400844) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 53328528777241) (lf 864777994370547742) (lf 1062940778773020710) (lf 53328528777241)) (node (lf 1564851) (lf 8264916049926136627228) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 8265060179407863906358) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 8560081961807954444302) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 6493929535256949604372) (lf 1204359)) (node (lf 99517413499013) (lf 107214463729704) (lf 8560181059691454447664) (lf 99517413499013)) (node (lf 12953559197) (lf 7896026204447548293148) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 9298122889031309770816) (lf 16980353181) (lf 16980353181))) (node (node (lf 10537246859) (lf 3359035) (lf 6789194535126662774806) (lf 10537246859)) (node (lf 130304007577771) (lf 954863182198366262) (lf 9002947965552190685254) (lf 130304007577771)) (node (lf 1630279) (lf 7379562407478526738462) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 747682760361295894) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108257235091) (lf 3342691) (lf 1044942872669356064) (lf 117108257235091)) (node (lf 105564995961004) (lf 7379400274593406222360) (lf 105564995961004) (lf 105564995961004)) (node (lf 7449665551) (lf 1008922871206674472) (lf 7449665551) (lf 7449665551)) (node (lf 909421) (lf 1107982275759226928) (lf 909421) (lf 909421))) (node (node (lf 101165338640532) (lf 1135014318682636312) (lf 8781541981979301953572) (lf 101165338640532)) (node (lf 9076626847213796245654) (lf 8265006119719660945432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 9298077843139431333934) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 8707691942095406694412) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1155205) (lf 3178785) (lf 738671708655091732) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 138546787147816) (lf 9003074054247129382960) (lf 88859811084653856798556166)) (node (lf 12953575607) (lf 8265060165114212745244) (lf 12953575607) (lf 12953575607)) (node (lf 6510338081) (lf 9298122895628379537484) (lf 6510338081) (lf 6510338081))) (node (node (lf 1171471) (lf 3342661) (lf 882787996242837526) (lf 1171471)) (node (lf 8707709974640019669132) (lf 954870336271843392) (lf 8781695128555888640080) (lf 8707709974640019669132)) (node (lf 57730333745223) (lf 9298113863140357341214) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 108856349032475) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230220957683957892) (lf 3309943) (lf 127550328864800) (lf 7822230220957683957892)) (node (lf 93089501971846011145191444) (lf 8264852997332330070040) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 9297969755648862617644) (lf 6510223433) (lf 6510223433)) (node (lf 860209) (lf 1098986071620747332) (lf 860209) (lf 860209))) (node (node (lf 85837127663781805736280084) (lf 864776894858919964) (lf 9003074047650059616292) (lf 85837127663781805736280084)) (node (lf 11511056563710617518104) (lf 711654505716105244) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 53332287332377) (lf 7896071253637961613364) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389566573) (lf 6789077437138304417806) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4765048839) (lf 3375401) (lf 7231952420594004721684) (lf 4765048839)) (node (lf 31339370061861) (lf 810743601377476654) (lf 8560226100085774745656) (lf 31339370061861)) (node (lf 96716463925156082222497824) (lf 1134993975837786142) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 827459) (lf 1071941932861472780) (lf 827459) (lf 827459))) (node (node (lf 1712271) (lf 3440975) (lf 90165859352608) (lf 1712271)) (node (lf 91277957943850287122137102) (lf 1135017065582231619) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772262603) (lf 918829986595848232) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 882795697320525860) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 100615985504407) (lf 702645109250031640) (lf 747687704002871332) (lf 100615985504407)) (node (lf 9002857885867424759972) (lf 7379472332187444281368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610195) (lf 9298059827641410191404) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724936101521842143284) (lf 1099005862830047336) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 86441664369572064459407374) (lf 1134996726765027356) (lf 7674728331454972461094) (lf 86441664369572064459407374)) (node (lf 1007677) (lf 954848888546983964) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 9298122882434240004148) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389402689) (lf 738668410120208398) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13490135173) (lf 3375413) (lf 891795194289324054) (lf 13490135173)) (node (lf 15772016811) (lf 878307492533633076) (lf 8707800059272789360708) (lf 15772016811)) (node (lf 1728707) (lf 8264925058224903012382) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 85222083526676) (lf 1990851) (lf 1990851))) (node (node (lf 12013723795) (lf 3211609) (lf 96762929217568) (lf 12013723795)) (node (lf 1450033) (lf 1135023662652096579) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 900825483422728232) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 882796796832153638) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759301653) (lf 878307490654584856) (lf 828752497295687716) (lf 31337759301653)) (node (lf 101717107957927) (lf 7527082313574408159256) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 9297969756748374245422) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 65428660084791) (lf 7305649320498383061004) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10625756950164884652056) (lf 900827138461597726) (lf 7231952435987167510576) (lf 10625756950164884652056)) (node (lf 1466523) (lf 7379481341585722294300) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 8265105215404137693238) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 7305793436785970806798) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 8560226076996030562318) (lf 90117)) (node (lf 1351843) (lf 963877533244899358) (lf 8707691961886615994416) (lf 1351843)) (node (lf 4362575917) (lf 6715425576528734748700) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 7896107289032050409536) (lf 6241755165) (lf 6241755165))) (node (node (lf 11476770955) (lf 3522869) (lf 1107967979624333334) (lf 11476770955)) (node (lf 26941055082509) (lf 963877534721294388) (lf 1098986069003272260) (lf 26941055082509)) (node (lf 97926681115941660810297348) (lf 7527082316872943042590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 882790749048438804) (lf 7852597349) (lf 7852597349))) (node (node (lf 29138736029715) (lf 3391835) (lf 1107982273275625504) (lf 29138736029715)) (node (lf 3288719401) (lf 1135024762163740739) (lf 3288719401) (lf 3288719401)) (node (lf 8117504253868195217548) (lf 1135012667535654952) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 1062940781927301158) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 31338296188949) (lf 918841536568459288) (lf 7305793448880598712356) (lf 31338296188949)) (node (lf 135802505339063) (lf 7084369463003828371480) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653250196) (lf 7527136368864564609070) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023667) (lf 8781388846397831544844) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1597579) (lf 3391773) (lf 828743699054985236) (lf 1597579)) (node (lf 1026915284114751620) (lf 109962102112296) (lf 8560226095687728234544) (lf 1026915284114751620)) (node (lf 12684992669) (lf 7822284264148849655836) (lf 12684992669) (lf 12684992669)) (node (lf 778327) (lf 9298077857433082495048) (lf 778327) (lf 778327))) (node (node (lf 112711552835723) (lf 3350935) (lf 8707655918795945803798) (lf 112711552835723)) (node (lf 130304007577765) (lf 1008913531129298998) (lf 8781695123058330501190) (lf 130304007577765)) (node (lf 1035945575462789314) (lf 9298023791147809767454) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547813) (lf 936833944711200790) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525703317) (lf 3342697) (lf 936857579513495584) (lf 117108525703317)) (node (lf 16308936883) (lf 9297861658262689251352) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879407022094) (lf 7084333445201925619756) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7449944113) (lf 101165472350264) (lf 7449944113) (lf 7449944113))) (node (node (lf 1302683) (lf 107212853018652) (lf 8707800041680603316260) (lf 1302683)) (node (lf 31339772813353) (lf 9298059816646293913624) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951382) (lf 9298122879135705120814) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443580601) (lf 8707745985290935238668) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11074117765) (lf 3195173) (lf 6789149498030877360148) (lf 11074117765)) (node (lf 819750800901554310) (lf 864785690951942188) (lf 8560172056890246201400) (lf 819750800901554310)) (node (lf 12819292319) (lf 8265105201110486532124) (lf 12819292319) (lf 12819292319)) (node (lf 6510288929) (lf 698136016963354636) (lf 6510288929) (lf 6510288929))) (node (node (lf 11745222795) (lf 3293511) (lf 1062931982679998486) (lf 11745222795)) (node (lf 61026184060967) (lf 1008911880586788928) (lf 1099005860212703320) (lf 61026184060967)) (node (lf 12101532535098593321030) (lf 810742494416699432) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16577847527) (lf 10402594848) (lf 16577847527) (lf 16577847527))) (node (node (lf 47830836387863) (lf 3375485) (lf 1071984262045827104) (lf 47830836387863)) (node (lf 101716973740197) (lf 864774695634141208) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734856) (lf 8264961094718503436332) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852679251) (lf 1062958374113345606) (lf 7852679251) (lf 7852679251))) (node (node (lf 846763051944411276) (lf 918820090991370268) (lf 7305703377987562766374) (lf 846763051944411276)) (node (lf 106115288719513) (lf 7084261378811794538524) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691792317210438467608) (lf 7896107282434980642868) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 139104597278908) (lf 891790796242812942) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 10134610055) (lf 3457325) (lf 8560172037099036901396) (lf 10134610055)) (node (lf 10920940896786848227366) (lf 918829992434565166) (lf 1071957873766629432) (lf 10920940896786848227366)) (node (lf 106115624304816) (lf 7527046288075924013086) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925349) (lf 792718756098211854) (lf 1925349) (lf 1925349))) (node (node (lf 1712305) (lf 3391829) (lf 792724797103849504) (lf 1712305)) (node (lf 131403384971431) (lf 1008918477656555596) (lf 131403384971431) (lf 131403384971431)) (node (lf 42336231399437) (lf 900818886352863272) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071986469458493610) (lf 936838892849070116) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615985488019) (lf 89620398538776) (lf 7305703376888051138596) (lf 100615985488019)) (node (lf 1499191) (lf 6641611576436974796824) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 7896161321232462676012) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549861) (lf 1108015258960576620) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022470681) (lf 774706001822973982) (lf 891803991590617126) (lf 18144022470681)) (node (lf 417835) (lf 6641602571436743295004) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 8265006136212335362102) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 9076536752677232869390) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 1044913185855569934) (lf 155659)) (node (lf 1351717) (lf 1134996726899245086) (lf 7674728336952530599984) (lf 1351717)) (node (lf 4094074909) (lf 7822230220953321111580) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 7896125303430559924288) (lf 16980386013) (lf 16980386013))) (node (node (lf 1155085) (lf 3473719) (lf 7674584207470803320854) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 1135006073083625524) (lf 8781713136357328388164) (lf 90671650296583557193433100)) (node (lf 117111747289221) (lf 9297969747952281223198) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 81372115566612) (lf 7315693605) (lf 7315693605))) (node (node (lf 29138736029701) (lf 3539291) (lf 101160975794208) (lf 29138736029701)) (node (lf 4362477613) (lf 5829873772398985314328) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898083468) (lf 1008916274136809512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 891809493645049904) (lf 1957999) (lf 1957999))) (node (node (lf 10330428900450345598996) (lf 963853888912908312) (lf 8707745998485074772004) (lf 10330428900450345598996)) (node (lf 100617327796375) (lf 7896026202248525037592) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 9298023799943902789678) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023639) (lf 7231916387398939181068) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1089541) (lf 3522845) (lf 1098959680723746836) (lf 1089541)) (node (lf 30239724216359) (lf 116559171977256) (lf 1044931877553242160) (lf 30239724216359)) (node (lf 1564735) (lf 7527172387765978988572) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 8265105225299742343240) (lf 1843423) (lf 1843423))) (node (node (lf 11611119757) (lf 3473729) (lf 7305739397988488773654) (lf 11611119757)) (node (lf 103915460010125) (lf 900825483422752832) (lf 9076861042636729712710) (lf 103915460010125)) (node (lf 1035945575395639430) (lf 8265042151815214858270) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 1071941933532561430) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516339626117) (lf 3408241) (lf 1071965570347876384) (lf 99516339626117)) (node (lf 1482805) (lf 6641539518842936737816) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 9297942734051098345516) (lf 6510223437) (lf 6510223437)) (node (lf 893033) (lf 891820488761327684) (lf 893033) (lf 893033))) (node (node (lf 18143888187405) (lf 878297595318222876) (lf 1044925280483475492) (lf 18143888187405)) (node (lf 31339772715033) (lf 9298077831044803428376) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287348821) (lf 7527091336166825705524) (lf 53332287348821) (lf 53332287348821)) (node (lf 135256306679992) (lf 936825694213242892) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13221798021) (lf 3326245) (lf 7231916391796985692180) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 918841537910636588) (lf 7674737348549831868472) (lf 8486322024707295297670)) (node (lf 1564831) (lf 783713199668396062) (lf 1564831) (lf 1564831)) (node (lf 123709958095056) (lf 792718755963994124) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 96217938911371) (lf 3391821) (lf 9076861016248450646038) (lf 96217938911371)) (node (lf 61026049810447) (lf 1135012667535679552) (lf 8781713156148537688168) (lf 61026049810447)) (node (lf 15638012103) (lf 954857684640038952) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 129752774836256) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517438318590189256710) (lf 3473789) (lf 1108016358136594464) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 963853888912687128) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309199059) (lf 7822284272944942678060) (lf 16309199059) (lf 16309199059)) (node (lf 1108019665060905138) (lf 1062963871671484496) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 8117414155484147122316) (lf 954870333855924252) (lf 8707655927592038826022) (lf 8117414155484147122316)) (node (lf 12953526453) (lf 7895918118056491204636) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 7896125296833490157620) (lf 761931) (lf 761931)) (node (lf 16510730462) (lf 1107963581577822222) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 13355901063) (lf 3408175) (lf 1044916484390453268) (lf 13355901063)) (node (lf 7181017131) (lf 1008913530592428078) (lf 9076861034940148318264) (lf 7181017131)) (node (lf 565315) (lf 9297933719155262193694) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 891797947900542990) (lf 1925351) (lf 1925351))) (node (node (lf 3422724115) (lf 3359063) (lf 1062940778772611104) (lf 3422724115)) (node (lf 131403384938639) (lf 1135019264605519939) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 1008905279020367912) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 1062939682415673380) (lf 7315497005) (lf 7315497005))) (node (node (lf 7895918115861830975622) (lf 810737553325326360) (lf 8707655926492527198244) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 7822203197156533583896) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 9298122878036193493036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547829) (lf 792710503452639244) (lf 16443547829) (lf 16443547829))) (node (node (lf 53328528793625) (lf 878301993499017246) (lf 8560226090190170095654) (lf 53328528793625)) (node (lf 1548467) (lf 7527046286976412385308) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 8265042165009354391606) (lf 1728667) (lf 1728667)) (node (lf 3318163) (lf 7231916388498450808846) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 675621310113693716) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 95668450738216) (lf 8781532981377116962864) (lf 88255274378863047984037892)) (node (lf 8389107741) (lf 7379517370382741323804) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 8265096213702441074752) (lf 14832803997) (lf 14832803997))) (node (node (lf 9887652997285959254020) (lf 3211577) (lf 8781388851895389683734) (lf 9887652997285959254020)) (node (lf 90673421238059478307602444) (lf 878307492667850806) (lf 936857580050448454) (lf 90673421238059478307602444)) (node (lf 8412634141899923931268) (lf 7822239229252087496734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 82471626735638) (lf 15906709733) (lf 15906709733))) (node (node (lf 83418980840614172431630340) (lf 3440993) (lf 891820483057057824) (lf 83418980840614172431630340)) (node (lf 11879702701) (lf 6641530511643681980440) (lf 11879702701) (lf 11879702701)) (node (lf 6376005647) (lf 1008918473160097832) (lf 6376005647) (lf 6376005647)) (node (lf 16040911023) (lf 1044931878828441648) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715094462613) (lf 1008913529116033048) (lf 891802892078989348) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 7527136356769936703512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 9298059828740921819182) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577650871) (lf 7674674273965792755724) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 6789140490831622602772) (lf 2483200005)) (node (lf 30239724199943) (lf 123151745310760) (lf 8707908134668730171440) (lf 30239724199943)) (node (lf 4228309039) (lf 9298059818845317169180) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 8265096220299510841420) (lf 1826975) (lf 1826975))) (node (node (lf 112710479093893) (lf 3227973) (lf 8707691947592964833302) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 918841539252813888) (lf 1071971067906162768) (lf 8707709976289488486564)) (node (lf 57729259987013) (lf 9298077834343338311710) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 101165472088096) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822122132367603810436) (lf 3309941) (lf 1062963868517138464) (lf 7822122132367603810436)) (node (lf 64325255864357) (lf 7526983234382605828120) (lf 64325255864357) (lf 64325255864357)) (node (lf 794705) (lf 7527082324569524437036) (lf 794705) (lf 794705)) (node (lf 892977) (lf 1044942876092203076) (lf 892977) (lf 892977))) (node (node (lf 51129237020685) (lf 819740898585133084) (lf 8707908128071660404772) (lf 51129237020685)) (node (lf 35737953443865) (lf 8265105198911463276568) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287348761) (lf 7379562419573154644020) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007731) (lf 6051198666989325418510) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4764852231) (lf 3260711) (lf 8707655917696434176020) (lf 4764852231)) (node (lf 31339370061863) (lf 1008913530458210348) (lf 8781541992974418231352) (lf 31339370061863)) (node (lf 4362543153) (lf 954849988058611742) (lf 4362543153) (lf 4362543153)) (node (lf 15101296848) (lf 85221547114508) (lf 15101296848) (lf 15101296848))) (node (node (lf 11879440525) (lf 3539277) (lf 882795691481792544) (lf 11879440525)) (node (lf 91277957943850287122169894) (lf 963880284506996808) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638077641) (lf 819750793317302312) (lf 15638077641) (lf 15638077641)) (node (lf 13282128667113555558440) (lf 792723704772952100) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615582834835) (lf 107212852977692) (lf 7231871364596804927524) (lf 100615582834835)) (node (lf 134702859460757) (lf 6641602569237720039448) (lf 134702859460757) (lf 134702859460757)) (node (lf 8929188018558074372242) (lf 7527172396562072010796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 129752774836312) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86441664234464075638292494) (lf 1008895937198424092) (lf 8560118003799113007142) (lf 86441664234464075638292494)) (node (lf 516157) (lf 783712100156768284) (lf 516157) (lf 516157)) (node (lf 680011) (lf 8265096207105371308084) (lf 680011) (lf 680011)) (node (lf 135255903944894) (lf 7231862345302922264590) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 13490135175) (lf 3522863) (lf 747680004065984534) (lf 13490135175)) (node (lf 11611234443) (lf 878301994975412276) (lf 8707755023276515573828) (lf 11611234443)) (node (lf 1614019) (lf 7379481342685233922078) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1062934733740933134) (lf 1990891) (lf 1990891))) (node (node (lf 82814444134824463330082835) (lf 3490135) (lf 882802288551657504) (lf 82814444134824463330082835)) (node (lf 8781505959783715651726) (lf 1008922871206674499) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 963870381587218472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 792724802137096230) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7896026205551422750854) (lf 878301993096364056) (lf 7231952429390097743908) (lf 7896026205551422750854)) (node (lf 93696104703966975552176150) (lf 6715425574329711493144) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470319301) (lf 7822230230848925761582) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 1107962482066194444) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 53330676293661) (lf 878307491057238046) (lf 1098969576328855590) (lf 53330676293661)) (node (lf 1564843) (lf 9297933718055750565916) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 9298077847537477845046) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 7231952417295469838350) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 9002686729286012026900) (lf 1335431)) (node (lf 125906229502117) (lf 107214597963816) (lf 8707755012281399296048) (lf 125906229502117)) (node (lf 16980123837) (lf 8264961085922410414108) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 9298167925027583557696) (lf 1826911) (lf 1826911))) (node (node (lf 11610988683) (lf 3391803) (lf 7231916392896497319958) (lf 11610988683)) (node (lf 130303739125925) (lf 954870335600754742) (lf 1044943972181147718) (lf 130303739125925)) (node (lf 5839069255) (lf 7527136360068471586846) (lf 5839069255) (lf 5839069255)) (node (lf 16443613413) (lf 792718756635082774) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339626131) (lf 3178857) (lf 1062957271447273504) (lf 99516339626131)) (node (lf 1466419) (lf 7526974227183351070744) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407054918) (lf 1135023662652096552) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7449976913) (lf 882806692436803640) (lf 7449976913) (lf 7449976913))) (node (node (lf 237595) (lf 734173611149213724) (lf 9002902910864219226148) (lf 237595)) (node (lf 9076653869361651826838) (lf 9298023787849274884120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 7896161322331974303790) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 7305793435686459179020) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1220741) (lf 3211553) (lf 8560027921910960783380) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 783720904101576748) (lf 9076861030542101807152) (lf 88859811120682653817520134)) (node (lf 12953575599) (lf 9298077833243826683932) (lf 12953575599) (lf 12953575599)) (node (lf 6510321753) (lf 9298167931624653324364) (lf 6510321753) (lf 6510321753))) (node (node (lf 3154239499) (lf 3162439) (lf 8560172038198548529174) (lf 3154239499)) (node (lf 8707709976289488437388) (lf 963875884313002048) (lf 8781713142954398154832) (lf 8707709976289488437388)) (node (lf 48933703852101) (lf 8265105202209998159902) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 108862053597216) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230220957885309060) (lf 3342711) (lf 129749620555808) (lf 7822230220957885309060)) (node (lf 93091568025198314593337380) (lf 9297870665461944008728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 7084369473998944649260) (lf 123709085556937) (lf 123709085556937)) (node (lf 7047094321) (lf 936857584546742342) (lf 7047094321) (lf 7047094321))) (node (node (lf 85837127663781805736280076) (lf 878307490923020316) (lf 9076861023945032040484) (lf 85837127663781805736280076)) (node (lf 11511056563710483300376) (lf 6346391615862070296604) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 48933972287513) (lf 8265006135112823734324) (lf 48933972287513) (lf 48933972287513)) (node (lf 114852565098911132447113276) (lf 738668406630514702) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1171591) (lf 3457321) (lf 828743701202665492) (lf 1171591)) (node (lf 57727649128485) (lf 864786796906020910) (lf 8707800052675719594040) (lf 57727649128485)) (node (lf 106115557171377) (lf 6420241643651337650206) (lf 106115557171377) (lf 106115557171377)) (node (lf 942183) (lf 698140415144149006) (lf 942183) (lf 942183))) (node (node (lf 14027202703) (lf 3457359) (lf 1044925280483049504) (lf 14027202703)) (node (lf 131403519221931) (lf 1135017070347386952) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980235) (lf 963865983540641832) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 891802890870751259) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171548823) (lf 878287699444989976) (lf 8560036937906308562980) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 7527046284777389129752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 7822338316140471222316) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549875) (lf 1071986464089030764) (lf 16980549875) (lf 16980549875))) (node (node (lf 855771350710796430) (lf 1134992876326379548) (lf 882796792335859750) (lf 855771350710796430)) (node (lf 516147) (lf 963856087935942684) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 9298167918430513791028) (lf 1827037) (lf 1827037)) (node (lf 794689) (lf 8560027918612425900046) (lf 794689) (lf 794689)))) (node (node (node (lf 1646745) (lf 3391797) (lf 82469277925398) (lf 1646745)) (node (lf 15771984011) (lf 900818886352986164) (lf 9002947964452679057476) (lf 15771984011)) (node (lf 1613893) (lf 9297942726354516951070) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 81372115107860) (lf 1990819) (lf 1990819))) (node (node (lf 14161207443) (lf 3277145) (lf 1044931877552914464) (lf 14161207443)) (node (lf 26941189365801) (lf 1008923975214694486) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306155323533) (lf 918839882200645672) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 891803996086911014) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 48929945346069) (lf 900809545872900120) (lf 8560118002699601379364) (lf 48929945346069)) (node (lf 101717107957911) (lf 7822230218754297856024) (lf 101717107957911) (lf 101717107957911)) (node (lf 990909030104334484) (lf 7084369475098456277038) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1684411689229664342) (lf 7674584201973245181964) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 10625756967207516225560) (lf 918821190502998046) (lf 7305739412282139934768) (lf 10625756967207516225560)) (node (lf 1400987) (lf 7822203199355556839452) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 9298122883533751631926) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 882783598196326414) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 8707800029585975410702) (lf 155653)) (node (lf 1368227) (lf 1008895937332641822) (lf 9002839867066505691184) (lf 1368227)) (node (lf 4362575901) (lf 7084360458003596869660) (lf 4362575901) (lf 4362575901)) (node (lf 8389369885) (lf 8265042170506912530496) (lf 8389369885) (lf 8389369885))) (node (node (lf 13624254603) (lf 3359031) (lf 6125057705276382412822) (lf 13624254603)) (node (lf 59926672416805) (lf 1008905283517022260) (lf 1107993268392230980) (lf 59926672416805)) (node (lf 97926681115943859833552900) (lf 7822230222052832739358) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 891797948303196180) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944596496389) (lf 3440987) (lf 882806686598234144) (lf 15944596496389)) (node (lf 4362477615) (lf 1135030262339436640) (lf 4362477615) (lf 4362477615)) (node (lf 8707800064226900869260) (lf 918844280247222312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930401964) (lf 1071947981182058534) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 48930482233365) (lf 954852741401444376) (lf 7674728330355460833316) (lf 48930482233365)) (node (lf 101717107859607) (lf 7379517368183718068248) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 7822284274044454305838) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 6494001588452941152268) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1335443) (lf 3440925) (lf 882786895388737556) (lf 1335443)) (node (lf 1026919682161262724) (lf 109955995164712) (lf 8707800048277673082928) (lf 1026919682161262724)) (node (lf 16980091053) (lf 7896071240443822080028) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 7896161336625625464904) (lf 6376054815) (lf 6376054815))) (node (node (lf 10537246853) (lf 3375425) (lf 8781442895090918227990) (lf 10537246853)) (node (lf 103915728511117) (lf 1135007172595253302) (lf 9003056051943247773766) (lf 103915728511117)) (node (lf 963880284776317062) (lf 7527172388865490616350) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15369543845) (lf 85222218203158) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190661) (lf 3244397) (lf 108857557303328) (lf 99516071190661)) (node (lf 12282388627) (lf 711652306692849688) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879004368910) (lf 7379481350381815316524) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 909393) (lf 1044936279022436408) (lf 909393) (lf 909393))) (node (node (lf 1269907) (lf 774708756574732316) (lf 8781587017975575740452) (lf 1269907)) (node (lf 31339772813337) (lf 7822338305145354944536) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108003719927611542) (lf 9298167915131978907694) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16510779624) (lf 891789697939456012) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 13221601413) (lf 3227941) (lf 7231871355800711905300) (lf 13221601413)) (node (lf 1035927981531652258) (lf 900814494413422636) (lf 8707746009480191049784) (lf 1035927981531652258)) (node (lf 1564855) (lf 9298122869240100470812) (lf 1564855) (lf 1564855)) (node (lf 6510223393) (lf 85221546655756) (lf 6510223393) (lf 6510223393))) (node (node (lf 10671480967) (lf 3342663) (lf 1098960780235833366) (lf 10671480967)) (node (lf 34637904994319) (lf 1008911876090257472) (lf 1071986461069115480) (lf 34637904994319)) (node (lf 13490512069) (lf 864785690750451752) (lf 13490512069) (lf 13490512069)) (node (lf 16040911047) (lf 8255111200) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832447000599) (lf 3391869) (lf 1099005860212703264) (lf 47832447000599)) (node (lf 101716973740181) (lf 900803493189976088) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 9297978762848117375020) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 1071965573368102982) (lf 16577896691) (lf 16577896691))) (node (node (lf 990878240020267148) (lf 918841536836894748) (lf 7674638259462424887334) (lf 990878240020267148)) (node (lf 12953526455) (lf 7379409283991684235292) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210304249880) (lf 8265042163909842763828) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 139104060407996) (lf 78071231414286) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 11208351879) (lf 3506477) (lf 891794095985967124) (lf 11208351879)) (node (lf 1400875) (lf 918829986596020270) (lf 1098979471933505592) (lf 1400875)) (node (lf 106115624272048) (lf 7822194193255813709854) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990885) (lf 828747553117241358) (lf 1990885) (lf 1990885))) (node (node (lf 114361021612172) (lf 3424597) (lf 828753594659684384) (lf 114361021612172)) (node (lf 131403384971407) (lf 1008918473160097859) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 918833285130780712) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 936838890701586468) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488007) (lf 107212584583192) (lf 7674638258362913259556) (lf 100615985488007)) (node (lf 31339772698647) (lf 6715398552731947221016) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 8265096202707324796972) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549845) (lf 6051171644292049518604) (lf 16980549845) (lf 16980549845))) (node (node (lf 35736342749213) (lf 878296495940796446) (lf 8560181054193896308774) (lf 35736342749213)) (node (lf 1007659) (lf 6715389547731715719196) (lf 1007659) (lf 1007659)) (node (lf 1827019) (lf 9298023804341949300790) (lf 1827019) (lf 1827019)) (node (lf 3260675) (lf 7674593210272011567118) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 8707908115977032499214) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 1134993975838007326) (lf 882802289893998640) (lf 29140078370853)) (node (lf 8389107765) (lf 8264952078723155656732) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 8265060184905422045248) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957888523) (lf 3506487) (lf 738672808166719510) (lf 24740957888523)) (node (lf 90673421238059478307651620) (lf 1135006070465912884) (lf 9003074065242245660740) (lf 90673421238059478307651620)) (node (lf 125907840311429) (lf 7084369466302363254814) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 1044920335634071572) (lf 7852564549) (lf 7852564549))) (node (node (lf 46732801155093) (lf 3318163) (lf 1044936275599491104) (lf 46732801155093)) (node (lf 4362477609) (lf 702645107438092312) (lf 4362477609) (lf 4362477609)) (node (lf 5436432399) (lf 1135017065582231592) (lf 5436432399) (lf 5436432399)) (node (lf 909419) (lf 936845489918836784) (lf 909419) (lf 909419))) (node (node (lf 10330573015638421454868) (lf 963877532842246168) (lf 8781532974780047196196) (lf 10330573015638421454868)) (node (lf 135801968418967) (lf 8264961083723387158552) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003847) (lf 7527172397661583638574) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023607) (lf 7305703363693911605260) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 1107966880112705556) (lf 1409392645)) (node (lf 25841275035655) (lf 117658683621416) (lf 1062946276331159600) (lf 25841275035655)) (node (lf 4362592311) (lf 7822320292945868685340) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 9298122893429356281928) (lf 15101321375) (lf 15101321375))) (node (node (lf 13758603405) (lf 3547567) (lf 7674674279463350894614) (lf 13758603405)) (node (lf 130304812884133) (lf 900827140743299136) (lf 9003083073541012045894) (lf 130304812884133)) (node (lf 1646665) (lf 9298059819944828796958) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 90170355646496) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108525670533) (lf 3457393) (lf 1107994367903711264) (lf 117108525670533)) (node (lf 31339638579237) (lf 6715326495137909162008) (lf 31339638579237) (lf 31339638579237)) (node (lf 663629) (lf 6715425585324827770924) (lf 663629) (lf 663629)) (node (lf 7315726417) (lf 891820486613844036) (lf 7315726417) (lf 7315726417))) (node (node (lf 33537319477261) (lf 810737553593761820) (lf 1062939679261392932) (lf 33537319477261)) (node (lf 35737953542185) (lf 7896161310237346398232) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106603593) (lf 7896026217641687826484) (lf 48934106603593) (lf 48934106603593)) (node (lf 16510681272) (lf 1044912086343942156) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 1105927) (lf 3162407) (lf 7305703368091958116372) (lf 1105927)) (node (lf 26940786663461) (lf 963864884029186092) (lf 891813887195267128) (lf 26940786663461)) (node (lf 1581121) (lf 810734797835272222) (lf 1581121) (lf 1581121)) (node (lf 15101313244) (lf 882790748511567884) (lf 15101313244) (lf 15101313244))) (node (node (lf 96217938911367) (lf 3440973) (lf 747687700647411744) (lf 96217938911367)) (node (lf 34637770711055) (lf 1135014321366990912) (lf 9076861061328427384936) (lf 34637770711055)) (node (lf 128107132035269) (lf 963864884028997672) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 130852286480416) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517546404981246148614) (lf 3506557) (lf 1108019656671526944) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 1008889885857480728) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 7896071249239915102252) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 1071971070926241872) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 963856087936163868) (lf 9002803832771928522790) (lf 1302559)) (node (lf 12416622745) (lf 8264852999531353325596) (lf 12416622745) (lf 12416622745)) (node (lf 1007709) (lf 8265060178308352278580) (lf 1007709) (lf 1007709)) (node (lf 16510730430) (lf 6125057700878335901710) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 13356032135) (lf 3440943) (lf 1062930883168370708) (lf 13356032135)) (node (lf 3154468875) (lf 1135002774548742190) (lf 7674737355146901635140) (lf 3154468875)) (node (lf 581699) (lf 6641611579735509680158) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 936833944174329870) (lf 1990887) (lf 1990887))) (node (node (lf 5570207763) (lf 3408215) (lf 1071947978161569824) (lf 5570207763)) (node (lf 7010555477762724118670) (lf 963886874261880899) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 1135006070465789992) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 1071946879522947108) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7896026205551489900690) (lf 878300893584719896) (lf 8781442902787499622436) (lf 7896026205551489900690)) (node (lf 93694038668630720082395158) (lf 7895990173451506008088) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974708232082422267924) (lf 9298167914032467279916) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443416757) (lf 882782497342226444) (lf 16443416757) (lf 16443416757))) (node (node (lf 53330676293663) (lf 864777994168983582) (lf 8707800042780114944038) (lf 53330676293663)) (node (lf 1548459) (lf 7822194192156302082076) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 9298059833138968330294) (lf 1663131) (lf 1663131)) (node (lf 3326211) (lf 7305703364793423233038) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3326231) (lf 6051207677487115059220) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 107214061027368) (lf 9002893910262034235440) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 7527091322972686172188) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 9298113881832055013440) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887797112474035109892) (lf 3277113) (lf 6494001593950499291158) (lf 9887797112474035109892)) (node (lf 97318390292645) (lf 900819985864613942) (lf 8560226107782356140102) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 8264961087021922041886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 738675561106538518) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321931657363) (lf 3514795) (lf 936856480001851424) (lf 86321931657363)) (node (lf 12953460911) (lf 6715317487938654404632) (lf 12953460911) (lf 12953460911)) (node (lf 7449747471) (lf 1135019264605519912) (lf 7449747471) (lf 7449747471)) (node (lf 131407344877742) (lf 1062946279485440048) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12416393367) (lf 1134996726496591896) (lf 8560181053094384680996) (lf 12416393367)) (node (lf 9076653869361651925158) (lf 7822284261949826400280) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 7896125293534955274286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 828739303156154380) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 7305649324896429572116) (lf 4630683653)) (node (lf 56628540203047) (lf 123158389325864) (lf 8781695110963702595632) (lf 56628540203047)) (node (lf 4228309023) (lf 7822338307344378200092) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 9298113888429124780108) (lf 1843297) (lf 1843297))) (node (node (lf 112711552966797) (lf 3260741) (lf 8781478923887937257494) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 954868685058244672) (lf 1098992666073038928) (lf 8707655931444491223180)) (node (lf 48933703852103) (lf 7896161313535881281566) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 107762541953056) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957885309074) (lf 3162487) (lf 1098992666072973344) (lf 7822230220957885309074)) (node (lf 64325255864341) (lf 7822131139562495524888) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448841) (lf 7896017206044386557996) (lf 5436448841) (lf 5436448841)) (node (lf 7315529777) (lf 1062957274601717828) (lf 7315529777) (lf 7315529777))) (node (node (lf 85835946946058649289785356) (lf 878301993364799516) (lf 8781695104366632828964) (lf 85835946946058649289785356)) (node (lf 94298575369917379513745432) (lf 9298122867041077215256) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 48934106505241) (lf 7527136372163099492404) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007723) (lf 6051207674188580175886) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 9002803822876323872788) (lf 2617434119)) (node (lf 57727649128487) (lf 1135001675037114412) (lf 9002902921859335503928) (lf 57727649128487)) (node (lf 4362543137) (lf 963857187447570462) (lf 4362543137) (lf 4362543137)) (node (lf 843877) (lf 1044920335097200652) (lf 843877) (lf 843877))) (node (node (lf 14026924173) (lf 3359055) (lf 891802890870751264) (lf 14026924173)) (node (lf 91277957880799342247591950) (lf 1008916278633300040) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044949476249747652) (lf 864786790262095912) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257865) (lf 792723702625468452) (lf 15638257865) (lf 15638257865))) (node (node (lf 118207768879251) (lf 109962102112323) (lf 7305658340891777351716) (lf 118207768879251)) (node (lf 134702322458773) (lf 6715389545532692463640) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 7896107278036934131756) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798452) (lf 1062977065811017832) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 86441664369572614550798358) (lf 1008892084880957468) (lf 8707691956389057855526) (lf 86441664369572614550798358)) (node (lf 499763) (lf 864776894657396764) (lf 499763) (lf 499763)) (node (lf 1007699) (lf 9298113875234985246772) (lf 1007699) (lf 1007699)) (node (lf 1024097) (lf 7305649321597894688782) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1253509) (lf 3211569) (lf 792716001010778134) (lf 1253509)) (node (lf 15772000427) (lf 864790095440904244) (lf 936856480538820676) (lf 15772000427)) (node (lf 1630403) (lf 7822203200455068467230) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1071941932995690510) (lf 1925315) (lf 1925315))) (node (node (lf 10134659219) (lf 3539287) (lf 891809487940616224) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 1008922877850550356) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939107644646129676) (lf 1008906378532012072) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307900154029) (lf 828753601303609382) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1253401) (lf 864780748853870616) (lf 7305739405685070168100) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 7084360455804573614104) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 7896017207143898185774) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298262528114529304756) (lf 6125057699778824273932) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 53330676293657) (lf 900809546275553310) (lf 8781713119864653971494) (lf 53330676293657)) (node (lf 1564827) (lf 6715398554930970476572) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 7896161326730020814902) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 8560117990604973473806) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 738671705165398036) (lf 1597575)) (node (lf 125905692565637) (lf 105564055535656) (lf 8781541988576371720240) (lf 125905692565637)) (node (lf 12685058221) (lf 9297978754052024352796) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 7822338331533634011208) (lf 6510338135) (lf 6510338135))) (node (node (lf 13758472331) (lf 3440955) (lf 7305703369191469744150) (lf 13758472331)) (node (lf 130303739125901) (lf 963877534855512118) (lf 1062958370959065158) (lf 130303739125901)) (node (lf 5839052807) (lf 7822284265248361283614) (lf 5839052807) (lf 5839052807)) (node (lf 15906676933) (lf 882790749182656534) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108525670547) (lf 3211625) (lf 1071964470836232224) (lf 117108525670547)) (node (lf 3691421747) (lf 7822122132363240767512) (lf 3691421747) (lf 3691421747)) (node (lf 12322848423588385046542) (lf 1008923970718318632) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7449976881) (lf 882806690289319992) (lf 7449976881) (lf 7449976881))) (node (node (lf 253979) (lf 711654507528044572) (lf 9076689887159191650340) (lf 253979)) (node (lf 9076653868811560468630) (lf 7822320290746845429784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 8265096203806836424750) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896681) (lf 7674728317161321299980) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1351813) (lf 3244321) (lf 8707601874500905631764) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 878297596391964716) (lf 7305793459875714990136) (lf 88859811120685952352403462)) (node (lf 12953575583) (lf 7896161312436369653788) (lf 12953575583) (lf 12953575583)) (node (lf 6510321697) (lf 9298122900026426048596) (lf 6510321697) (lf 6510321697))) (node (node (lf 3154370575) (lf 3211591) (lf 891795195497594902) (lf 3154370575)) (node (lf 1433647) (lf 963875879145463872) (lf 9076861048134287851600) (lf 1433647)) (node (lf 57729796874309) (lf 9298122870339612098590) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 108859906113568) (lf 16577798375) (lf 16577798375))) (node (node (lf 1237015) (lf 3449251) (lf 130849266401312) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 774702701744554008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 7379517379178834346028) (lf 14027432137) (lf 14027432137)) (node (lf 663601) (lf 108857557303323) (lf 663601) (lf 663601))) (node (node (lf 85837127663780156267462668) (lf 900809546141335580) (lf 9076870031144286797860) (lf 85837127663780156267462668)) (node (lf 106115288719541) (lf 6420178592157042720796) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287234073) (lf 9298023803242437673012) (lf 53332287234073) (lf 53332287234073)) (node (lf 139104664527069) (lf 747675606019473422) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1237127) (lf 3375405) (lf 8560117993903508357140) (lf 1237127)) (node (lf 57728185999397) (lf 864786790463569966) (lf 9002947957855609290808) (lf 57728185999397)) (node (lf 869299194305118384) (lf 6641602572536254922782) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942187) (lf 85221680873486) (lf 942187) (lf 942187))) (node (node (lf 1450125) (lf 3490127) (lf 1062939679260966944) (lf 1450125)) (node (lf 97318524477583) (lf 954875276826345539) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772246155) (lf 1008901980485435432) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 891802896575283236) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615582834823) (lf 734173610880778264) (lf 8781397866791225835556) (lf 100615582834823)) (node (lf 9002839869819446395028) (lf 7895981166252251250712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135158293) (lf 7896125292435443646508) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662549) (lf 1099008061853302892) (lf 16443662549) (lf 16443662549))) (node (node (lf 999886538786652302) (lf 89620801191966) (lf 8560172046994641551398) (lf 999886538786652302)) (node (lf 516139) (lf 1008892084880736284) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 7379562420672666271798) (lf 1810643) (lf 1810643)) (node (lf 3162371) (lf 8707601871202370748430) (lf 3162371) (lf 3162371)))) (node (node (node (lf 109961364422788) (lf 3424565) (lf 1044917583901622294) (lf 109961364422788)) (node (lf 8633859947400709554314) (lf 918833290969448500) (lf 1044942872669519940) (lf 8633859947400709554314)) (node (lf 46734412161093) (lf 6715425577628246376478) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 738675560972320788) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7748434236364146507923) (lf 3293529) (lf 1062946276330831904) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 1008923970718318659) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629957) (lf 954868679756480552) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 936839992360697894) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31338296188951) (lf 900803493190197272) (lf 8707691955289546227748) (lf 31338296188951)) (node (lf 135802102669491) (lf 7896017195049270280216) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364884) (lf 7379517380278345973806) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1684411689229533238) (lf 738667310608580620) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 10625756967207516209176) (lf 918841536971112478) (lf 7674674293757002055728) (lf 10625756967207516209176)) (node (lf 855787295240175770) (lf 7895990175650529263644) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8389369941) (lf 9298167919530025418806) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 8560172033800502018062) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3260687) (lf 8781587005880947834894) (lf 155655)) (node (lf 1400995) (lf 1008893184392585246) (lf 9076626843361478115376) (lf 1400995)) (node (lf 8389140541) (lf 7379508363183486566428) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 9298059838636526469184) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476787339) (lf 3408183) (lf 6493992586751244533782) (lf 11476787339)) (node (lf 59926672416781) (lf 1008905279020490804) (lf 8707908145663846449220) (lf 59926672416781)) (node (lf 117111747322053) (lf 7896017198347805163550) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 936833944576983060) (lf 7047258149) (lf 7047258149))) (node (node (lf 29139004497941) (lf 3473755) (lf 891813885987192864) (lf 29139004497941)) (node (lf 35737416605737) (lf 1135030259721961539) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854109071898132620) (lf 954873077803057192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 828759098861748272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 48932092846101) (lf 954846689523949592) (lf 882795692824231972) (lf 48932092846101)) (node (lf 135802102669479) (lf 7527091320773662916632) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 7896071250339426730030) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880247) (lf 7674593209172499939340) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3473693) (lf 81369766297620) (lf 1597587)) (node (lf 8412526040113556504708) (lf 109964249595944) (lf 8781587024572645507120) (lf 8412526040113556504708)) (node (lf 16980091037) (lf 8265006121918684200988) (lf 16980091037) (lf 16980091037)) (node (lf 778271) (lf 8265096218100487585864) (lf 778271) (lf 778271))) (node (node (lf 11610988677) (lf 3408193) (lf 9002803823975835500566) (lf 11610988677)) (node (lf 130304812916909) (lf 1135007169977540662) (lf 8781713137456840015942) (lf 130304812916909)) (node (lf 1035937878814244998) (lf 7822320294045380313118) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074085041038983332) (lf 1044920335768289302) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108257235077) (lf 3285391) (lf 1044943972181000224) (lf 117108257235077)) (node (lf 16308953267) (lf 6346391613663047041048) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 7527055302971760164908) (lf 1712209) (lf 1712209)) (node (lf 909361) (lf 1062950677531951160) (lf 909361) (lf 909361))) (node (node (lf 1269899) (lf 878296495806578716) (lf 9002947946860493013028) (lf 1269899)) (node (lf 35737953558569) (lf 7896125281440327368728) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553853078) (lf 7084369478396991160372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135256306679992) (lf 8560181039900245147660) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 11074183301) (lf 3260709) (lf 747678907909849108) (lf 11074183301)) (node (lf 1035923583015338118) (lf 900827139401121836) (lf 8781532985775163473976) (lf 1035923583015338118)) (node (lf 12819226783) (lf 9298167905236374257692) (lf 12819226783) (lf 12819226783)) (node (lf 106389051217826615441096736) (lf 738675560435449868) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 11745222791) (lf 3457353) (lf 8707908120375079010326) (lf 11745222791)) (node (lf 61026184060943) (lf 1008913531800387648) (lf 1099008059235991640) (lf 61026184060943)) (node (lf 128107132035271) (lf 900814488306286632) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 127553751547936) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447049751) (lf 3416479) (lf 1108013059601661984) (lf 47832447049751)) (node (lf 134702322573461) (lf 918817891967893528) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 7379562415175108132908) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 114359611883600) (lf 16443662515) (lf 16443662515))) (node (node (lf 990895282651873428) (lf 954852741669879836) (lf 792724799788285990) (lf 990895282651873428)) (node (lf 12416639129) (lf 7526983236581629083676) (lf 12416639129) (lf 12416639129)) (node (lf 778333) (lf 9298059832039456702516) (lf 778333) (lf 778333)) (node (lf 1139544861982818492) (lf 1044913185855111182) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13355835527) (lf 3522861) (lf 8560181044298291658772) (lf 13355835527)) (node (lf 3154485291) (lf 954870335063883822) (lf 8707908139066776682552) (lf 3154485291)) (node (lf 106115490054320) (lf 7895981169550786134046) (lf 106115490054320) (lf 106115490054320)) (node (lf 1876163) (lf 882790748645785614) (lf 1876163) (lf 1876163))) (node (node (lf 1204243) (lf 3473749) (lf 936839987327189024) (lf 1204243)) (node (lf 105015105872015) (lf 1008918479804039244) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 954862082686615592) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 90170356072484) (lf 8389501005) (lf 8389501005))) (node (node (lf 118209782210711) (lf 774708756306296856) (lf 792723700276658212) (lf 118209782210711)) (node (lf 65424767508519) (lf 7084333434206809341976) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632900) (lf 9298113870836938735660) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549813) (lf 6493920523659648335884) (lf 16980549813) (lf 16980549813))) (node (node (lf 53328528793629) (lf 810737553727979550) (lf 9002902911963730853926) (lf 53328528793629)) (node (lf 94905178124558540946620442) (lf 7084324429206577840156) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 7527172402059630149686) (lf 1826971) (lf 1826971)) (node (lf 3285391) (lf 9002758783581515202574) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 9076861011850404134926) (lf 1106053)) (node (lf 24741763391493) (lf 94568939094056) (lf 8560172052492199690288) (lf 24741763391493)) (node (lf 4094009373) (lf 9297969746852769595420) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 9298077853035035983936) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740957888517) (lf 3522871) (lf 8560027923010472411158) (lf 24740957888517)) (node (lf 90673421184014633310388236) (lf 864791194952532022) (lf 9076861041537218084932) (lf 90673421184014633310388236)) (node (lf 8412670172896167502018) (lf 7379517371482252951582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 1062934734143586324) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801187861) (lf 3375457) (lf 1062950674377408544) (lf 46732801187861)) (node (lf 11215908654132681343016) (lf 6346382606463792283672) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449747527) (lf 954875276826345512) (lf 7449747527) (lf 7449747527)) (node (lf 909359) (lf 96767425839152) (lf 909359) (lf 909359))) (node (node (lf 84628054252200188107210772) (lf 1008895936929988632) (lf 9002893903664964468772) (lf 84628054252200188107210772)) (node (lf 105015642742935) (lf 9297978751853001097240) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426780905495) (lf 7896107279136445759534) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 792710506137124876) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 6125057704176870785044) (lf 2483134469)) (node (lf 56628003282983) (lf 117660831105064) (lf 1071953475720118320) (lf 56628003282983)) (node (lf 4362592303) (lf 7896107269240841109532) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 9298167929425630068808) (lf 1827031) (lf 1827031))) (node (node (lf 13758734477) (lf 3178821) (lf 828744800714293270) (lf 13758734477)) (node (lf 130303739076749) (lf 918839888039215168) (lf 1044949469739286608) (lf 130303739076749)) (node (lf 44535120453701) (lf 7896125284738862252062) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 91269867290656) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136348821) (lf 3482023) (lf 114355115524128) (lf 117110136348821)) (node (lf 64324987412517) (lf 7084261376612771282968) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 7084360466799689891884) (lf 6510223433) (lf 6510223433)) (node (lf 7315726385) (lf 936856485035114564) (lf 7315726385) (lf 7315726385))) (node (node (lf 51129505521677) (lf 810733699330375708) (lf 1071946878650351652) (lf 51129505521677)) (node (lf 35737953542169) (lf 8265096191712208519192) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603545) (lf 8264961099116549947444) (lf 48934106603545) (lf 48934106603545)) (node (lf 16376463544) (lf 1062926485121859596) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 1543626759) (lf 3211559) (lf 792714904183635988) (lf 1543626759)) (node (lf 31338833174565) (lf 1008900885470511148) (lf 8560181064089500958776) (lf 31338833174565)) (node (lf 4362592289) (lf 864777994169024542) (lf 4362592289) (lf 4362592289)) (node (lf 123709958095056) (lf 891797947766325260) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 783713206178758790) (lf 3457357) (lf 792723697592205344) (lf 783713206178758790)) (node (lf 61026049777679) (lf 918844288233209928) (lf 9076870070726705397868) (lf 61026049777679)) (node (lf 14027399365) (lf 1008900880973791272) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 135250333057056) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546408279848181766) (lf 3539325) (lf 6494001601647080685604) (lf 84023517546408279848181766)) (node (lf 134702591025317) (lf 1134990677302902808) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 8265006130714777223212) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415221) (lf 1098992668690514000) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 18144022421519) (lf 963877533110681628) (lf 9076590809066900946982) (lf 18144022421519)) (node (lf 12953526425) (lf 9297870667660967264284) (lf 12953526425) (lf 12953526425)) (node (lf 761883) (lf 9298077846437966217268) (lf 761883) (lf 761883)) (node (lf 16510599358) (lf 6493992582353198022670) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1253511) (lf 3457327) (lf 9076861015148939018260) (lf 1253511)) (node (lf 7181033515) (lf 1135002771931029550) (lf 891820484265033796) (lf 7181033515)) (node (lf 614467) (lf 6715398556030482104350) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 85221681332238) (lf 1892547) (lf 1892547))) (node (node (lf 3422740499) (lf 3424599) (lf 1107976775717404704) (lf 3422740499)) (node (lf 8781505959783715651750) (lf 963886881576763476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 900819985864507432) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824868412175078228012) (lf 1107975678689460260) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7896026202252887867526) (lf 819744752580083736) (lf 9002803831672416895012) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 8264925054926368129048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726246480931749908) (lf 7084360467899201519662) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461493) (lf 936825693675978764) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 35736342732825) (lf 864780749256523806) (lf 1044926379995103270) (lf 35736342732825)) (node (lf 1548443) (lf 7895981168451274506268) (lf 1548443) (lf 1548443)) (node (lf 999920077649821850) (lf 7896125297933001785398) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3350935) (lf 792711605648752654) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 6124994653782087483412) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 98966985670696) (lf 891809489148756016) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 7822239228152575868956) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 8265105220901695832128) (lf 14832738461) (lf 14832738461))) (node (node (lf 9887797121270128132100) (lf 3309881) (lf 6789149499130388987926) (lf 9887797121270128132100)) (node (lf 97318390292621) (lf 918834384642531382) (lf 8707800060372300988486) (lf 97318390292621)) (node (lf 8412670172895966150788) (lf 9297978755151535980574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 747680004065943574) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516071190675) (lf 3309923) (lf 107758045659168) (lf 99516071190675)) (node (lf 12953460909) (lf 7084252369413516525592) (lf 12953460909) (lf 12953460909)) (node (lf 5033746447) (lf 963886874261880872) (lf 5033746447) (lf 5033746447)) (node (lf 7449976937) (lf 1071953478740197424) (lf 7449976937) (lf 7449976937))) (node (node (lf 12416393365) (lf 1134990677303123992) (lf 8707755005684329529380) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 7896071238244798824472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 8265060175009817395246) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 8560117989505461846028) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 7674584206371291693076) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 138549404860456) (lf 8781713125362212110384) (lf 88859811120685952419553314)) (node (lf 4228243487) (lf 7896125283639350624284) (lf 4228243487) (lf 4228243487)) (node (lf 53332690018337) (lf 8265105227498765598796) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7527046286980775231620) (lf 3293509) (lf 9002839852772854530070) (lf 7527046286980775231620)) (node (lf 8707709976289488486540) (lf 954868679756505152) (lf 8707908152260916215888) (lf 8707709976289488486540)) (node (lf 57729796874311) (lf 8265096195010743402526) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 107760394469408) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 1107999865461932064) (lf 7822230218758660702340)) (node (lf 64324987297813) (lf 7895918115857467949080) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223437) (lf 8264952087519248678956) (lf 6510223437) (lf 6510223437)) (node (lf 860241) (lf 1071964473856475204) (lf 860241) (lf 860241))) (node (node (lf 85837127537679366701088780) (lf 864780749122306076) (lf 8781713118765142343716) (lf 85837127537679366701088780)) (node (lf 11511025036863824265240) (lf 9298167903037351002136) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287332425) (lf 7822284277342989189172) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072701) (lf 6493929531958414721038) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 9076590799171296296980) (lf 4764917767)) (node (lf 57728185999399) (lf 1135001672419401772) (lf 936849883469054008) (lf 57728185999399)) (node (lf 4362477601) (lf 1008893184392364062) (lf 4362477601) (lf 4362477601)) (node (lf 942181) (lf 1062934733606715404) (lf 942181) (lf 942181))) (node (node (lf 1450127) (lf 3408207) (lf 936838887815544864) (lf 1450127)) (node (lf 91277957943850287122169870) (lf 1008916280780783688) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 630859) (lf 900815587817930792) (lf 630859) (lf 630859)) (node (lf 15638241481) (lf 828752501791981604) (lf 15638241481) (lf 15638241481))) (node (node (lf 87421443301511) (lf 734172511369134104) (lf 7674593222366639472676) (lf 87421443301511)) (node (lf 6936804533563976614036) (lf 7084324427007554584600) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369477) (lf 8265042159511796252716) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724936101522781667380) (lf 1071984265065775208) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 86441664369572614550798350) (lf 1008913529384468508) (lf 7305793449980110340134) (lf 86441664369572614550798350)) (node (lf 499755) (lf 900805692213231644) (lf 499755) (lf 499755)) (node (lf 1007691) (lf 8265105214304626065460) (lf 1007691) (lf 1007691)) (node (lf 1024065) (lf 7674584203072756809742) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1646725) (lf 3244337) (lf 828744798566613014) (lf 1646725)) (node (lf 11745452171) (lf 864790088998453300) (lf 8560226106682844512324) (lf 11745452171)) (node (lf 1663171) (lf 7895990176750040891422) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 698140415546802196) (lf 1925283) (lf 1925283))) (node (node (lf 12013707411) (lf 3178841) (lf 936845484885409824) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 1135023665269669972) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 1135007169977434152) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590605) (lf 828753599156125734) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 18143619768341) (lf 864774695835664408) (lf 7674674287159932289060) (lf 18143619768341)) (node (lf 93696104730988573316399126) (lf 7379508360984463310872) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704470204565) (lf 8264952088618760306734) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 6789140486433576091660) (lf 2023543) (lf 2023543))) (node (node (lf 10625612834976808796184) (lf 900806791725080606) (lf 9076861025044543668262) (lf 10625612834976808796184)) (node (lf 1466539) (lf 7084333436405832597532) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 9298113876334496874550) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 8781478919489890746382) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3522841) (lf 747678904554356756) (lf 1204363)) (node (lf 810742502000967812) (lf 105557613084712) (lf 9002902917461288992816) (lf 810742502000967812)) (node (lf 12685058205) (lf 7379562406379015110684) (lf 12685058205) (lf 12685058205)) (node (lf 794719) (lf 7896125307828606435400) (lf 794719) (lf 794719))) (node (node (lf 95118293049483) (lf 3473723) (lf 7674638250666331865110) (lf 95118293049483)) (node (lf 103915728511141) (lf 1008906383028650038) (lf 1071965570348023878) (lf 103915728511141)) (node (lf 98531217821732469624815622) (lf 7896071241543333707806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 882787998591647766) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321931657349) (lf 3260777) (lf 1098986069003108384) (lf 86321931657349)) (node (lf 12282405043) (lf 7895909108658213191704) (lf 12282405043) (lf 12282405043)) (node (lf 12322920481182422974478) (lf 1135024762163740712) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 909417) (lf 891813891691561016) (lf 909417) (lf 909417))) (node (node (lf 221203) (lf 878288799225069596) (lf 936838888352776228) (lf 221203)) (node (lf 1515577) (lf 7896107267041817853976) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 9298113871936450363438) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577896633) (lf 882782498684698636) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1613957) (lf 3277089) (lf 8781388850795878055956) (lf 1613957)) (node (lf 100617059360903) (lf 819749701120606252) (lf 7674728341350577111096) (lf 100617059360903)) (node (lf 1581247) (lf 8265096193911231774748) (lf 1581247) (lf 1581247)) (node (lf 6510288977) (lf 9298167936022699835476) (lf 6510288977) (lf 6510288977))) (node (node (lf 9961448981879698046982) (lf 3227975) (lf 8560181045397803286550) (lf 9961448981879698046982)) (node (lf 26941189349391) (lf 963877535526600768) (lf 1062977062656868440) (lf 26941189349391)) (node (lf 57730333745221) (lf 9298167906335885885470) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 114359611818016) (lf 15638257863) (lf 15638257863))) (node (node (lf 17044108140563) (lf 3187075) (lf 135247849783328) (lf 17044108140563)) (node (lf 93091568025196665124454420) (lf 783709901133512728) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101206733) (lf 7822239236948668891180) (lf 15101206733) (lf 15101206733)) (node (lf 13577299093589848621104) (lf 108862053744710) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 103914386137229) (lf 900805692213452828) (lf 6789194543922755797030) (lf 103914386137229)) (node (lf 101717107974297) (lf 6641539521041959993372) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691792317210438565960) (lf 7527172400960118521908) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104597410012) (lf 792711602964267022) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1368199) (lf 3391789) (lf 9002839851673342902292) (lf 1368199)) (node (lf 57728186064937) (lf 900815593925050414) (lf 1044936275599753272) (lf 57728186064937)) (node (lf 869299194305118384) (lf 7084324430306089467934) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106994141370981130044981282) (lf 738675560569667598) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1712269) (lf 3539279) (lf 1071946878649925664) (lf 1712269)) (node (lf 131403519221927) (lf 954875284275494988) (lf 131403519221927) (lf 131403519221927)) (node (lf 1053954476615417994) (lf 1135002771930857512) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 891802894427799588) (lf 16040943819) (lf 16040943819))) (node (node (lf 118207768879239) (lf 711652308504789016) (lf 6789194542823244169252) (lf 118207768879239)) (node (lf 9002857884217955877012) (lf 8264916047727113371672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 8265060173910305767468) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662517) (lf 1108015258624950299) (lf 16443662517) (lf 16443662517))) (node (node (lf 999903581552459926) (lf 107212987236382) (lf 8707745999584586399782) (lf 999903581552459926)) (node (lf 516123) (lf 1134992876326158364) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 7527136373262611120182) (lf 1810635) (lf 1810635)) (node (lf 3187075) (lf 8781388847497343172622) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006739467) (lf 3473717) (lf 1062931982679539734) (lf 1006739467)) (node (lf 1417261) (lf 918833285130903604) (lf 1062957271447437380) (lf 1417261)) (node (lf 97926090784102505085681668) (lf 7084360459103108497438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 747682760227078164) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 3342681) (lf 1071953475719790624) (lf 1220629)) (node (lf 3288719405) (lf 1008923977362178134) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 963875879145439272) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598604) (lf 91269867700262) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 48930482233367) (lf 900827138058944536) (lf 8781478931584518651940) (lf 48930482233367)) (node (lf 105015777091751) (lf 8264952076524132401176) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 8264961095818015064110) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798700558169410289718) (lf 8560027917512914272268) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 303139) (lf 954849988058832926) (lf 828759094365454384) (lf 303139)) (node (lf 1548349) (lf 8264925057125391384604) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 7527172407557188288576) (lf 6241820701) (lf 6241820701)) (node (lf 3260685) (lf 891790797451083790) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p41194 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x112c152c63303bd0a5e152829707f9510699b88bca87f0d4409b543d840205f41b282570292504c11d543b921a2152a1cc5e50a0150de34086d2a86b14648d25433871246a2a18c2c3047150be10086af0cbd4f36235868d0abe120a2d3c475098a4f322d2c5a50bc6169aa16c06d269150ae2a485a28e8b1d14350867ca85315842415427a84a509c0a652ed88e64bb2a10c36b2841052e236849f0296509ea0888c0a84b1ad42c7849e87371b2403084a887330e641f8839aa847013c0e7814aa76f07fc9db542184025052a0fc201058208e4a0ec0bf10a2506e49b8804a83300440078168a82f003c0b554158d5e015411d44a388ea128aa09c8532823249c409540f80ce129a1b0c78b0f1a05b21aec36107d60d72a06c6290c954cd60369334a817056c31885a2a813048c309857ca80f176c0b8c4450f9d05b60b8801902d950163c69382a807080c021821e82f3500c813910b02f241eaa01d403204606048095403830e05ec83b540181ea04c29ffc6070c951c2600f80a125e51c1638486630e094ff6304850a90c724bc43153fb838a03d49794867915a219a9fcc6ad0da54fde13382d687071a94113437d87060df41fe424b8886111c12553f588820e4a9f9c0f502d54fc6465894711ad4fbe21e8460a7db1a7498d421383fe00bc1448212a7d703d409b5227a44a489c38b9222a60f068c98385eea7d311cc3038609092d194e3ea8b9a8ca3194c2ed8650911324f444441c9834207222a5c54b0e954f9e103827300514f961b3823aa7c710ec22e53e185be1c529efc46d00b2127a9eec8471263249c49853db87de0fec15853d9840a1b1c33e53d78d8e017c12353d580b6039243bc93710ed4f4e974891aa7a309c417653cf9292239649e88e4a79b00fc24a448188d612029e5c93f11754f269e493cb21d2093486d53cb84b6095486653c9a19e43ec12890e2a78f079c59453c58bc217b428153c383fe084a9e0cc1f178a07a458c53bf88d61a1425e8480a77b1ff442253bb83562c729dcc1850ac22eba9dbc3310d0e00cc10a53b58d0a12fc36953b38ee21f0a9d8c0f502654ebe22581dea75b135c2fa84eea75718cc22587d0a5df110c97753a98c1e121c28153a78c5e1e6c3e753a5833a10d40a081d4a747067421b80bd03ad4e8621f939f8f061f3a0efc1a303bd4e7621f862b0f9e1b0c20d860b0f8a1b6c09d44f78c564e6a278c4f10b9613da9cdc43f0fa14e662ca93978fe220c29cac7d516454e4e5db87d717314e4630a87c482771f0c3e287450d3619f209ac135002204ea002c00b000a139c04a4467840600f4351834f0449119623383e908c91f8e02484908fc300343f187e089bf1b7c26f538f80d64e3a9b0c7830f9e178c3a5531386224c4a40dc93d10350026004800126c14e3e23a859d0d9212aa9c6c4490fa54e2e34c86d8a71308141c28248a70f1a1c1095385878e1eb29c1c4450f9915d62b985750bdd24d636082488fcf081436082468fbf224444a87df0fce24d448f93818efe195c3695363801200049b1537f864e0ff29bec60f0a0d4dee0248136a6f324fc48d480d8fce23ec2e04007800e000440683b6a6ef03d40b75375924e22529b9c4730406012c01453718a9217ba406c113101a224a9b7c5550b8113f634e84fd092d24ce9b786d2901b250440647eb8fd624ca73ace750bdd4dbe421891ca6db1a940258492a6d7243445b48439282210a9b4c4c726cf1afc9a9536581ee0ff2425c04706aa04da3f7c7ef109502260d38088a6c71a14369931f09054d862e0932309054d7e49388faa6bb11d4252535388ea129a9a4c47526a520b69a4882ca6b714749acc7f310654d5e46a8942a6ab092c36386cb0fa54d4e36684a6a6a31b2c124534f840a092a9a6c0f502d120a63068828a697108c0e3534992a2243a08ec12d023a00a2093c119024e00a20e3c613038d4cb69968b0ca68f11d4255534588ea1b34255534383424cb29a0c2050d9a092a99fc41908c54cf645987fd926e1ff299dc41b08c54cae0d0932aa673217446ac95111a9249645a880f924e203a441c93712491fde3fb8882a66f250445853358d9a0922999c90f11d7254447548db904624423f9c7f311b5217e4a3885e91e7245447947f18fe223ba998c8f3122a2232997c889127a236298ec1a126394cb630b932b88320722994c8b7121a2122993c41726194c962e093239162250447c52d78c2e4b5a990c87d127a209298ec61926394c7e458894112394c7621381c8a6371b6c380531990fa24f44a4531784e20bba98ac20d21a124b63f9892ca627105c22e531187924b6a987c20704120ff2986c271056d4c2e21286fd0f8d4bc621692f0a613229c411c94710454c1e07d81de90f7251c43d530588ee11e42f753038a8e1652980c4750d8a01ac25352ff8dd20a4297ec31f25f709c420e83fca5f3066c30281b8a5ef03fc0c752f5883e048496a52f38392071420f8136a5e30c741b852ef834605640ef52ed8d421252975c84125d324fc42648738fee21ca437c92f10dd21a64a88868a5cf03d401452e583460782971c5490af925164a38944a5c3229496fc951105920d648a8834a5bb0fac1ca52db882a117296cc41d05654b5e0d080b51053108c0e447f58fea20a20e3c1a10246071a96ac1a1038d4b4e37183fb0bdd) (ReplayFast.packedGroup 6 0x37406b8f7b1fae00b40d5807f01294cb686b8555071e3b8c12f845129060eec5a1810f2659533612b93e527a74f4c3695351840a0e449a8542788da509aa65c45108ca33e2125c2050496076a49dd4af22c9205686b81cf029e205432dc8a31276196a1c3c205070e1b2c12247098c2e1c22a30c20528c1530e48888e3928e238aa14c46b0d0a50a2a5cc38f298612aa154c38f055213fca5c8702a9934c2422c54b7a3521e7c8d3457588da52da003cee30aaa001c19a8575234d531e03693448e8b0e3c36994370d06468c8d3874529731b6ca5c54bf857a52fa9c0c6ab270153162358482a9871b14a5c54c1840208eaa42c2010d5e5212a41c045290552fe38791a5297b1b0ca2f54bb8d8e52e638f91a4a90711cc1c786ad27f250dc33f948323454e06491893b270152ce10294b2a96f162424f5431840250c2a5ac723234923be2ec88ef127a2412a59c385266952c634193f8a8c31b2ca3054af8e720e3aa36d31f27f15166074817b029922660cb8898a3431afc25693528b3b11d4035859d0951224635f9434871f22448d086bf071e12b4a1ac47500c2129a49ac6bb0db122468c8889100b63f5c8d0943528b24642448d191071e12b48d088910f42467c8d484b10b0e461401f807d032a0f1c84585a521ae19443218df915f60dac49a9156912346441c784ad2342467c25891850d2e224406b8fd70db250d635d9434912346841c7919f09624614256803f22ee4594a2c86c10d7a455c8d4807d00b2094c1b393e502ea2242a2cd1a1071e467c2589185095a1a5c36c4803927e200a448c84d127e2244a284899807601f20a4c62b0c9d002e00581488e83254444c83e6871f0e3c030838f009a46848c8945900ba017c84591570d721e843d1919f2352469c2c494490e820daca3654ad82fe2012a50cb3129422da2a52c0e902f6158401a8112a947051424f54a1888e076aa2cd19108da01348bb805d00be016c84591571fae0d9435c919f0302162424f88c1124e204ca2c814ea8af1a4ca31544b8ce61c52a13c58f06d2509a5cfc46b11f92b4e2368969a896127a1c7d1a1071e24e623a86bf0996129a3bfc20526691dee3c983988b07064403e438fa34246441c787a10f46467c8d491a70d6a161c3a085832116514c8ab80592892230c48689390ef5160e35a846d00ae5094461890d12721dfc1b1836b22ae081449a438fa32245dca508b9f0daa13448cf9185071e455ca4a9185233e2b4c86b8583295a46a22c1d0d7233e45dc3ce91a70abe194422a86430b8a2e6447c8465128203744588f7b00624f322bfc57f0bba160a1c7d177292a081412483912352161c35a838f06c6091c569917708da23f481b80f50076435ca25849f00a6515c7eb916501861144014896512f20c24989896891fb158401a85c111f223f44a0890d116224e424186570efd2e7e8c894a115a645dc8cf8b9f22ae01f401d9037030e528c3ce91a9295a435aa40c05929012e7e8cf9191040a1b04124807d072200fc01d91a9230a40dc2c38561030e2e745cf85490af6176c2cf4ad382ea06448cf90d715a6455ca5691a900f65292a56c0592953161ca259448a94b435c81b919f22ee1e7432891a706ba190c19a8dc495a7435c8cf817508da08143608249048e0e440a9816123521ad42c3944b093e014c7eb807b15a601d40618028a89722ec49f88f7289552868bb919108da422c02b919f03021624a5091570d720d94a5254a1a952464484594a1233e16248bb81810daa3b8c1028249048e527c2208b4b21ae52ac8b294771fae076c0e78b36a95711441848b9726262d72a26d44d093d52a603d94a0a94f03a42b0814d0b82205445188fea943422c8bb94a10302467aa50d08b232252848ab917706ca1ae402b846d233e1624a52c49f11862304486892710aa204ca2a814f04a6459486b80d7039e3f5aa51d03722ee469c1ae833516ed5286360820504924644a4f908b233e162436082050492091c220917721ae5284a3b916508a2119470154a1a1ae422c7718fd703b6073c654549f8f261692a4ed0372937061486b543382fe435a45fc5850b0e50cc0b74111806203a42b081ab02212016029846d0b12073c24f814b117e002c49b8805017d52662398494a92f467ca4ac18921ad524ea1d849ea923184c0e2548f8cc61c52a46c5e90bca167aa45c4190385522601a856101d2120c0a69487915e204649f8810a90b0d9411d548389fe125aa39c473008a51ca32ac6590cae19542c7942506d251b6461946d0efd0d161a5834507f95206a24943b27c951fea248587289b22ec49f88f728994f9610093e4a8bb0d9c1b2945d235151f64588561128223e42e2547b86a204d2a3cc8b728da196aa3bc2dd0fcd51d63378671005150eea1d88c2a8e713fc24954718f0619f2a37c585095551b64868938a8d7081412447eb8fd622daa34c7930955519e0418028a8cb007c05b544da89a170a9f2c6b727c9518e36d8702a8c30e1c124545f8db61c529bbc19326ed5146a2883b8a8bb1674845545b904620ba3c0c27907f91df60df81388cb71e0432d877ca8b3073c86b5457a88e0b748d285191fad515610086b90475514e3609388a8a3114486b544f857a033aa26c64321ad512e32185c2a89311b435a8587093d511e16f87e6a88b459416f8246a887)) (q (ReplayFast.packedGroup 6 0x2056845919f2866422c8ab88ff00aa09841c786af0402214c25684c5230a1a149fd881522ca09549e99414902b4fec845915712463f5c8cf805526f620529fdd08b22ae23fc4918fd7071e01541308853098a461434284ad0d5e08041b591a926f6459412a82c127a608e29bdd08b22ae23fc02a826110a613148c284ad233e03743cf90d71ef6469c018855f0c864f3499185c4a5e700ec1c7868508d6007c0408f7b0062120e24193cd0aaa50fc8d3492381ae24ea44ac5d907ce22544844853a33e01541308061071e4bcc9bd8197206e214c8b2825527f60154100945928265052429d19f26f6065c81b90d729a603a402a826125e60184a118813124e214c9fd805504c201841c786af040208f41678922a6f70154130806126f64fee1b591a90d924d4a9bdc055233e09849798061071e226403e9037007e46142358685097e5222979c47525e523fe845915700aa23fc256915700aa09849bcc0612346248e32a91a491ff467c845826108ea0e3c8bb81811dca455c10086af04ae0d94a0a8857114623fc49193b50da6461433f84c50b4e15542e092f38b0a162c1cd91a89dcb24ec10282610d9a018412382dd1fae4cd41b1919f211645dc0c08ee5102b46a42c588149dcb081413086cd00c23b9499a51a38e3e0e3a772c47528d122fea3785c0917700d4a14468180c21956362935289fb1aac9e9942087231b6c37f426184c2467ca4e8ee521160e3c13081751dc600ec07a83910cfe1a0c3408685234e468c8c2857708e604cc24b84fd09fe4bca1c8cee5211603d401d805d12760e3c8c8919f0972195413081750d5a11b4771839104ae45dc06e88bf21ae127c45d893f11ee4de42aa86430b7d4de607a813702660f049fd816f0bba176c97ec78b0b3d0e46356839126f24fe2772d19f28660982770c69d28e52b4e10086ad08da4fe448d893f109a22eca51823a92d3110497e4895922a228232ac65522ad216e02f820527ae1b1c17182e912d12016a4b91768e8b0cac09b4655840a0e3c39c871f22ca469416f93d6892b017ca3042a99146215a130c49504c2435c8cf91910322422c2c4838f09721ab45694261871e46448cf84b90d5a11b4130908b0b125132130c261071e46448cf84b9092a1ab4236805d01ea22fca26426184c20e3c8c8919f09721ab4236917704ae0aa4845858929265212154d1772322467c1c784b904c2095c24a803b0d5a3b8c02e80f50caa45941c8893f12364ed49fc94b1286e461433f91a7234611cc154857709fa4bcc9d84391840211b442688bb072208ea32ac49501ea01748bb9191233e0e3c25c826104ae52048d4803b0d5a11b43678723234a01f44b189650d86135444a87448723127c1b1858502dd09868ab805f071e46448cf84b9092a00ec3678ee31dca3b841c8839f28c201f48d484d50b0e512423988bb118224fc49388f7102617042e185f30caa422c2d28b4b100a459413080d710b63f5c86b892f0c6e508c48380f10a2e1762402cb4b00be08141c7830d0e462e5c8d283c50d8e092232ac205070a03d49bb934d048600a431880c1088e07821c8c05f040a0e3c8c8919f09721254356846d22ee0e448458589093e230449388130caa459406b8fd721ae20140e782bd029e0d8c1214655871e1ab423684b90b12127c461890d1242081412f937b0e464ed49fc8027234a461432a86c70e8a46a21c8d17700be467c01d9191071e1b3c77180f50722230c486892126f6459403e935109aa1eac06e84730d4215dc9d884970c2e4bca9bdc38f09721ab412f93b527f252c4a1b8723230a19fc8d391a3234a11cc2bb86db26f61d7c9ec439180be0e3c25c86ad08da127ca24858523520e440b7496984920de61bc83fc912b246c48f893f124e22ec44a849f0b0a05bc1b19450912f06ac04a4495a33e225c8ab8495206e4644a13908b032a25a2a13c38f09721ab42368589093e22ec460893f124e23dc40985c128b2158c1b594b692d346448cf8495206e3b8c4b491a90f3e469c2b194af22ca037486b86511ef6190c0d58baf29222c824b4c38f097251fa44bc495206e0e3c8c8805f28c246a48cf84b90b0e512446089271026225c1b1838528b2422a44bc05f040a0e3ca5d8248892b4644a139157071e467c25c86ad08da435c4b48897071e45dc12b919f097240dc24a91a706ba0cd403d8ce2892b435c1c786ad233e12e412b948123521254a1b91a3290652a4100838f0d5a214ca5f8238a9070e3c8cf84b90d5a50dc8d190d7206e4c7c8c2803f08e63b8c2aa85ab290613f47bd81c5035619445ee4495871e1ab481b919f0972095c98f91850d42435c01f8473123e249c47d807b29ae1252a54c92711f65352a13d191071e45dc8cf84b9206e1ab4236820500be52a484580e90b12509c24f91a911821b2ca6854a9a322435c02f838f233e12e49a894a92351225e1c7919f22ee225c8ab825721ae19443218b4ca9af1554a6ac6430b89534e06b8fd6a99f1b0c36d867c912f0e3c8bb84b9206e1ab4236820500be225c8d486cb299e422c2c4849f11825346493881328b20d8c12454cfa06e45dc44b91a9265b017c9a8531f806a4ed498f9428912f0e3c25c8587289222f446188bb1282243449f87fb1242225c47b85c10aaa158c2b091a7230a1a84239803f092e138486b932d22ca) (q (ReplayFast.packedGroup 6 0x245c32f45d99216176244fc9050bb1227648385d8913724042ec485792121762426c9030bb10f9e45083e6905322741f34809913e0f9a3f2c89b07cd03ce40480f2801b1f9400647dd8fba00323f4c7e900191fb63f6800c902b19cc380481383425242402c6c509451f8e02c9454873711d41cd47df88ea503a1c1c20307051a2e10293d684271a2c10944df88ee137a386c6272745196e12e93b68b8311cc3f1459d88764c4a2a9c6c1271512ae0d0882881fb069407e427d840e09f2123c205048d09161028244838706840e141c5834207120e5c1a10395089e1018226844b080c112422184060882111c2030445090e1028242892311cc248449788e6125a254c47509510ca61048328894f11e42a9421f8406087a0eec1a303b9076e0d181da892711cc249448f88e6123a250c6c90b391276034945289070194a3b438f888a4e9a15dc06d26810986239936c8493185498541e180a601647e6400787ee0fcc1ca40018002464413080531fae0aec02c9157071e001c06b916504be45dc1c2805d040a092436394b4800f001c000919104c201648ab820500a63f5c15d805d21ae07848bb8385048603249a69037090606148cf44838002464413080531fae435c0688f7b000e0aec02c915703c245dc1c2805d040a090c064934d206e06ac0b480fb093a4d447718b0d0b3e176c0e241e1800e00048c8826100b2455c10280531fae0aec02e84a101ea07841b18243019205a20f0c2bb0002464413080531fae035c8b290d708a201648ab849d0b0a120c256805d26a246a41c786ad0fbe07841dc44a18002464413080531fae035c8b290d708a203447bd80071dc640dc0d581831686522c586449d8002464413080531fae435c2418077000e01648ab82050576017424e84a1070a45dc0c1903701ea4fcc06080c9094b00a43378246894308140b680c90485127624e8b4a8907001c000919104c2014c7eb82bb00ba3b8c1c7807d01a200fc01d90d71ef6461481b81ab09662f5c5a294910386341c20f810d19c507860c4919e800f00048c8826100a63f5c15d838f032a45dc003825f1029001e03d838f00024644130805922ae0aec0c89037233e1ab425c931f230a00fc239820500a63f5c02e800702aa058401480c3048500260a88028800f12746844001800e0aec00094b3100900061c79157000209548b294d30576455c1c7800104aa459412b917726f213148c2919f095a001c0ba805d00a2526c81b870d01ba0d8c1158f7b269a01fc01881cd090602fc40188ae80030e3c9bc84c5230a467c25691570d5e08040038175263e4ed481b891d1236250449f88b1109a00248bb8483000200c411c8f7b01ba459416080d11fad00268cf9495000f002415d805d269200248cf8007095645da003c2bb001201748cf838f22ae1abc12b84a10b82455c004847505760174252945d071e095c8cf81e10576064481b800908ea01742528155094e1984338859b007e169c249802909b6001a2e0d157001211d415d805d094a51741c782570b0a4e3c8d493e50cb6215a255c2bb032a0174771838f00fa226401f8039206e46147bd856121ae12fc0d58b9d29222c62250c07d007e00ec8c29037076f12fc98f41e1a30a12fc40940098576467c0049157296645dc2e0819101ea00ec36681e1071e13148c28685095a11d402e938f095646a42c286ab09421b4c3ef891f076e249c19588fb26de04da250c00922ae1b3415d94b322ee128410282bb00ba0e3c12f94448b83467c00491570d9a0e3c2629185095a11d415d805d206e158445d88b1128223e445f4009871e1abc0f084c5230a1a148cf84ad0576204c9c791a90b8200ec07a870d00a23f5c45b8585001215542af8137234e0cac1a8917704ae1f7c1db48b7857603d401d847500ba12ac9f986710ef30304014470d85764e3c8d48813071e1abc342823b299a09548bb916501ae03747eb8f7b00fe00c4386858528f2120e15d80f500760e3c342846b09051c361c786af040211d415d805d09564fcc36281cd234a0b3ca0e823c8b830aec9c791a9071e1abc0f084c5230a11ac8cf84ad08ea017481b88fd0b0a52e2250d1a3234908ee357820127a608ea0f0c36303c21dfc8ab41e1898a46148cf84ad05760e3c357938f23520d9c8bb881303c208c49b1931f0aaa157c81b91a7007603d4a1f41e1895a467c262918505764e3c8d4881306ce45dc1b1805d0942170481b93770b360d8c15d805d269a3b8c22581e08b830aec9c791a9095a467c2629185071e1a14235847500ba158445d88b7116224344a0891711f217042c28779095650bc362870d23491286256919f098a46141c782bb10261abc100868508ea017447f9037007603d49bb80d70942459412a87230da6469448e891b128224fc458884d25e608e401482bd0cee1c5247fc38f0d5e4c7c12a881581ae4592409c38f0d5e0aec0c88195206e45dc12b931e85770e3c40a908b0576013c47f8fd685bb017c10282dd048d0aee4098ee510290ad615a83ed0575204e8cf838f2116204c0278fd7102a23fe102805f00ae464436688ff048d204e84594332116205424a91a90b160814130933506c6017c3668247057a248c7eb893b01ba435c7bd81cf00fe053c05f8813124e201a491c815071e23fe16e82eb296a4592429c4c526a5) (ReplayFast.packedGroup 6 0x162477280011f7619043288e2a8d07387c76d8ee501d61a0c49280010a2200048448651229d1a0e34180eb1dca3b6c06e8e1f0002456c28887a122a1456e0008511211243548ab80ed039e342c8bb8c509c3f3b6c772817501d6000470f8fb51fb646147ec5151a112464c86a91572346073c71591771951453e8c9914f21a9387e76d868300020374288880e925f110c0ed492580be1b041254919925e45ec8a8825522bd1a0e34180eb000224644928f651fa63ed47ec915b1faa015c2c4919f1fb6000448c8fd31eca139c70f8fd91f764664320869327fa38aa8cfc0310d5a40eca20849e924b249449d8001234a0004492893b0d062464075919f0a224354328914f235318cc0ee519fa33e00028d3c5e50c953dfe02f8926924b3b6c000868302ea03ac8cf8925007614440279183232a3de486a91571efe00c481d807f039e22bc45988030ffa20f405f809703f60af413f844d0632203a492c00101d61a0c76d919f124a46962889192924b14448c191951ef2435481a80312076249408851a38b12162c8ce519f8a2242228c8c36504ae33ba47fc68511fd453e0e786411955246648c80611212453c8c384bd23551a0e07586831dca00047ec91911fb61a5c8ccc93b1faa000449a893ca3233ed40ba915b230b3f5402b85890d5a127c460935f0b8619047dd515b9f6a01841cd890b1fc63f341b5858b1bd20f1c1cc46838d061a5c000893b126a3f5a341cedb1dca03ac0008683032e456c49f91770a22422486a9165039e2f128bbc62d03b945967bc90d5035640d28adc0011dca00fc2888f7922ae456c7bf81c50c2e38828adcf7921aa455c81a81ab18611a0e0008edb0d06017c07289271fad1a0e01f80eb03323b7c0008edb1dca1444844919522ea45548cd804f06ca095c341823aa2af464c32090d49faf145428891989dbf15dc9764edb80c24d7249dc0611211243626d80888a273b742f7450da11e073c86d41b3a9821fa442a41b189ce1202075c1b322b60174486801102de05ac22181b101d6242401d803900024b94316893b0a223eea0d9d15b121a00440d880eb007600e40d98000859b1a4c36c41b380ba05bc0b5844312124b9486a862d127506c602e80eb1212243401f8919000103b68aa917504a6458a075c90d007e004402e80011fae455c8ad816b02de110c07580ed1fb63f5449e89270e763f3a076c5110a2a4664493880e81d7073401d8039007e00ac00080eb1eca3f4c7d984e725ca3eec2ed85e5035607142818c2a81d714442868513232a3b6c76f8f79230640d48aa807f08d640ec1008051115e22cc3ee88030ffa03b40758005017e06cc0d882c9059a22528adc07512193f5e02e8fd6a2af01749ae4fd7a6ba3f5c8ca84bd2305453e26084bb2311243602e935d121a000403e81951fa214448ba50d780a20b043578238a1171cec39491b4a0734b7422f490d8002243481c503b89ce4efa81cc05d26ba3eec28890d4a06f0ea46d74fd7896e12bc8c4435386a615e27bfc4e109ce13a48c191970d3a124a48bc4410729243602e800126ba243448b865126ba3dfc2888fcf1fb219046858e2b04a6161c7e6932d1fc53dfe1cf91632326114432084651c093dee3208d0a922f01749ae807d0322243400080dd122e194449dc93b127a144449a8fd91f661a5c34a86411fa615fc2b08e2692773f548c990351ef2145432081ab233230c449a88130d2a389c2b1919a922f4d740008917124e24ea48bc0011efe245c2888fcd1fb63d947d9825703563dea48bcf7f122e204c0e28617092214447e68fd91fb63ecc7e986b904ae0eda7bfd155232a464c81a8f7904ae19040d58f7d9a163dee49f8bd6921b000448689190d2e24d449d4f75813200a2772c53100013b8e07a93f302de110c4a8c62d25c9251e03f81ab005a02540fe883f0ffd250620f81c8927f18340e2493b927624f6288850f1fbd193e304864e92773f5428a9198921b24348c984b7235524de2f1857c925f24bc8b4825322b524be12b825f229d249e16f89238d8e091a48cc919232612bc8c34919897612d48c14917922e40e47be91592356464c0d58257096e2f5a48bc641121a342c618891704ae40ec0d58f7e922f40bc0d58f74901f458c39d9194801b203c006491597322ce40f28b20921b130425a919492171b3425449098d7e12a2483c17b291124160bd94a68297015c0a549038d5e50f2480c051283d23fe35794cc8497068c1254111830a044247ec20526a923ee20892fe91bb11b4a1248d183fe4e1a467d39d09ed232e29593ac8373066c0dc41d1833a07420ebc19d03ad1eee3d887ba842f07fc10b421183fe084210ac1ff042906ee0cd81ba837b066c0de41b5833606d20dbc19b036d11fe235847e890b11ac24248bb87424bc20ecc19d03b107560ce81d483a706740e9423d840208f224fc46d093d08e61008238846f080411b48ad897e22ea447c8ad111d20de4568836905722b4415481f915a207a42bc91510ad231e48a88dc91472454468481d922a20723f6c8a30fd91fa648687e8918724344614801921a200245fc92f119d22de49788c681e724f4079487d927a21f2426c94710991f964a387e49163251c465489b92a2226a442c951110920fe493883e907b24dc41e47fb92821fea3eec93f0fb9197e48c865e9143)))) (q (q (ReplayFast.packedGroup 6 0x177c28541e181ea1de49f9414d85d6248a076c0570ae903ae3ad867c800703b400180eb095a00042e28fd503c21ad47da80571fb2162417484951fc623744609411127a397c02f86c71efe216ca35836328b23ecc01d834b1f7603940bf81bf029a039c09842e981da17147ea86b51f6a3f642c48001000607847e88181127a2d2c7e8805f0d8e3dfc1238fcf05d252ac7dd46b583c203b42e28fd5000603ac0008fd9265a3f8c35a8fbb00be12b43208587101e3f6c36084d1093a51ac7e98fd106c606245d98b9f1dc63eca407d32d1fc6161c02f893d0d8e3dfca358fcf070a3f440c4825f16950a761e1845c81070a7436e80828e131b2c1234689864e152a2dfc2790cf903b649780ec870315dc24b42e38cd61bfa076c0eb01da203c3444083810609f2076c003101e17148ca81e105c603b48ba42e38d82435402f849d092a23da076c1e10006017c407800101d61c242e291950d82091c15e90d503120b8c076908885c716fc407800101d61c242e290d508a206240f08003232a1b0402f946b048e110426891831dba12b41c58fd705c60e041fe903500763b8c5cc8419082a500247bd0890496073c0bf91a3166d203e000873b0b7d1a268c984cb235516fe001805f0d1216fa384d1570c82132c86d46898002000c02f89271fae1716a6380028b7f4d148b14005887a118a001c0010006001439e8fce8a1b1db42bc4003925e000a11ec6bb28bd053e344807f00620a1c04b933d0901000e000800322aa01848ae400381d600140f0814f0996458c160919321aa00048ab8003211205fc076c1cf0ca22ce48a88b6e800703ac00281e1029e132c0769163058213448c1919321aa0144256805d0a1a061481a93f326ee07341b18389233a1adc11e884f10a24cdca0d80bf00064f348d7450d80ba03ac26584d12306464c0009157000a12b41c0903500763b8c9f980f526ee264c5b7898f08860394a3382ec8703158401a852d08fd03b68c990d50002455c8ba80ed03120e020a7c0050002053c2e281e1000a03ac2568001101e0184262870911ee14342df930a8e13017400280eb095a0004262870911ef145481d934704aa1b148b64709827a0004985903a8b8b001407584ad0002203c03084c511fd0e063288b4c83c301ec075414fa2ce1cec8d5400581d6053c26580051f9a3f540f086b901d6132c7ea8fd9095a00047dd83811f6a16247ef891f093d0e0600080eb1fb23eec32084d11fa6132c7ea84ad00ba23dc06e8f650062139c2e28189030a3f447d9937707024fcc771838925ca3f8c2ed85e50b0e140c71b45c580ba397c23f85550ac23ecc01d8ee301ea04cc4c7899317521c24014447f8b8a4c8c23f48f782ea06447d980350ac2171447c88f7266e4f2c9e694491fc21e747f1400581d6053c2658005125e4552002c92f00093f7e320817f0b85225e01a807f09ce225a002c051040203ac0a784d1099612b40009193230601dc03d807101ba43548ab8f7900fe00c42738fdf212642240bf8005211e4f348b291af8f46466a002c03108d622bc45988b50fba1ff49af85c501ce00142aa81a9026545968ba9089233a0e649795093a7e603d40b784432331423e9e6879d23353f7e7bc8031206a45942b08095267a11fa7c1c44507f9053e0a792fe923f4d7c460414f829e4bc2482c60b0f7d1a0e1f681c8829f0004030814f22ba3f320a7c0610002053c7ed872122fe3f7a1bdc37b02dd053e0308001123e053c28a93470d8a46ba0a7c0eb098a018425680010d06241406e908f2076014428a93470d921b1484990df237a3e0c0bf81cf06d6162c7ee9487029d423e03080dd08ea423c01d937701ea4fcc1c092e5268e178c2ed85e50ce200a404483ed039250049d8918d86a215e2847c06101ba11ac02882010a2a40ec9a386c5207e3e0c01a88ad00fe22bc45987dd0ffa00140808533211d45c63208185211d24160758061095a00040ca819700a214549a386c90d8a40fc84991bd06d6162c482468381d6131403086830001423ea3e88ac8a1b423c286917121b545fe3629346a2e305fc8adc64122b5247e07584c500c212b400088ff80a2145481d93470d921b148de918d11fe45fa2dfc04f0d5e1cec8b391610d0a4ed427e823b123e45c49af879f22de157c31f85c5028a16fa985c73b22ce458435780510d0a4ed41db823b12360d8c97490d7210e4ddc81852f383020da42c58b8aa36b112c8ccc63325c9457628a93470d8a457281dc515268e1b148da4ee5a66e24749da46838a2a4d1c362918c81d73b94075805f0d0640ec03e803912164664000503b81d6017c4858683000201f4015803f007200ec288919523063de47ee84e700fe22cc3fe916501293f76018903a81d703ac772d2f312763f54000893d126a1a4c3988fdc925f144400040eba5e624ec772868301d60004288892ea5bb4b7465481411bd14b760a28143191d24be8448edd22aa435449781cf25ba05fc8c952f3a5e64bfe7ed873700014bce76d92f18002144439b9194a5bb2cc4a5081db0456110c5c2492fa5ba24bc976cb451a12050c62852dd968a34240a28ceea34b0b0411c519981ca511c7eb5185807e45ee34b8492a2b72c948bb8b4ca2a3111c0ed514f83b6110c22382429c3f106496a4925887a076a341cedb0d063f540758fb51fb2) (q (ReplayFast.packedGroup 6 0x134c8078fb1259a00c403f868503fa087c11186a325a24f3499b891d0a324fe4967825f04aa49ac8fb834910b507f6356928f1f6200c48a480ef237600f4964827f03fa089435192d1279a22bc45993cb0ffa03b404990cb035206aca00906e83fb45247d8928f01de46ec9648095083a0adc1f982bf08ce0d34968906f0afe070c2b281fc857f452491d926b08ba097c0c484511685084695581f7251e01ec03880ef237600f4964809524763d8429384d512121a648fb822504461074108926b04a6144480780d122923ec4174818909ce2d1a108c1f7251e01ec07791bb2592119c1a692d120de15fc2b28511201e03448a481c31f6207f60c293ba83ef13447e692cc81df025491d80ef03ee036495e81fd09a21cec96641fda59207dc06c92bd01de034404a820b056a48ec7d8828304224aac25a81fd21963eec663421180b60254262865524764af439492ce83ef03bc04a923b03ee432c02e82bf257a133c10892ab1f6a133c9b34211a01e0afc95e80df1f6201fc04a923b050600bc07784cf03ee432c7dd805d007e4b241da92cd230a138404b8801109208447e7807c876b1a1c46884b9058b210c48e93f8857f07dc865900f01de017415f85110a2a24bc95541f781de403c0fb92bd057e144495580610a2a24ba15fc4c511b907f609e92c9255616942c484b51aa907de09e900f01de082c96480952476037c2678fb1056a4524141817f039e06b483781f7032e49ac12c84511892249466241f7964e2d640ee91770c622d7c2d88b5c835b073c03f8283005e013c0ff80e90356024c3fc87ff1002200c3ee883f109202fc32c81f706024f0a077c1ff2592025491d928f03fa432c077825b049a096496691f724d6017c0d680d901be134c8078fb111321e8c027807f20de4b4419b8922835b07f486592c9251e45240bf80ef012a48ec12691f700be096c96686c128d60d8c12382bd04b249ac01b869104164af425d81ad201e03447d882b505d20ed414184e700f6354a0d6d2c90c8212ec0bf81cf001620e445781f91fa253149e681a920de1554968819728f5002e02788031022002c05f40efa51e4b240d6806f0ef2452494792c901de41bc2b081ad00f600dc04a923b1f660a0c7d880df257a0afc7bd40ef835a065c07742bfa51e4b2483785611a0e181c2bd81af8bc6192a0d6c1fd21964b240d692bd112e1d120d6c1fd2196082c96480952476037c7d882b522920a0c0bf8b3c81df07f4865928f006e1a4423581ff2592025491d8f5f1ec649ac0c0883b257a036406f900f1f624524027807f039e0a0c22893c31082211440187dd0ffa20f405f80f101de024c04b81fb09ae0b1415f81af035a18dc44a483b83fa432c964926b03024a3c04a923b09761d1403d94cb22911d1696481fd219602541da80d1201e45240e7915a876b149c947820b24763ec415a82e90506139c5ad41fda51e4b2404a923b00ba3eec7e987451f62034406f900f22924af425d86411faa49ac22881891fae20ec44981fd03f606a40e687ef20de06441da47ef806e1a447e8833111721fbc10a43b5a8024d34195836307693f5e04a923b1f7600dc348933710863f44a62821520de15541958fcf27d53f560ca92bd00ba025491d873b0a224b3495584cb00f907f6228818903f91d1604a923b1f763f4c02e80370d224b2414193c3108a21243fe936b0e8a3f44a62848120de1554273819127624af40d480d9012601fc8074fd384164b2404a923b007600e403a906f1f620ad41418b3d030a45227e8c56129893f3e0c8819524d60cc48374fcd812a48ec2678f649f77096c1268259259a47dc24e926a9f6b3ed496642ab8556087a7dac723125d3ece34893c3265253123bcc4bb097e12c495e877925993df69668f658e764af2484c6c10d3223e6a358247044a25a4111489782fe4522407c6a504491ad620b845d0b870fcc15b434b8d4a088a04ac0e301ae403c95e880f0d6a41bc06b900f2592038c06e92bd22923ec40c281ab0c82144495585c30696432c04a81cf0ffe20fc0fc45c381ae403c47c80e3257a452406e8fb125921ad483781850356190428892ab00ba0d2c04a87ff26be3df444b819524d6095c2e192cd0b0a242244bcb19127e2e8204ac6b520de03747d8802d01ae403c03f91490356038c95e88f9112e025494784e1007e09848c2849123764b34409825117ad3b8e0bd893381da1624460c80d118123fe01e821e8cb7196c343893291f323fc47c492f8caa4b3a491c03508d603a400694a491ff12b496484c1096a4b3444892aa8d6b4b2406b900f00761ad4865819111fe4aac071891f8a224af247fc05d01c601f41a5d2bd01ae403c25684c509964b341a5880e8d6b1ad447cc0e325791ad635a92cd01ae403c28892ab11ef018449c46b581ae403c26086b511bb144495546b58a4e035c80786b5101f47dc7bf8515259d1ad603086b5098a0d2a35ac229027a226435a926a8e8b1d1496692c9097612c495e8779a6d24aaa3a2c4bf25911ad61cc91908b8b04842bac41f0a17185c96a434ba57a4a3c964834b0e7648ec34286af0da6247499b8fdd01ba3ec2282c037298a08542aa8744869709541288257247646ec935803d229245c4837834d01ba035c10f8fb1201e09fc018807f09ce3f7499e809685d7221c1b842e98a0a) (ReplayFast.packedGroup 6 0x157c2ca51a78dca1b9c8d38dfea8bb1d34a2e51a78a7e182405791a6a8fb026c014547b8bca141aa22c7d718654f960f293e5276e51149b154778d3a52624a6c85712994f96a1393e4a8e70cf4a37c7f711d14f960f681e527c9514e09e8398a6bf4edc9af81e503da514c9b193e5a7ca51a698e87d71c5d519e3058c32a8a74d7c0f29444a6634cc41b854458fae509c9bcd45518654d7e9bc93b726f62e441e68db3288a4d7c3a6945d28a6381aa2ec4250c161f0aa29c75328a54d7ea22935f28b3381ca2ac60b28954d7e1cf83cd1b6651149af9453a5fe3802a20c4d709d94d7e206831d288217f419e887d0ca225249af87baa88b3814a2294518faa381aa26c1290af94d7e29f935ea7f710749b1812127f5512e315864ca88f1b9c2765445884a4d8c30c915aa88303fc0878c1f2867108c9fd5431911220c2a17c6a1092550a63638244a84f108ca175379a76e50a49bc9427084650c2a14d3b726f650a4a17936f2866509aa1fc54d01f950f611f80c705d950de41588e8a86750bca18c1e5078e304aa17c60d22b550a6a148b9103da2e829b1d363183e07b46185429a8520f1c6f5542983da509e1e38ddca84b2ab40f68ad6a84302aca10542386da073c168542183860adc158811f283d4eb631393aca83f1a7c112541d862e4eeaa0dc43f0c5611843cf87cea82b0f3c23052cd882e0c4496654138a921682a08c0ab2639503e6f581e718254ff64a4887d067d0dbe115836ea7f702ac0e153e5815630c29ebc4d70a41469e8d38506a7a704a41ad53c186da073c16c53bf80ca00a29ddc3cf08c94ede18b930aa76b18643ea8ba2a617105c98553a390de222a9bdc17503d207ac9bc93a326f54eb605e81d8a6f74dbc9bd860d1c094e9e035934ca7470c5c985539da6b214829c4c439270f0f1422e537ba6f2456c9b75379882e108c9b7d3c126de07bc0f28b30a6df2e440f18c98a6db18b4977536383ce0794702535f8dce37fa9aac31d0456202443782d2a68310e49a053518872106c9a0c3c508c14cf620d92cea3ef111c8fb53358c4e051c24d935b03b146be8d78520a64b041c0dc532387ee0aca98fc5490af14c4e22e83f305654c2e21f8462a5ff18ac8de52f3825e4b52978c3cb08c94b9e3b387c2a5b723942b3528f81224a3a968c7650f854b3e18a92cd8876118a964c49b0b2d4af63068e1ea55718a4326528f88fa49ac8c884f0a4d710242fd80912477043c0de51f7819225428dec6070c99130e24d84c2a37710fc30684190392038423151afa6b207628d1c6c10489467643988de903320640c55191917e209a8bac6c9286945c63518220a2cb402c89c81cf218145764a588bf09e5456e05581c89033208c40c5157a22e06ac83043bd88720ef496d5155808e087a8a8c69904414526306932aa1ab0f3c865c0e308c9424e21c83c308c120e63488838a11f06449f95089830e158401a9325298941be34c903b807a088a81ac2591071403e49d84cb02c201f249dc4cb12753f8e03192e69fc303dc1944fdf84fe0c3a7edc2d710de20227ecc44b0c661f3a7ebc62b0f9d3f5603386549fa71fcc44e414d80ca05327e7c6af0da5225614088949f9b1064230466d8cda512a7ddc04304453ed6160830e9ebf1a947af492f808e24ba282c6910a093ece31892e49f63003c11247478e8e0ca23bec0410ef9002e0e7800a9efb01a49c44355808e1a8c1aa82249ef723b42c8459b8b364d1a7b2c6871071021604284de9ec71b8413e4f5f8096526276fc0491dbd2d0e27988bf11391ace3599430925f1a6448fc34d044908561998214898f1afc26342158d1e08520d8c6910361133626686d89213136437148dd8d6608e21b2c39906ca33ba263c4c70fbd22e635f86d8912f1b3412342ab86920aaa41ec7f9012d20ee2738d04907300bc14193c2902301541b294c0900715ac3a2c8e5113d18de3518224858b00dc25982c5042903be18f8441072d025607787450992025491d86371ef91eae2ed85a28ef319849a94745812a48ec07780610c6e3ed232cc41d261918de47b80ee83fb02bc17441f782aa03f2077c0ef2556034406f891f201d03be0fe80ef237600f47d881f7044a107432c41f7a5924aac31b92cd09721ab40fb80ef237600f435286a3251e4b443d58031279a22bc9e580ed076a432a32cc1fd012a4c3415b92c9255618dc96684b903ee03bc8dd803d24761d148fb8659201e03647b2474587e60fdc02f824300fa091c1df83970cde054c9f3465984aa0b0466b463783ee4aac07791bb25921a6431b84b5257a036480786d90d76146496746379ec203bc8dd82bf23ee07f401e8699044a10740fb8095247618dc807805b01a201f48a482b707e64c4432c926b08a2094c67c46599f6245240fe841d03ee4aac07791bb25920d340ca906f0386432c2d281ab0b1230ba31bd2ab1ec203bc8dd82bf23ee1ae40fe803d0d32089420e81f72592025491d82c111ba4af406f930d2292335ca568253219649ac1dac05d032a01f215fc03d00be2422108c699044507f68a481f7255603bc8dd803d043e088c34c86a303fa01f41e687aa83fb03bc8dd8699259a1ab496486a5251e12c404a923b00be017402d91f72196403c16094ac83ef4aac07791bb007a4b2404a923b1ec212b403d81f7251e084495e80d901be))) (q (ReplayFast.packedGroup 6 0x182c0a454cb884e4b5227dc427263a13ec9c854bf815a0712a5dc8bf106552e621f9318a96f1b2c12254b58ea60cf2a59c6e52945506e20d860b28361f0aa33c60d28cd52b620d9414a947106c3e2549d88325052a3ec6290c9a17742d1540f8c1a512a98cc41507921182935c0650485452617f82670dd6024414850c784ce02f416b500da18e073c80650d5a90225225fcc53f0ca10d8643e833a85a30d845e291a721aa0f3c0ce846505f20c5421f846107d60ffc20c841b082a45245fc843704ce49ac6858e2f1b8a1ec4374820d07aa0a3418e885d281e21a43c6839504520b42935c1e70faa30ca5fccd9103ce2fe28ddc121038546be34f8222a293355c0f38be8a1ab0d846f4d0d50ca1363605e8d7185ae46742904d258876528a677c40f24d61d4c415894f29352e1630691bb029125fe3a48fe0919f105423043d58e822174146436186c22f148d388cf03d625fc1ea841926824b3c6778cd71a1610d40a0826705fe18349558d090c4a02f4387931896b3431416b43d5a34e2f141b088cf03d625fc18483d492ff10649a08d3d1aae10d40a0860d22924aac96780ad1aaa34944bf8d5287ab2f1446781eb06c210649a091a716b207241ea8deb259e02b49558d7d1bce4b746f4843712ff189405e870f09ae14b48d743d5883207245c292d501fe022c9a083ab028225fc1ea92cf015a36446b88d8d25560f2c0b684650a5a0384856542388764ed61e5846087ab10d4133822b07aa0b425c2c6e50dd21bac3e280ad1c450b4605e82d087ab21ac436885f111252841ea836c96b307ac20c93410c2e18643068e210e0a37ac71786eb259e0eac0a087b108223644133822b10120c746e283cb216647544e0c0690485233e1b091a716b2233c5d093b5168a10649678b6905fe4d045c281c925aa270404580ff284625fe204897e919f1064306914925aa022c07f88cf16894c6698c82d6919f2d644e09341170a0c244678ba3082225fca11cb7727fb0f2ca58497f863a0e8c106833929220a4a467c97f12f6233a4e0c6e50dd21f145d14361978a469ca5a94ad08ca0f2c9fe949d06c22d6418489c0a7431a7c11049c1963225fc4bd8465079610fc467862b0f9e2e8c8de879f173a04d43a9810f20a90d865e294b5234e52b423283c528fa0f2c9fe949d03c605045f489c1137a102410683092966508c619843b0dd213dc31587cf27421c4c38883610cfa421c34f90a2a96726f44e088cea95b52d418a949d295a4d04a59947d07964ff4a5c81e317d227044de94b6a97352d4a5983cb27fa52b49a0947d293a0c545ac897b12fe52de20488cf284552d6a5a8b1903ce2e82a5ac1e303d630c2a59d4ad296310fc23054ada93a0c5417c83e907fe106c20a93fd284651f4a568b1903ce2e8431594af8f1a1f3aa56d3fd03c62fa46198bf92957083421b82670dd20a3442e8869017a1c3c16b54238746508aa4ecb4503c62f5aa3ecb8503c6304aa11c31d28fa078c5ac8b6928462e8aa3ecbe918662fe4a11c7b104ce0bec1158808a7fb2ddc0f18c06901310d40ce8829101222244379422a6330764862c83510e13f3620c934098e74c6419d4c518c0e4aaa5e2d1a7293a32b4a3e8c99178a314421d8c729d2f0c24106828d07c60cea639c7d519560f141e583cf0c56320459887cf237a1e7c3c58361194e32a496e87530b5e4312628cc6108221ec4639826705fe10fc3ea8cab078a0f2c1e7862b09ee323c6408c5116621f3c385843304560e1c3c5836126aa4b7474b4bc5a93a32b48d38c610dd21044a3e8c9918a210fc7e687d508c232ac20c84150c562f1464087cf237a08343c68ca7191e1d4c087831d27fa1eea7e6c43f0c0a3f345e2549da34e3184a4e840f178a1024640861928fa326420d92e6a9530884351869f0f8d4d0e0569342a93b52a4655949d28fa326420d93910de21bdc30a87c313f227d48d387650eb61d9c653867d19024d04630843f0f1211843e783cf0c5e31441108b3102da08342dc92dd211952a6a3e8c9913f227d4467549da8fa32644fc89f5194a52744678caaa93b52a465391a718c25274a3e8c99083610fc230839f26820f3c1e58c8f16623204628831d03e204341068bc506721864967887f0f8a31cc43186e52941529e30894a6a9531844a3e8c99294f106c96854a58bea1bac29b9486a9470c5498854a184ce0bfc148549d8116024498e8bc4a9371bb430087baa92f109c3e25495884e071aa49c33d292321f4430548590be21eca42547da8fa1f6c655548b8a860002a44c0ff0ad1521e26b84f2a90b0a441f1833ca9071a6ca31548191ca15aa9bdc7e91141469e9bd91a7290232ac0f98bc50846456c30c87d9195952068d3937b28fb18ac326860b27f71f5c65653e58db61a6c37f429d88720a729bdd1a7276e32629afc31708c5469e9bd93b726be4f945c88aa9155a469ca3e93fb28ff108c05581c3022a047c8ad85df00de00a49f3942101ae0222a3ed427234d517626b889a8c9f14fc3275459814e51f28d3d363183e51740ce862728b2194429f8dff09ae180c3d88413234e1eec97f89430c56380444d85450a8e380c3c585a30b3e057c9b387aca8bb06743a6945d1c0e1ec430287b90ca2149c29f92ff0f5237fc700877709ae189c3c5878d1c0637742a381471136213446488ed09da) (q (ReplayFast.packedGroup 6 0x3c240d98e810af615840bd8989130a00a20d9c1a5034217842f58133231a04c209fce9b00aa0d9c78886af042e3c3c40695351c960fec0d283ef034e11cc9b9802905623b4c017868704a204fc4b184c515a63c2a09fc055040206840d1897b12aa26f452289f5011a04fc0a081b2aa6b12b425f84c11e123c3434e9528901b3c3c1b38f11101a3bc4a98d5312a6712fc40055318ff21abca9686d3115b247499b88ac8ff309443fc480d9d363c4401f803b092a22b47848e811e3222d425f856102f6162c40648ad807e00ec78488ad1d0154be3358702aa5b1a143438f0900963b4a355c6ab0da554ae10c82b0aa5313e424955238bda1784a9343679c9617b40d285e1034e548c1b3802908e63c24a948f0d0a06139c7878f0d0bce1784324863f15cd54a60d381a52a460d9c01484731e1211d47858f0f0962068c2698238aa4f140c3814367aa46085c1028ef104063b4c1f783fb056219dc34981a503420fd42f083f90e021f0c3d1879d0eca1d9c78383951e3204e41b38e81066229c2a24ca0503ca2b0a3f1c2051de2016435c82031da606940d192e9279603b4a24849f1d363c642c2817307120d8c783824f0fc551d60d281a728e9549628c8e62aa4700fc10b8f0f1e1200ec7408e4b0bc217ac2b0857b2a463c349e284e7097601dc70e55238d26179c2f584d30db21afc35e8f0b1e32167c25885871c49546e3e18704aa2b1d942be44cd834608e61688eb0842f08e410b84cd100300fc78444cd842e392c78a8239099a0a243fcc03d1da513362f085ed08f6142410b8e4b1e2a13ac11c83ef07f60adc0d08beb00763a040d58eb0842f08e41f783fb056e17b42f087331cae00fc2848f35007a543c26680771e86085c73980d91e96139c2578d52842f3d0c01e8eeb0d2207fc01d8e8f08d600ac0d0807f00a63b2c0d5809300ea1fe44008b0f0fba21240818216899b08e426680770ca9468603b8fd4899b1ccc7ad84cd0e663d6c8d09514835b05dc0d6551583461c8c7aa84cb147b0b4476549e580fe025a0a7c4eb029d08e61f783fb056e292c11c44cd8e463d5211cc23907de0fec15b81a507ea069c266951b2a1e29244f282f305de08140148a3d2a2a1c7472c551589d6548a51ec4731cae3cd4273951493cb543c0d281a7147a27947ad82c31e06129610284a493cb28f40d381a3019e06940d39521040a00a423989e4aa4711cc38e8f36aa1f548ca878e56aa37133411c83ef07f60adc2f681a507ea17840d3850908e600a410282ef2a3e548451e95232a36395aa91c283050e3baaa90d521058e0b0478255218bda179c2f085eb1cc20b0c73a551f834e068c06744cd84720fbc1fd82b70bda06941fa85e1034e068c78a8e4b1e2e3b4ca9082890a1211cc014820505de3bc451e82cf019e398a11cc3ef07f60adc2f681a50bc2069c11c8f151c96547c76982892a42141c28484730052081477886710cd2283c12884cd1e2154867698289034a069c52484e909d63c347848473005219a42678492aa3f0fbc1fd82b71495547677c82c11ccd546e7248e431c8e0b041428a3c949706940d382230406199c0144a49834a069c5248a4b005127960d18a4b13ca02f473384eb1c8554660d281a7141e2844014551789a25446a88825b04aa3b42a88cee9049a3c0211cc73307de0fec15b9511034a069c72b8f03047200a41018eeb05060934507423987de0fec15b95111e06395c0d381a308e611d479a8f4300621ae402c95171dd60a0c348824d278608e442055178cce088a11cd2e9234a08e4a278e72aa2b03647a555118bda06942f081a7040a00a423986670a121ccc72b951104463baaa88c4731e6a199c36382831496139c7a595111eaa544e26986d8aa23096c5084a3d834a069c51e8a3b0051543e1428e46aa1b050c0e953b38c2210849d948c18b0e2304a24550b812206eaa84c47908ea16828c8c52b0bea02440dd919129f5541e44488a8aa0b1b7c2f75503840e081417655018bf24c92a7fd31d008251a2a7ec27705e553ee2fa9486a9f31d843b7867c82cf110c318816703bd53de221815903b553d6318815b03b953c628e94ed8fe623c2a65c63102b6077a149c44302ca076a147c29307ae0a3aa40c99326df07b44b051a792ba07b44c74bc58c261d94a784ad5a902233217ac5fd0ea61eec9e7936285a32f1416882f5234e2b54315936f284b183432653638a8e16bc2b5515d8c024574a4d51a783d607b45c84ad59c0a07a45d042f585a22f148d3942526c60bd40f68ad4a92f1864a4b54698c32532a56ad4690132029456a87d729da38baa79c61929e3109c3e154e588060bf4a7254ef8d46089aa69c61929a50bd617a8e07155250949b1931d01320294a76c619299604540378028a9d71124a74c78b0c5e1f3a17ac7d51c090bc617a83f305e153860918812a88b18bc3c585a2a377107c8dd51a785a22f148d3944503ca351ca2585f10c1237fc3058e070c0e3804a708650a9cf0beca72c2670521538e0ce862709ae226c2ad84f4a9c31bb43d88091081e0674293862709ae13cc46488d3117e226c415894b037a1574a4d494d89ae2532a6fc54711355116168940f28895376091857aa9b7183495545578aae226aa22d455288a307aa6cc62b29af11243e854d58c1a4bd2a69c12129955346056931ca99b) (ReplayFast.packedGroup 6 0xa0c84548ad9ca20a0c000483b8d820b3211bc3fb07ea2034360824705e651ac2f685e1040a292428181a50bce069c41d88ad00ee01ec014864b1352260c49e89dd03de08da4eecebf1d76143c766493d9306068c55989f3158e079c49e49a987de0fd49c349838342068c4e2899f13ae26ec0f6893d8a563afa456c80d0d820b3410b42f5821a0bd2424cead04b23aca41dc4cb0fbd2036424880d109224f41f783fb13060ac409f8e592a2220ec45689a9147522b62628fd49077212409f8e8713060fbc1fd82b1127a3964a8885ed0bc2140c7a788ad1c8a3ad476384bd107522b60d281a7115a26a48d08fd5005201ec4dec1a1034627724d4c5ed0bce17842f58e4f0506144a456c1a12a3200ec8d08e851da6393a424c3ef07f6260c1588e87027e085c1fa82ed148a22b4a90823d2a2226a414189bd09fa21249b58a3b1fba547251dc03f2a3126f673882c11e0126a676882c11cbd22b609f8a4507ea0fec176893d07de260c15881a1115a19c451d89a90506024476e8a6310a64f12456ce87027e29141fa83fb05da24f41f78983056217b40d285e1034e292428188ad1e9e12b401489bd2a2233041418ed9097a3ba24dec5ed0bce17842f589bd26ce2b3a524c1a5034e11cc01f8028915b3a1c09f8a4507ea0fec176893d07de260c15885ed034a179c2f085eb034e140c7a780291492544445684cb159f2b3c77d48adaa2217b42f385e10bd64d9c4568acf849a144a524c07719ad29161fa83fb05da24f44c18e87027e393c7248e431c8e09341608475034a069c4de8a13005126f62f685e1007e140c03b8cd70a52336249ece87137a2b3c1fa83fb137a0bb42f68f3907de260c1588e87027e178449e8a450a062b7c2738a49231a0a0c03b8d5294934c445244a4587ea0fec176893d034a069c01f9475005219dc52287152a414c46141918d8a22397a522ca5f2a2e284a49ec1a5034e12bc56f803f28ea00a433b87152a4228ec141893c937b3ce41f783fb13060ac4743813f042e17b42f089bd101a39648c68503107612dc2578f32907754440d18a4500ee0b4441d8eb4948b54440d281a7148a00a28c6d511034a069c01f8029231a2916522931127030a0ca8c5311aa2206840d1807b1d5a27764b189a103c62772522c1a305a229141418eaca31b12dc25a8f509cb3085c36d83ef07f6260c15885e10d26515c9e28701007e13449689476901b0fec1fa880c937b39649e2873b1caa13444de84b51ca539662878e5928ae3d9639d8e549e730fbc1fd89830562085c2f685e108e6199c33a952695bf14447334acf8a22390a4c1ce87034e06949b985ed0bc2140c101803d00523d3c09f82170346260c72684af1c8a0b4403d8e450342179c2f081a31ca6192c3208a299326275c0f18a089307069c0d28203007a00a49b9869f13063be401e81a10bc217ac75a8a2908ce3ce4112834d1d0616040d589cb0ac63cc2514ceb507de0fd422e8f1b04a611445104983834217842f581a309ce12bc4e289fd159e01ec4c18a2903c63abc12a82531d8e3acc497857b1d8639e42b08ade9e9f11d41f781a107ea068c7278f2b09ce27144fe8ebb0356078c0f28e8513062acc0cb845c9e33080c01e80289d0f3bf4728813f034a06842f085eb034e3c6412a824d04a63d240008f2104064dcc01e892f08ce00a47978e871e9e16042b289cb03563afa78cc217034a06841fa81a703463afc78c82030d3e00f401482251346277c0f181e512ca4c445104f199ca204fc1fd83ef056200041418f192a313cde0d081a313c226940f189669e33068401d8e871da706ac5e84e8183ca0c3a661c3331985392e727850f1cb12b4e2878f3694471d6c3a549f588a618fc68049bd83460b4472249858f42168a4bdc69307f217ac36d867d0f461e843a548c18eb61f0a456cefd1df23b4427382831aa52036177951e9003158446047f99a9e2f9c0f38c5e8fc74ef404b46ab8f461f0a266c69d099913f612d8f64899b13e4a3143678e7204fa11dc1a50342011c09942398db64f6209fc3671e223c3c09f8f071c96085c1fd83ef047608e4101820505623b4c778802f0d0e097435784fd14461b4c507891d1236024499b87e309023c2c2628f0884733c3c09f84cd1e0e0fbc1fa8eb108ba08e2266c3671e223c3c10b84cd047712fc4009534847306240d281a700f608dc03b8028846f06840d1895b12c207944bc413f9e1e0d9c7888e4b042e06940d081a7027e08dca9a82391e32065474d823b1d6212540cb8ef11d0206ac27e802908ea273c2c48f0a89fb068410189a105530944769423b86ce3c4409f82171e1e08dca9a8195034a179c2f581a72a1216840148eb104060fbc1fd82b10cee19a410b81a305a2131426495228473065478881a5034e3a6c11c8029040608147698ef10d0e094427e423982ea11cc23a8f091e16015c46081970ac23a0211bc13f1e1e0d9c78885e70bd654c47789461032a168c11b84ad0972242c7854237834601e411c413f9e1e0d9c7888217034a068c09f816b02d20d8c1c283891de23c6411b95330ff254b445686aa846f17ac2f3859f08ea3c643578585034a069c0d195350052080c769868704a208ec9c080510552398ca278236827f3c3c0d281a71d3620344aa8473027e00a41028ef092ab06942f085eb034e))))) (q (q (q (ReplayFast.packedGroup 6 0x17c03082a912aa04f42f385eb0b4206cc162824d00052556089806100b6394a11bce4f06ce013409e85e70bd601f411b80d11cae0aa426585a103660b14001824d12aa3c3a72bc5e707ea51843e74e4f86ce013472b807d149208147274e57827a179c2f5805b00be018415481130f4216a40018e53049a3bf45678e609ca73c345678e62855354441544e4f89a2545c154cf1105523bc21b3c04d0d3e22bc1b3822294c7298c73149238d861c521b3c2af27aa04fa026c9ab01be038c09f807100be01841b3869f044a0d34026436787de17849ed83670d261b643d1866b0f861c021b3c1a312f654441688f111de228f42598e50809b037c071813f00c2017c03880d913560e7c2f085eb0d3e119c112858107ea0fec176813f009a04f40d085e70bd61684162820106ce3a247878e6f1ca63b0c16081ab02ee2c421b3c32b06ce39ac7958e851c9e01fc491436783460d9c7418e7909620b421b3c589034205ec11d8367163d39562f585e10af6179c09e85a1134e28f4728823b1dce09447a84e519e82094476e4a3d9db2094479949a79d1a094473e48af854646ba162c5eb0bc215ec2f3813d0b423bfc77d8ef91cfe08ee2c4856102f62eb210bce511e96085c11d8eeb09a63d54162825b01c63c52162c2171ca23d2c2648f4309a63d5451e8f3504763bac34884ad28da085c7288f4b09923d0c2698f551ea628f479a823b1dd61a4401b84ad034a0684a628fd10aaa3a3c01d813906560b1211dc03d042e39447a5823b09a63d5211dc203147a3cd410b8e511e9606942f385e10bd6069c2648f531e8639547ae85790abe22bc11d8073032200a47549509134d22be7288f4b042e3d4c72a8a3d1e6a13247a186ad0d0a080c25681a507de0fe40d381a31d1e00d47e888af279603b4754805d0052199c112835b032a0f040b44e55842e39447a584c91e861ab47a98a3d1e6a1a1425684671e4e0d5474783b72112095c2c385891e063d849968ea8947b085c72884cf1e95085e10b8a3d00b639ca51ec217147a01747544a3d817239547818a3d1e6a085c0078e511e960fec1f783f50346037c0718f1505da0adc76582c10696073ca878c5a9cab017c10b4a3d834628f410b80611caa3d0a10bce51042e3d2a72ac4b11ea5085e06f80e3042d39467438e731cea3b4c72a8e57008a13140308e5080db06940d3820500da00a2769ced30a4e17842f685011caa395c1fd83ef0342069c01c80dd056602da769ce551cae034472a8e57034e010c0d28ed3040600a423a8f189da701847a1805b1da53c6673a8e729da714447394e879caa034472b4e559caa39cc045805b01ae085a72cc1a5034e3c6272ac1a5034e396478185150a223d6c7a184750d8a01849a984cb1eaa01dc01482031dd6395412889bd1d953966045805f042e3dfc72c4e758a223d0a72cc5151eb511fe31f847e9cab01d403d8e51a8ea4d4a726c1a30a2214bc1688eba9c97079c64d4e499a022f740f28c569c8726ac03089fc95bf39c425b8e6a94cf2b3c5334ad3834a069c0d182d100ee01ec01489838342068c4c189b712ae07d44e94983930625d40f189ee930707bc8d3493d8346260c49e81ef2901225e0368896959f14542888f4494cf17b42f385e10bd639b473a850f1cd5298e73882551cc1292e738880d1e9125ee7588ec704aa3aba089c01b003a1aec4bd400d801a044a271c4e3113522b601b8691115a20e2522c2d113fb29144fe84b3097e3cfa522cf2b1e6612e479849fd94963d024e2c6670cd200a24d5c69d007e133ca9449a78b122bba1b3ce4d1e363ad40d5834d1d0504fe1b3813f1492269a09fc9c51caa04fc1fd83ef0406004c10282b11dd254449c049a7938a395411b813f042e0fec0d283ef0342069c4fe80d91ce229147638a6313560ac47748a6705063a344d3803b005126ae1fd81a503420fd40d3869f007a0894a3a802906060c344d589bb05da0ef4a354a67aa223ba43638259035a3c947be8ea694c706940d381ab1d1a00ec01484750cce3d0401d86db1e6606940d085e10bd6298c03e8133026214f42bc87710dfd298e0d1807b05a2292e2588f50948b271472a823701b239c410b83fb034a0fd40d381a31d8e29140d58e8d007651d4014945f13be0bb40e781e328d63a9c4b28161211d29164e28e55027e0fec0d283ef0342069c4d18029007a0ac4774828317a127f64e28e55027e085c4fe8a4b07f60fd41798a449497036411b4a45938a3d5c11b80d9112e39c428c8f4093fb3d5c79983fb034a0fd42f085eb034e3c0417782c313fa5444129869f007a0894792802908ce0d347ac85811d1a159453349fd834a06840d38bd3142a00a401d8ec703563a324e2c237042e179c1fa869309a61b6435d89a98d7a1f4a456d329090120362888f40846f203411b86c70bce0fd4a57946a846f08dc09f88ad1e9a1c8c7a448ad901a08145248217034a069c456869f007a0894a3a802928d611d41de89a9138a139c72549c588ea29124d4c4750bda178428181a1034627144fe8ab303ca2772456c13f101a08dc45685ed0bc208145248503042e0fec1f782b11352292c366807726a5292e2f685e10a06392c52284e700ee354c25784bd1e8129165698f2a935306940d380290cce19d438148ad84fe28ec4d488ac947700f452549a99eca) (q (ReplayFast.packedGroup 6 0x18402f823700ae068c1b384a90936073c0be8b3685530fd41fc805b07f6017c1768061001e013407282af0552144c11e8a668a273bf479082531e190abe34f82af04450fe602b83f5009a0fbc22e85e70bc204fc01c83f900fa12b406f823b8c92068456986b104750fe609f8039138a51d440681a5034e144c014820507f20aa2289c13f00ae0fd402683ef08ba068c23a80df00f60b44289849b034217842d38641281a1ac635881e503da275a358c9bb03ce2b1a320c9cf03ca2afa2d3c5e1034608eca068a028a2701342898f1e846f015c0d281a700ba04fc01c880d046e0aa4102932d149200a423a85a708ea01740d285e70bd6068c2cf816a8b4f068c03d8a44846f017409f8039034a068c2d3816b02d201f43c982368b4f017409f8039138a51d41fcc07b0db108ee0d081a300e727cc4cf81f31411015e2d38073047601740d281a300ae081499686c11efe2924767946b059a3b3475a86b106c612b426582371d863aec0b5908f0b0e05d45cf8e78847701cc2d3823b009a0fe402bc0571d5d0fe6355803b034a0fbc0d083f50bc20fe42f5820500be1b04524946b072e1e741ac8579027108ee02680731d22015c757820500be1b0452482cd0996066411d45a780ae3abc02f804d1d6204fc406884880af01347598253049e015a289c5ed0bce17842f58f0b027e0964406851289533a64129824f1d361aac74a43679df6094c78541b39dd2093c780414b8296097412b8ed082973b5c1288ef480f3097c12a8ef480e701347598ec704ba097c02bcead0d563ac2026c5e70bd6068c0268175032e06540398079040a518452485a3029601ec48589fd05a23a4475d8ec31cf23ad476780571001052e36083c728d501e602681950bce17ac03c814b130a24ea0a5c07300f211d472c804d06ce0aa40d984a90296068c03d80e305a212ec25f8f48895301cc0268195032e179c2f085eb0d3a00fc26285a728ea15f4254879f0b4506ce72b8ee6829728f477c407980e601e4089c0d101ae04fa03cc073009a01e403d807528ea0b3203cc073009a06540cb817506ce044c2568079036626ac0a588af101a04fa0a5c5ed0bce17842f586411d2a397c77485131cfa3b9c76880e9039e1624357814a8c8317ac2f0857b0bce16847388e570c823c0474c8efb1cfe1ab407481cf0b12052a320c1a31ca2269c1288a3d1d4e15840e78589196906ce0d281a709aa4dcc56f4113809a0d9c0ca85e70bd6168403981a5034e068c08982d113fa26ac9b980031ca2395c25a8e4e80e701340d1807300be25541b381b305a10d9e4bd8e530d563ab20d9c04d00e6016c02f806112aa003c0cb85e10bd6390c4fe8adf28ee119c2be411383463abc7808efb1dfe12e4168404d809a0d9c0d9805b00be018402e8e991d36396c7508255022506ce1b3804d034a068c09f803900fa51d406f880d117213440d9864102d605a41c482368c8317ac2f0857b0bce192c7488ea31d3a3a9473b8641277122e61548f7d1d2a3a6c12d8ea6901b0abc51d4367809a06940d186ab06ce22e474a805d02d605a41c480dd0b0a0d8c7778e47101a3ba4071800113063b9c26082d1098a3b64a3c8fdc9307179c2f5859e917322e4026805b00be018402e8e5b1d323a8412881139d4e044c28c8eaa927b12b403b8e75138a1c0c18b893d15a522e60268367101a22e41c781a50bce17ac0d181691d4e094474c94610efe16a245cc1a5034605ac75382511d324d141028a491d3a3dfc75581a31d4212cc168898305ba22e24c1c07728e922e628c8e5a901b1e842f383f50f9d0d9e355804d034a068c748805d02d605a41c483851d5a0d9c72946ab807a22ba1b3c5e70bd608dc1b3859e846f179c2f584cb0b3d013602682370cd6198c355800f007e068c03b82d10db24d4c4fe46ab809a003c01c813f046e1b6c0718ebf0e4a3b3211bc04d046e17b401f85e10072003c09f80e30a063a0a1b3c69311710b162888e5c8477179c2f5813d0b4217842bd8ebb1d863ad411d8e78846f01340078039027e00fc2f685e101c601dc06b83170626140c11b86610dfe0d9c09e83f507f2068c3d1879f0ece0b141e8436787de17843e142c5873a1b3452589fd05a23afc75d8e451d863ad402b8589233d08de026803b007a00fc007813d07de0fd41fc8247059a08dc34d835f07a20e743c9839b1caa0b1211bc013002a0fbc2f0867d11821bfa026c13d0bda0fbc2f0804d06ce08dc06b880d00fa0374a3a8e751ce63a1428189c50dfe1c0c18986ab034e069403e94750bda17847428503048e277401485e70c96260c7298eac93bb179c2f0847528be2774325893c938b06940d389c49d0b179c2f085eb09a2292426285a10c96081400189831ca539ce09e85e70bd60c5418b82471ce63a0c9e284c50b42000ca2f8e4f159e39c2741c3ef0bc21c14381869b0f8539d60d281a70cea19dc0144e738bda0fbc2f084d10a061e8ca8d4adf95be393c73885111ca23bea738ce7104a2398256fc5e70bda17842f58001231a144a406c06100be08dc06b8367009a17b42f385e10bd6068c0388955101a00042898ead1dd212dc168480d8346393c72982d115be203412884b71df5395e7a882511dfd394e75782511d8d393e77e82511e9125562f383f502261e843e9423786ce0134727823700b6) (ReplayFast.packedGroup 6 0x107410d876b06b100260ab80089d2b1ba4133828c816b02d474a4eff8eee3f6277ec44b0172466277dc151287d3be60a3862508b24b840ea4ef58a925022066c1a506424bea065c0cd01953bc67f4926b237d3bbe11590e49dd7218c4134ee9817246a2773c069048d3b8631992ee8237046c09580289dbb189c9d24e738c1e39ca45cc54711713b66217843118f123f636d82b280cb23f403291989daf2294769d2df0e193b46330948e9d9b08ac8df4ecb84560e9c8df4ec787ee0fb41fd85be9d872ecc0a38b389d7f0fdc1f683588197032c0144ebb83be4c1c0b74eb5971a37e40a18c949d6717f43dd4eaf86461d2a756c35906b6011c1114eab8dd2357a754c3230ebe4d82753c6010c0a30e2752c32100513a8e5518ea1874e28d274ec76b0f4d3a6e20e92fb261e0c8c33e4e9994be384a5acc70d086e2d6274ac61703953a461778e8705e53a3e898800104a2439a2dfd30f0b7e0ff2746c431085a3252744c04304213a0e2178e829d0f0194a354e8584ca0ae2741c42d1afd394e729835e9cff4b8422c4e7d808a125a73cc01f02dd39de8e58e7580be090a739c4870a0139c6043827c9cdf3f6449193aa9cdb0d0c1fe4e6b8e16399e319844b0fa5399609781ca9cc71c4c33e49bd8c2626f2730c7d71bb5397e45284589cbb1c2c9d5444388860ff252fc41f14bd396e0a38e598c4a075272bc1290afd3956243857e9ca70fdc15c47918f0e1e4433e4e5191462192727c41f25a9393621a93349c8f26a4a3f42a98d720aa2481c40f2321015602a89029c8b10f49af490b8c3a242a17ac40d05e9390e2a494dc99b714aca7d4cd783e2540265ac6252a192f4e2059324836300bc0d84b9f806a3f421bdc0f906f5067e02891a481e7067c0794adf881e284a424c42110911df6209877c95a7106ca58459b8d8a166a567c05d211d299e208949a94c7108c8ad4a5f8c264bca155c0430555292e12a90d6949310f44a845058832071a1a3c3470a090e0635083808697012c1a54a4589a246121c1c04b070528f621f939b299e1f3a51dc43d2995284e301950a93bb180ca64950a938b18b432649bda5aa0724040811c82e318ac0b849a9815646ea4d3c0ad29c126160d0896893071e341cb497ba73207524aac41f038d003603f802d001924f6312814303a9242e2d593029173135c2fd85d8915f176c2f1876d289921263b387c09023106c21e9414901b0bbc1798081277d200620e932306b11df630281ba8dfb1e2c3d4464b8c2e0722320c6fd272117b631387cf0f9610ac385939d03ad17ae3c4947086eb1a6c11c437386ea0f6c1b945a78c46151ca7885928a2701040df94650ef9141607b8746855b1a7c156822287f34cdc4218504870301241c042c589a22242157c05d01ea06440b742a981da50ec408414b83ca3832089c113009a085c1fd81a107ea068c16283f900c2017c03782ed029611ec4fe82a90a260abca908b3f17a6078c625414b842e0b141fc806102963cfc7378f31135614447a3414b87ea0fec10b82c507f2017c176806f00ba0184026814b13563c247338ef91d3a144c160817f167d052e2f385eb0b420fd41fd82ed009a169c79d814b1d46162466d45a7842e12d42608e6b1e820aa428a8f4487f312b41fc813f28ea037c77093530b4e3cfc79d84bb1e55169e2d38f31096a3cba2d3c4b1095e3d1a289ceb51d8612c475d42c587f201340d285e70bc2069c0d18513027e037c32582c505a2397475f85a7005211d47268ad68b4f068c1688eb11cba0fd4102950314be0b0475742c587f206940d081a7034601ec2d3802908ea268c4ef8a3503ce0b122d3c3f5040a540c50989bd1d5e39741608eb08a270fec2f383f50bd6068c030807100be017403782ed0b42335c9768e9b1d320b0472d42af80c20aba254c0af0dfd12060a08e9087f3003c01c813e8297052c78642c59d7e0b1475d4367806e1a449e142af9e163c5c02d95248553006c00e86930db61aec33e85e707ea4e7a11dc1f303da2c2a11bc1e7162d06ce342848082973bf41608e6c80f30f041e6816c80db010c157404d809a085a02bc6c705be517a026c1a300ae08dc168804d1076081402f8a49269227f2026c3f50bce01e4355806d009a052c0d98693046e24d44d482cc846f01b403c86ab00ae01342f385e1046e052c0d984d309a2192c2f685e101ba01ec0388503127908de03c805f095a015c11b85e70bc2038c11d4237809a0fbc1fa846080db01e402b804d034608dc7bf8f2905520d9c168806d1e3e038c2878f2080db11d403b806c86cf3c9402f820514923c6c25f8f2285533dfc34986c109061b6473284d309962b3c7904237809a08dc732811380b6044a11bc04d00f21aac0a58f250d26015c2f385e101c60aa449a8237095a01c418b823a85533c8428a8f28846f03740718693126a515c26893c480f30fe403783f900c2017c02d804d0a2608dc531807906ce146478282571ead01e679280791e0d08de1fc806100b6144c02682371cca3c7c28c8f28846f179c11b83f900c217ac15484d3059a1af42d4805703460b4402d805f095239841298e628a271b6c02b83f503460fe402d83fb00be0bb403082370bce17ac38a89230d7616a4289807105a1144e1fc805f00b6298c15489ab00c201342548f251e3e12cc78d44a987f2))) (q (ReplayFast.packedGroup 6 0x5484680556982ba08fc1cc5567a1464e848435565a80645540e14ec38d261a6c3d34eb59d863ad2a94c4352a51558e38a939aaac31a4c98d4e438c26390aaafc61303914dc61c683fc9d874dc476153dba7b633d467583a11a012c163eb8b04aabb184c2bd530388960684213930f2605556e058811f038555662258f2f29d205ba3a4c6e705e90e361c68748a8cb10b4a3242979fb210649f7844b0c66077c1c48f4d236a4eac0d0874907fa021c14b81c329d24ddaaabc7a12791555671787d71c09523e35d948eaaa704246e955518412009400d816b0739553e19483fcaa9b1be43b187c08197032c49152f983464c3c97c48298de220a23a4c0f90e920ca2a57d4af2775552e18e9431886a50c2aa4d10f2742434291dc40b2475551e1068d00a47717fc91d5545833606745e655438c2215e2059c617023e02ca9e9c76d27a555063fb85d8aa7f10f4a4e40b5884602d2a9ec74d0f7d54ee0e5835505614f563a693d4a9e3041ca784eef87463bbaa9cd17127421f020c5c18b03a954de18e93d4aa6b100419e55338b160752059c0b3038954c66bb83a11afd54b60869362aa5320c44448f28aa4f099c20487e4800b10640024f29863a0e9479447bb881a1eeaa92c87b06793a561d2833c865f217c3f2832f05190cb613384110f62217c3f2832d1d29548e7558e3b0dd635b2755c6e71d5554863eb8d2091831094460551f874239fa83ac14720e9547621283fcaa371364491546587425192a8cc2b12a2f1b6c34f86fea7ab102c9ea4e8584163a129ead3d5289d3c3e22581a3261e3c3c3e255118f1650aaa87c3a506e13c3e3798f0eaa1b105c9a0550b8816066c43c88810e821fd42e68bd2aa13102c083943f17a51e6e3cd942aa643102ca27932128e14efe9df87c0aa0f0c9c1ca433b863a0ceaa81c57b0afa1da42495501874a0ce2a7dc823289d53c60868c3e8c8310943205309a612513a968c61125a151ee1f1831b28f54f5608793d4a9bb0c941cb54cf8eee22ea414d4810bd50d861b08828a9031854a4054b58eca1ea2a57d3ab05c246d2a4dc41b0f85520637b87630f7d3c862228f2081d718549c887c30de21bdc075547f87d60e5a81cc7650f7d284ea508eeb142510e621c878d2071469e11480b905d90b968d38824810f0b94043547b872a08a4169547985da08a41b6481d903a220244bc32507f9010e15980430d32089216cc75d0a950b5616c83dd05a91dee3c981610ef6225c2d254778d320ad2a3ac74d0f515196a3288baa8e3043ca5a546d8ed21d747315465aa0e1162a30c7690f5d513e20585ff021e06e272dc4351cb551363c486d8901f012c407543f904a21f419c5431828e18941b8943103a950eea1d8daf07622e32a1dc3ab07462dfa9edd3db1b5e0eb46f153db87460e9c6dd53d5a6420cf29e2c7690cf9253e3028413129e1df29dfc2b70566010c31b4f579eae44321a8c42106a211823acc43b0eaf10849da46578eb2195c3ab53bd88060a32731c7111cc50a462018290a7733ab43e0539f893644929ccc82b11e93eee20f81211f7646ea791cf231bc62e641d58d00a0ef0eac83b538785be5012050c277014224329c0c42d08b14dee2da8e16a6e71a6434a835ca6e305140a08cbaa6d71a6c380536780d20bc29afc207040a0bba7c4d20322be0a247c45349a8620db29a2c3572342088a99ac5490c1e121c2bc53258cd61c020b2c16502c600a2991d31100d20bb2988c2f305da4c1e363946aa60b185478f4f638c1e4dc21a8c35129e5021e0438f62a60718640d094971e1e1b6c9d552f98c2a4e443788f0ea5e708ac82052ed8aa217ba935c831234f206c0c74fbba3423eec1ab51a5888a52ba8d0c3570d460d6a8cfc41f02560d7402181c288870c7c22151918ece53ca8c6c2671fd125ee31285af12f5461630086e70f753ab61ac869f1d59062e418881b0315456e7758290a2631a7c98d42358fae3692119c23504664dea873c62311aa23ac86bc5210ba61652847c7d71ad9422e3eb8cbe8a03183c2805089904a206c0c64fe98e1e2d627e8c82710c623ea145ceeb05153efe12e91c8929f20ac4a74f65904e218c1474f61827a063a7aec63326090d461a894689eb317fc7ac4f5b8bfe10147acc10903713d5e12890e49e9f016c02f82ec9e1f3f649d586330d863c3a1a1c41d06863d3a7aac10926c53d4e00a802702651dbe20e876f0df21f027a8c41325f11d7e2a787850ebe3aba4bdc54712f50e4e18f8392929f253c3dd4f4f85360ff27a6c1df00c64b927a5d0e31f7e0b3c87f4f4987ee0ac240cc41310324be27a3c88510413d1612e90cc9e870c7c3c68394894f129ca824f4180ba05ba79fd429296e1f3279dc2f305da1b1c79cc05f28d53cd6917922b0e2e48b2799c0ff06bd205e44288169d37112474d4f2f8f1a3f62795c5af26053ca60a083709e4f04f40ef4e658c26399215dd4b70576090c03485a49e4b179c3e74f239e460ecc1d48cf49e472e341d38b4c80cb18cc22580649e1b3c346fe4f218f361f4a78fc42125cd3c6e202840317e13c663b6812982520d7274dc7130e223a6a78bc78d280e1f0a78ac70b28093c46a2b87ae9e1f4c1409d4ed79dae1162786cd2104563692785c76b0f5d22ae45584589e1308247524f07827a0e5a782c5db28f53c0e13a83fc9e03) (q (ReplayFast.packedGroup 6 0x4042672c17d0d261a6433187a10d7a339c6724d05a48a093c8ef4ce780de432c23283150e121c546738d05049e496c39292689a0b000439291b699cf47d439291ec99cb432c232865101ae1f5421f878d0f1646d42308eb502da1054a1d90b299c71e4c3bf492b82fa1a4c34c87a119c646b4930824f04b247c4495922c99c705f434c87a10f3a332c66c8259049e28ec49587b9246133663dc91b099971ee49324a3b8f7247ca495c05f062a1c220bec6970d261a6436b86630f421e7435e86cf147605f4a1c892a97b7105c989492b8d9e1af43ce87a10cc61b5c34c86930d2e28ec0be867f12561f54685878b1a3a16b468c860f0af211942f183152ac524ae27093dd19962f6c4954ccba58e1f5439986e924620c5c6674bdb8ea61f54665492b8f7246b49308037042a4ca4242417d82fa2f6c4954ccb99d6331e21f88ce97b71b9c3ea8d0b0a6a1e2c68e854307362d1624d929692571f54689417d82fa57445a295db12563394687875317b61ba4a0e8cc897b74b1c2d6878b1a2124aeaed86510a4e57449dd82f90c0210fc27b940f0f16118438583ff082e2f6c6738bd919961b9c048873f1256208c42f8945037a0a3c19b918497b711f49ee85ad19d22f6c66686e7251d2d166828d07087e52e4a07846119c62f5c20b8cef198d05f60be8d050dce57446838b450f1634225a2cb4505ea338c0c1c4152b5a11820bec4652ba23364aec8b490dce5774930913b02fa060c861906d0f1a1e2c07a8f40abbb16d43c58d16abb311f49ee85bb0b5a1e2c5a54cd9968e343c2dd8317062a332438a8cd90dd21c3c96253dda5061ee493f4a3b8f3a1a4cae786970d321b5c3d08d0d147634549ee95d92b9e343423295d11a3611f493f86eb062e3342aedd5ad26315766ae795d11a3616b4aec55d18c0e57429eed5cf1a1a34849ee85b12bb31e2c68f53ddab9e3454686854327b9575e3758cd0a7bb14d400092b1256a49d492b86eb066611f41b3931fa7ba195a51dc6d70f3a1a4cae786970d32198c3d086bd2ba628ec68d860f0af217a4280931f0a11575646d8646a63f03842324a3bab9e3434690931f0a724d0c5ef861f2baa07c40f38465169e316418a8a3b19be1c5468f84a30e1e126c94f55d58be6191c4888823289e33b420a835d2b5a117c07f83170372103c66855d38d261a5ca1cc53f0c1250e432455d18af2178c326531f8b6216dc68f8d1b0c1e4c7aae7c41b0f815736a618646ab973d44ae4d45b03a9571e5e9945b127920a681c88291fb1571622487ccab87083400049098de224227f4c0bd1fd1570620581b89f63091412186611f6156fe10f8221001e1984a354f4387823d0aac8c4052b2156c60f495b0aa9b1094aa65581886a56029f7c41927dd3bee08c8efa9d4f17dc75354e38c0e2712722c4171c89335e2058cd68b3701ac2cd43fb87f6044c37283ef056d4d7e2fd94e2a6ab10cc9aa480da6be2032a42c40929093a5e2048e96a843108ca1041e180c60782483c46b120d277620789dcab7b096c12691eaab7356e44cf81f112c156e60f381eb12b52ee6adc8b2503e22ee22dece070b7a2e6aaddc1eb13e52cb659681f1178156e60f381eb161956de20781baab670584a4f55a98c6a56caac8c40f2b51266e4cd95909e330f3478c4aef8b6216dc57755b595be34ea0fbc11703ed56ce35889f303e6267aad8c431127956be6cf85ab1b45316e70a85ab1c3113fe27f8c5a8097012c24855ad87e20fa41ac4f6f89d63dba159c203056556ae30c87c6a7c710549f155a988263542732c41f1cc9110e0d184429ebf3d7c15082e88567081c15955a78bea17cc70441f78aa207daad2c261091e1704350835cab4717dc2f98e14ab4356845ca85b31c2156862dc85ab172d567eacf8bb10b6638f2acfc5b90b562ed2729c5f90bea17cc61a404b8096394aa7cc42129f21f1aacec41f1e120d6c1ac82030235566e72d8aba815302a401455998bee17e45ef55978cd219dc38355958d3e40ea0fbc32103ed564e2fb85f90bea30ea7abcf5721a11286733844b0942077a11dc23b03da07cc5dc559193de079c4db499b83da07cc4cd423b8476313aac7cde51cb63862a83c82315bd392ea838e4b1841541e0f681f3178d08ee0f38bd4846f08ec11b823b165e07c45e1423b83ea08ea11bc1eb046d39f634e848e98b71a7473e4c499892316a3cbc4450f2e541a736c82d03a90d261a48e6c9f070c7c7c14e53883a01140248e52ab1b0fdc1f6835eab170c8408b80fcab13361c72d8d7aab0f4b7c9d250ed883e0684752d30f1d4a0ff2163c2c7058243b2325c0ad0c95316e6278c7105f6317a1b7c43306dd312e2fb85f50be638d2624cc5b18960bf46244c5b86020c1c62d4e798c3a164200bc0171cf14576376841122b956163098a62ab07513ca2d8e5a83a310dc0ce81d0ab0318940a381d8a78b1d749e252f988964be281cc61120713d9604886eb1eca2b7a509c0910dd6284a82ec31d04ce3bdc4044f979f2e06ac82e557985f655e2a41d4f32906525aabfc69b0e0555f642f828caaf70c5c99f557984ce0b4aabbc20d061240c29e0c869110a4f02abad40305d155ce1e18464aae31784a59804caadf31a40f18b5ea87f043ca1f944e852f0a5c00241d1a5be22143a081d105920db2ab6c20d1b7555ae1069086aa43) (ReplayFast.packedGroup 6 0x19446938e1a8a03032c0be86970d261e8407180dd0a020ba470745018a6a496c91f84eb01ba3e4a1c9c20f025e032c0be86970d261a643d083930fd60c246a882b5015e383c29a80df0e66496a1c9c20f025e032c0be86930d320e4c18482591aa20ad40578e0f0a6a037c0004393841e04bc065817d0d2e1a4c34c87a10f3a14041c98d51100236f41d18de50f2638642d685b11c2a574470d43938d321a5c065879d0f421a4c0be812f041e14041c98dbd041a0e8c8b08de509621e4c49d916287271e843ce86992b5a3afc1ae820f025e032c0be86970d261b5c01d839300fa3c6470a8ce30b6e383cae98e1a99c71bac23e92108727016c030805d00be0bb41c98d8b1bca08ac8e184b1238114068b3922d24621cc419992211b7a200406f8d5105123e3a107c12f01961a5c34987a1061a083c2808ce30fd60e9c3c68d448fd747e48ff87eb0962351c8fd4ce38a0204bc34986990f421e7440082b501be0c343f583ad074e1e346d847eba4061cc48fe450181c61e743d086d70d261a5c065812f041e14040fe80dd0fd6194467183ad074e1f6c6ed8f011bf9338e3ed8e3b0a6a48fc2758f92920b038415c45138dae2242280c9050a26359c28095d10a85144e28994391ac211f43c6878b1a8a35ac1cd83a7093648f2482c7db0ca235b2289c7db1ad9083e186812f01961a5c34986990f421e742898905041e1fac3758d0d0fb6338a686d4392ba238d2671ce3f0a0238ea3f5c0e301ba19441748d53090b496c22a9132841f032c34b86930cfe1e843ce820f245a484490184b1049e486c8e58ce31275083e107820d0dd60a2468687312452482c24287eb0cad34366868da981be3e2a686c485116a24c432b80df1f21241618689051a1a45ac8b08731096200048b18d4780c24da2686cd0d231612ec67c4d0d8e6233e60718000920b45e422a90d88a2704bc34b86930d321e843ce8513215e115486990d9061a157c8dc916f04fe038c06e865105d21f6ca9145138f3a1e84349869701960c34289869908aa241487c80e319b21cc489d4905920a43cc2af9100920b038c48284bb0abe44d2482d11b05121cc406e8f9c8a27144c67c80e3120a1cc425d924499f348142af91f8920b49742af923e8a2749848ff82890e623e540709256825f032c0be86970d261a6436b87a10f3a525c42490392a9a52043df860b025e0c3428989050fb633e41d68da899f330346e680910a6a11f43758fa324f203849084905920a1f6c6e94905875a08348be86eb0fb638ca289c5130fb63592289c5130fb6357a289c513075a1f6c69b451388fa14d42a1923e825f04bc6978d4b1a9e35242db847d250649041999186825f0c240978db71c263824611820d0dd646b43218f64825f04bc3758db51c1a083429c948a825f04bc23e8db51c1a08342db91ac825f49fc8c585b72ad9032e0be86930d321b5c3ce812f0196381c67c9497109240e4aa687c12902307c6d98e011a8e37fc087820d01221bac81e85131f01032e09786930dae1e740658d0d0f7e182c3ed8d0a81971e743d086d70d321a4c34b812f01960eb448287db1c4e42bc10690592a9a1efc3058d569c4f1e7436b8693025e1f6c482905920721efc3058e26a0b31e346f649058f3a1e8436b86990d261a5c09780cb0fb60eb448290392a9a1efc3058e271aae36a610690ae920b38bc1d6878b289638bc30394671c52043c482905920be157c82d49059c5e181c7148e2d0c560d8c854813d028e4ebc65640cb8cc619a433387db0f1a36a4482884901963432482cdc7120a3712065c3a70f161e34424835d2b5a38bc716862b0fa2574471491b11746045c09290a9028e032c65650afa30245cc2af9178a15342bc15790a90abe42da8d8c1450b5e42be15790ae9b5337b44248da8825f05f434986990dae1e843ce86bd025e1f5c3318db319f21ddc3ea8e050f1a1e2c6ee8e0307460c748d89011a0224eaa8d8c2d128623262097c66306ba03fc3eb8cf90f1a37743ea8e050f16380c8db91b1183e53540978b911c020eac2d78ccaa36f56b43ea8e050c5640443e851b185a2326421a81470c4a572a065c0cb236940468fb87149e030c7c7804f418c124aaa755d2490f724912665cccb24c124ae984845883071464923417d8f3a1e8436b86990d261a5c0be892b0305343e303857899b300049589221049e1c648f48f7f2565060e66c818297b708341d8915e8307573c86586511c5e119486595cf17b6356406e82e90306388c6e385372b85336666c8d0e9aa714e429a8e3a9a1f2f6cae790cb0ca211940c180dd05d2343c29c8001256249d492b92b51f560ccc27582891a653366865865117b6573c232818301ba0ba468785390b6200046938cd90f1635aa693c6432265343e6b68ddb1c76083429a800099b31bac1068dcf287214046ed85b71ba928ee66c824f1475341e18a846499cf17a42ef857899cb18a4a09492b8d2e1a4c3d0892b21960ba406e846498c7043cabb45018c1e15e42f4850101c21422495c92b0d2e1a4c34c86d70cc61e843ce86bd19ca1b9c3748c6319ce1194ae883171ab6354c2dd8b5a99cf1f547558bdb862e2f6a631c6e90dce573c63186e90dce119418b95231aa616c43c58d5c98c74eec32895d12bb60c5c18a80db0e2a356c6998d2714921c3c3a98c63017a)))) (q (q (ReplayFast.packedGroup 6 0x16c43ed87fb957e0dfe317837e89d312b4333866f0db10eee22392e48773143c8a5437f88ea11e497e4379917e13b2187c41508c5092e274911a84770dfc1bc41598cc254ba073c10d020e2f6202ac05f113100b6356803d00aa12b425b927501be038c06c8f9f241a445c7fd80e723b605649208451005a565410f822324fe19841438f39077a33120acc05f1ff6445c24c83b5092a42e48a792850b4a073c11d402d84fe00f402f807d1ff601fc88b920d073e114401690b9229e073c62784170b3a0a7473a402da22e114401e805f00fa05d41c9906122ae00b404987ff0ff64dd443a83bb07720c3c1958363057a3ec2073c07f007a0b04525890110a2073c43b90b90e5e0ed493f9241235e11447ef4055807a1b3c101849902b249d426a8a270496016c068807d1f3e445c16881cd0182002401490b90a1e039c940814d23b60154920889922ae2f5c49991bb043d092e0ac8ffb0a2249d20acc0e3241a037c7cf80d91ff61464940807f00a6445c356803d02b201ec0388541236a092c8ed8a4b120221540e788c321721cbc24f927f0b0a507c1568acf02da0ef40e1884684973cc436388f90d3e1cbc93f41599ff6445c16881cd1202476c363805f1e7201f40ac824a926724cc906873b24e924ce15180e324fe1cb493a48ad89fe0e040e5483f89ce22b2403c80720f2162c89648078b12161c84145638ac640942af902a8ac7158c2b0911e8d6314447e5423b8b1e31520fdd0bd039e3ffa0fcc23b1c9101ce3588072817f05d4805807f22724594860804f017e201c41f81f903f606ac228906b032e497a1c2c05f201624cc03e803b070a0fa40e149339f5a44e491591bb00ea24cca10821f2356096492f8899032a41ac0d690c092670fb413881c32aca065c8d5825924bd0e1602f8fad201644e4915803d007646ac83581c304b206b41f6925f21820e14988491f806e531248acee5279906060c0893291df0d8c2c282ae91274ccc3234883808e247a3bcc0610ef1211e11b8915100320040f481e3184d200665081ef17991fae3c7859e86cf1ae4126819f25d60d9a3c9c793096612e47cf47939f3612fc7d247558832070a0e8c43108020c7422c81d111491bbe08482e51eb11af605e918c8197032ca26467f8842182c973465d887e1f3a2c1c62d087a077a289c141274a0e9493542a9849e0aa2280c41d25f63c0c38a439380ba00ec2c142a1833e27943fe8850801b03a4006421585423a22109c8ef0b31083e35c93de825f04bc6658213041e144c06586970f421cc4071817da49612c491f412f8426083c34c873119f21e7434c869702fa04bc10782131996032c2898731042a0e4c199850101c6037432891151f3a190c22a82891a9d1406109879d0f421a6434b80cb025e144c1078ccb0e6208541c987b90d2655346768ebf083a037415c439381c649ea10ac731096208540719298842b1cc432e8cf88427083c28980cb0d2e1a4c109839324e612d407192788427083c28980cb0d2612ec2588ccb0a01083e3ce87a10cfe1a643498697019604bc289820f1126210c1c982150e621ccc3f586bd0426482a10ac6ef096249448cb821525511bbe93992452422462c25a903524f2037c7d1420f8a2604bc065817d0d2e1a4c34c87a10f3a332c10786ef248a48448c5928d08a60ccc1dd818922351bbe2589251232e4aa490d845306660eec2da878b19fd083e6658513025e032c34b86930d321e843ce87310e661fac35e920b22c248543dc83330426083c4234213a2c2084c6d446bd8962458c90f865d8f721af2289c5130cba1e84349869702fa04bc3c9929d249a1ccc39886ef242d19763ce87a10cfe1a64349869702fa04bc3c980cb095e28ec4228847110624c432e875501c64ac23aac79d0f4219fc34c86930d2e05f4065812f0f2612bc51d88451106211c498865d0eaa038c92b47558f3a1e8433f86990d261a5c0be80cb025e1e4c2578a3b108a220c42389310cba1bbe07180dd225e0ba47d5845509d633ea32ec4af10021bbc3aa865d19c51d5639987ea8ddf1ccc918465d895e0ccc39992210f72195c3aa847d0cba1bbc14480df1f1d20068d69261258e4ac4916833308a633844008cc50506037c7d74a3b8f3a1e8434c86930d2e04bc3c980cb147633648d69261258e085601b821499b33364671c73322cd336601b8367050a1fac10a9230947704bc349869901c6037400092b104263eaa3c9d27f0e661cc490680e324e91af601b855f06664c7c10a420f9262195c2d6878b19d2212468f412f841e04bc34986990f3a1af43c98ce3147646b412791f08f27083c09786970d261a643d0879d0d7a1e4c66c918b1a0a338e02f878d28d533663dc87190e66463c90a9291049e3dfc8f04793825e083c06586990f3a12c43c987b90e321ccc665919b243e4ab41278f7f23cd332e36b86bd28691e4e06584b10976083c34986990726465c12c85bda4361406071929687271e2c49d420f8f3a1e8436b86930d2e04bc66580cb1d5612c425d86bd041e50d4928420f8f7249746a39254825f0e4c34b8693025e083c06e82e8841f038c1c9412f825e083c1c9817d1c1e038c0658535025e083c1c9850105f205f434b86930d321b5c35e8cd90002093c3c9831301ba194470d85bd1a4e01bc1238f8709d647623c9cd510dd6) (q (ReplayFast.packedGroup 6 0xc5c3db86750cce11cc529822701160244573870101c60ba2113c00d14d6099c17c86050ff62a2420582231fa206f2006c7fb0cce005418a92cd08ca294c11383cf001a1ffe06491b4801b1fec54481a90446009c00a8131001a40741068a348ff710549fe46af882a1fea111c2230d5e275a111c95301fe202c4c98af5021a2a2420f850b15ce28d433a8667002a51a472781c31612176c04580dd015603443d88a5304461c1c3ff841113f21d3453389431296218c45f94e726be29ac1dd8a0893f328d400e835d06be0f2c1e083f107ee2b1c5519311060e29ac1158e7692a703fc4a949838e06525a4a9c47308f25572357c80b132603fc23986af020e15fc3b68a889267109c0e549018896532a467c617297d0d6e3b3842106b521de18f844513051dc623984790ee218442c04851882a0f2498c846507e20c5c9a248458fae2c222adc55b09d9202e005807b15ad1ffe58486ed14a51fee21e93b48f270f2c46746af95ea04244c94477834212f423b8479159a06b442a94f30bde2ae43a6946901fe13f605f8ac70be6186c3fd85ab0a8e15ac274c5332b9912f603d80bf00161f5456b434d888a3d0a0d6c5f10bb602fc56381ad159a1854308861915662ae429b834d0ff6469430e8547152612f4323890f25be23ac72d89f308963f643bb8f270b2912f605f8ac70cea19bcad48469a36a4eac0648714869b02fc56381ad159a184455c85ab0ff506b605f87d5158d02fe32880bf0cde199c2a086d882fb0c4499340bf817e11d4239817d0a8213520bed45500162ab43eb8ada817f02fc232817d0ca102fe05f865082fb002c2a082f901b60c5418b8a4914c2291c4fc82d10d7902fe2a080be8223201c83d40bf879e007400a807c8017007400a84ad00fa05f433786672a2602fc0058111097212c40be8667002a11cc88c80e301b2037c865920f1ffa3e840ca8197079242ec8318225035a4622160c43d1f6502fe05f800b0582044405f834d017e0444234847908ea167c2c2893288d318a41a6c49b157d0b063ff8ac6822313a4088429da436458c1448f8c822305f405f847508e627f4088847308ea49c4256866f0cce007400a80e301b2037c9048ff91f3601f414e9183044a23e48eb82550582288450a83c927c50a762398475241219bc00e825b09fa0a0c510884114224ba420b8a4b053a51ac8eb4111895a007400a807d08ea002c25f847313fa05f43378667003a0054088924f069a038c90c825904a6465447c91e4869b11d400584bf08e627f40be80bf0cde199c00e8015069a465407180d924324004510822511f234948f282c11429115e21d93d0869b11d400584bf022205f405f834d23ca19bc23a801d01c6037c90c8fa71442091c141859d1421044600584bf02fa12b423a80e3243211d489380d901be0444800434d801612fc0be80bf08ea0d34422887708ae486406f80d91f4e40041418fb488af038c0be434d88ea002c25f817d069a038c90c445390aa04e21a6c4751072037c7d3417d801611d4274817d096212fc25d9294822311d47d3807f0062199c234801d002a01f41da8899217e419c088804f01d206ac0d6880b232a1f7411291bb12a507ee229845521e902fe05f800b01c613a40fd84bf096211d490c8457224d07ee23a847303f612e49048457222507ee9078457223102fe00580bf097e11d425884bb252a0d349258455224502fe23a8473001605f41a680bf08aa07ec25a9112869b005400e84ad001611d423983b511321e8c3d085a50afe194442841fb88aa44520bec47508e605f493884c124d905f625c84b524ed02fe23a847302fa12d491e402da50214647fd400dab7228a2005c4ad0cde199c36c80bf0016005400e866f0cce11d423989fd11f207ec006927d23b60954016400d802a0074256847303f6289c06c80df0016199c337847513fa23e405f807d044608944d4832b02ea11a425991ef1f5a402c10080590d7212f4129925f032a119c1a690c1258641ac2b2800c897b402c03f9139134624040d58385a2ca064483541fb802a002c00e86670cde11cc23a89fd11f202fc256807d044608944d4926f2536478c25e82550d5e4a4c4d180df01b23e948928fff035601fc8328901032207ea05fc47508e613a41c2926f242e4a6c07184bd2525024e7f78519245d002e256866f0cce11d405f800b0db24a6a005c475017e464c239926f006e005400e84ad00fa05d433784bd2526037c07180d91f4a485c8928fff050613f403f8841108a4ba43fe8a4b0126478c0d5946b048e41941b182bd0322002c85e40bf88e602fc2748385944e038c91584b3241902fe256866f0cce1b6400a801d095a01f40ba866f08ea11cc51380df01b202fc1c284b30f26461c88b8ffb005e01fc14184fd1082211497487fd1496024c8ed915728d6091c0c88363057a002c85c43858cde0074239927d23563eb489c900b006e01fc141883906ce21148f787fd10ee51ac123809329ee0af474089de817f005400e84ad08e6289c06c80df05f201f43378a3b23563eb489c824d04b247bc92f946b048e0654a7b83c3057a0e14ad480be947712cc12d9186944f289c93a84b3255d289e25b84af24f9280e0a08145140521563b2885492671e2c55f487595ce1b9c584485588e611e4aa1485195de2bfc2d68af48fff) (ReplayFast.packedGroup 6 0x9c418982f28017002c05f800c8cf318ac3e546758a1e44da337c4450fa10b1e05c82c68ccf18cc9cd42cfa1de452c1678fca858f0b1c7a544fd881e3d621bdc37b07f911ce48c847304b2096c12691d288e711cc1278fbe89cb10fc3e6447583e23d62239d1bf04a2480222ec0d70005116e115907288af04dc0e543bb9cfe56c2194c61f11b509f606483ba835b139c2728f7082f344547b79132804f103c50940238dd6240a00ec31108ad005620c845c80170054005844b0c66009c00e8aac802b00740058027002a05a423a817900462b9c13e861f08e61f6c4bc8a93157e29e422d81ad074a16cc2998328802b05e4011800b088a1e34a7487cf0c3609f43ed8979157e29e42d98533002a26ec23cc5f911b500560138015084e29aa194c82f10624b7c411881b121e335c0c78647137603fc2fa84270a162aca0bcc00b004611cc013801d02f20f040b484750652116c3ed827d23224ecc4dd8f531572042480941798046002c0bc83f104fa46449d98f5306b511d623a84790c5e1e2c2d4447388e64dbc4bc447383ea56ea22dca03153a050c4f541798016009c00e94e902d6008c13e9191276608dc7a9817906531f6c4bc427d8faa2b320d6d3a509fa10c45494023887e008c18a830f00460c54232843f0016009c00e94e902d606b44cc80150262008c18a89f30cde0e7ca35827d0cba176c194847308b625844c68973131225b4ac1895a88b7187c333845b153a27ac54d8a730b66050c20586ee8ccf267c4e789b51362272c2d98a0888e711cc23c857a88b7280c30f85f908b627a454193a50b6614cc416445b820e0c74a849019049a405a194c965145e277c50d89a3143210d42fc95c684fb005433382250cde0074a358027026211cc3bb879f0f4209f42bf8ad7279228bc4ef8a1b1452268a011c43f0f26002c21f94e9004e00740b581ad13e619d433787150f9a1ddc13e87d10bce4d3c4cc8667002a19e419482250262008c20d8a3508b6555c232445b88b605e213ec85512c1008e33a802308c60ff418b827c933319d40138679004626624f9c675004e19e401195b91333068420c933f259e118418b83cb04fa553a42ac98d12e6396c0a388310fe2242c4c494a70faa266227ed3a5127a2a720d6c43f0f1a0f141cb83eb0cea19bc3c69405078a4e249f083988017002c0d68a15097b01ec16841ad897a06b423bc43f29590dfeaea944e835b12f442a81ad0fb62ae20d6c37f035a1f6c55f41ad897a11dc3ed89bb035a294c78f89f314f2560c0878a930f1a0f1c8d287a90e9a13f2566c7db159912f625e800b00f62b6a23bcaef0fb611da577c43f29392b9e3ed89f295af17e42f989ca958f179c4b44aadaab2077a551d559275d2a2624d851a94d74b4409b946894c3541c4884a5383463d72525c10f12a5236e0f888da948f1c2c28d4a3b889653a251ad5b913be56644d18a1b12ca28bc514c4352b8e2862513c5db1e3d2886416870c9413043428948db8c8e236c66b482d905a191a4ebc445078a1e34a3f93889327111431981df1fb20e242324983886e571a43ac3ab041a0c74a8444a5841a4072113c107031d01ce38684d7017a14ac9ce400d803a19bc0398ac7001a275c20c92cf094a424c9a78aa3044e21d49dd422780e62b1c006822713ad12960398ac7001a275c20c866f003a12949a0831515464d3c113887580e62b1c18a8a6b001a275c20c86750cde199c38a870f0c961bfc43a8a35045647d2252c073158e00344eb841927122a8c4c189930cde009c00e800508c628240b4843b146a51ac0a08a6b0456425425282fb14a5260e0398ac7001a275c1e58419296121163b68e568447192ca08898280e72114039931d015a504433a8667130501ce226822300e6285633a866f08d12846a2794370ad527f63a9902a894b009c00a8423094927e613380bd16b112960559585026e070a113c9f9292d088e11189d70cea199c25294972822089a4fcc6750cce4d0ca088702894b088c4eb86750cce009c00e801500462c243eb8ac708324d0c37f887526824b3c51a84a5154629ac3b8c22b21d5114e2969486844f53443814223801a2b1c3eb8b090352009c00a8223044e114c1e693b30265088e0068ac70fae2c240d4877108a61d9c21082231e2e2a8a229c027002a114a111c00d158e1f5c5848ea1085a10141118f1f0be206e441188a708b20c3451a4771801a2b1c3b88ea3001a2b1c3eb8b090ee21e34a038f1f15120eb451a47718446408a113c00d158e1014111839f044e0f041e68a351546264c186842d03de116445388231ea23d64584877115e9089e333866f044e1e8c36c84730afe2bd40068ac7044601ec4c981ef12a7158c81342278cce0054112800d158e28d4186822708ea11cc0058ad71017038c26a4227946a088c3378475003a40c4826822720a20944820849528d63df482b90190b1e527c57f4227844611cc82587a320aa15fc827855f15e900360d482230cde009c00e80150ff60034535822710160f3c1e28131146a091c551830325e5202e113845b05f2003453587fb1512102c0d4819b044619d433786671015089e333866f0cea119417c82271612106c0068a6b0ff62a2420581a90336088c405c027002a1c543878317146a0894529820d04ce3bb481f93550262424c551422788ca))) (q (ReplayFast.packedGroup 6 0x3d9c144905292671864499448185f64d52073c43f01cd0f260f3944e877b20d40ec4169932a2952073c2070412039c20d83fd0bc252cc08940e7840a080c073846502d2118c20a841927760ef43d1867b0792258a1dec205040619ec4b183bd0793253c9e443bd8036004c03e89a1040625ac268898f1c4e391c2bf8e9b12dd05a6232820700360094104899b07920ef420a8967147e0ff40d18f3713c205a424049a1802600940cb81309337295433d89958faa293a4bac22b212d258e01280130262080c4d08a1712c628c40838975131f4084142901c81cf044c98793bb082a19ec07384150832253a4bac9a103e2258a4b5c67b2776253e4b5894f135925ae4ba8025002604c4101896b131e28c44e981072aed25d64d28a4f03e2259a4b5c96b03e21f544ec496b8faa26524a7ca8503e225aa199d17d24060a0c7cc40e781ce19dc334833312ea19dc3348205049a1c048754333840619dc334870121b9039e20c8415141e28dc50b89a100260094101867b14620ccc098896301ce041c810901d2052409c14195970b66253c3078a2d0e9a4b8a199c6770cd2080c1e78701221e43746d9833292eb1c0487e43338666253a4abc99b2892274a33dca1d0026006c56d807c81cf19a433d8775146e28ac50b80e713f912a637f82b885670acc25482b092a72874a2a895712a64bfc4ba8ac914ea19a400980250cf61dd409b8ea5156925be08389c692a71f5ca0792ff12ae009450e801302625154545899513b2041c57b89531a3225ba4a9d455151628744ca8669002619ec3ba849715ee04344a94957a81e255c50e94551d7e2a8c3eb89b6954707bc0f18aa313dd3afe56481ef13b1255e50e895712e925762f28e7292af503c50e895703ca2a8c4ae4ea5821a27f2538c6770ce229c2551c01b004a18b45514a718f9e29c43e54a6d8b5a169a48bc2050412245a50ecea514da37a450e4ea5a8aa29b47528ebf079e29d433b8669040618aca078651237a193c4db80e301be2ad455786ff19de0ad45204ebf8ce219a4102820300f61b642398eab81c61942752cde9159129b6a2a8669040a004c012867b0fae2a2c752936d23ee2a94536944b27d2181c306877515ee04e44ec810f1d5608ac51b4eaba08e41242af90449d4b515454586690026009433d8a0b28964fa4303860d0eea2bdc09c89d9021e07944a94ea3863a4c82538c4490e2925be4b79455004a004c0988a71136e3a863eb89d894e33a8453a89e71eb6208496f8a831dba29c2750d455289e208496f8ea10ea62a0c5058edd15493a86334867b28aa15543ba801b004a2a0c0b4901b1d42050469989ee9d43515454787d7154925bea2a896b132a255c4ba87531a662a0c4b74e9b821204344d64e77833a189c73b4e89ab362a3a740c9b7289e2ad273bc4d7168539b63b292e2938b182c4e24e63a196194272bc62f2a2139260d08427261d391e3748a8a9c4f1ba44ca4db39b52437414190fc9b530a2414390ce9ac30c74a874d538742552a6a3c791270534ce1d095369a4f14b49eb42f388020c341d6845884730bcc11c82ec89ab19f453986bb09a9349642282611e3134763d885fd10993466316864e8a47126c2914d0d9da62082484c2791211341622380c903b5340e3c487132b8933e62a3945c95272a4c3e74ce98182002a517d2e51e9a26f200fc01f003228ba3ccc7990f2a19f2671c32f0f7533669b18ad71279256e138800d06260bb4986895b0561332e315865c97b311f42764b598c5a254400581de96131864a4b94f3153655fa57fd26b03a92bd624d90bc95cf18ac30587cf15261f42508c5ff14212b6e2a086509423043c508497b828625ea56bc8e510612b363e185db0bc21f3c98785ea957f00c4a624041810201040054ab9a5ca2ace1f481c8955b54843ed87d51a052a76210876727712a6e21288c12a9a1f14379867c95271b0c3e286db02752a0e3c68170923f1a442b0891e94f3019c9ae4a738db61b1433e4a6b8f1a4e12529c5470c3a164a49bc937237928f63108e6d0c8d28d602284ff092e1a843e3400b80163f8a414c00b105128be005959c9453002ca7c4a1b80163c2250cc00b1d49285600590ec8237002c08d4a1380164f120b2c00b02c90026005800881d7002c0754a038016398a4f9c00b28d927ae0058e9a8b7f002c2df49e980163b1a4dec00b13792036005880c8bd7002c2f54239801608e21bac00b06e91e46005879093bf002c51e41278016049a08ec00b0239273e00594589397002c72341e1801607824ddc00b27cd26d600593d88277002c09d467d801619f2014c00b005126c6317878b0f95214e0308852934700f4112499f807e12421fcc0f5032200ec1fc4999a2ea16824c6c98d0dd21b9c699498d9b9e1bac69c498990aa55bc5f84979aa4e229a0dbc109036d1fe646d87f917e207946344973841a0a3a054c00b013a02a24b6c00b014a3dd24b2c00b007600a404c813092c325844b28d190b66345a4b2c5b90b5e34724b0cb49169a16ac5a54903ab42240a4adc00b0d3e08e248cc011282d1e5e00587971cc5240e7098e170b5e2e620a5ce4b1962052c61c48db91b6079c0f68be691b72eec0f98c5e90ab21545dd81f1164d21560f381eb161d0efe1df80ee8b1f163c892482d832a1eb23c9c0c929ed02fe47288cc801b) (q (ReplayFast.packedGroup 6 0x452a077c6c1040a00cc76780ef0b0a017c79c803b127644fc3f38441100e03d40c88acf071600a40f092e504ee178c2ed85e507fa02240df896506a64ec2077c0ef0266134c02a4133a26e03bc02a84cb225a0ee435840ef840a017c01d87e701de0e4c07a84d3099600a406191370d6244b2077c05f0fce1b0479c84411d9e0afc870803b22220814019912101de0e5c1928029026612b426984cb226e44b42888fcb090602048818f7304b220fa099c03b040a017c3608f39064a00a43f38ecf057e438489f80332242030c4ad8839093212c42d28d091b8608346aa4033806604cc8a340338066133c89b84c5225a14447e580d70a291ace9fc912c898b0b142628033228d01b603686b28d0f14647e545158e76440a019c0331dbe093636787a481d301841264033a27e285c8708033225a04cc8a386ad0a2a1a1c4209103205a03a4888877f11862484369825121de3dfc8a587210e2e44dc4d580948eff04cc8a386ad007e210488180ed21060ed426780d70cb71ac489b40e984ba196a019d13f142e43848168133228e2104881803f0a2a1314019911104ba196c35488528067018406e8f7301ae3f2c03f807d0d0e00cc0ff83b5210603a4027877f04a21f86a1690ee8eff28941e387e10efe24747e790ee8a2b04cc8a384b9098244b489b89ab0d02145404a4a2b81c644da50bc84122061aac04a8133228e285c50ec72d226d285e42080e322050ee60a683b8908304cc39c9146907350b489646b38e5e0252263c519225909368968511226d067e38e809482670b1489684d10d2e285c49a914a805f00bc896813322420b148a3884f005e44b40999121058a0932099c133098e44da099c1331f9600bc896872922963f54265819e898f04cc7e5802f225a131c126c681228e1c8c8a54133805e44b40308133226e1cec49c9146826704cc06f8f7282670144348802f225a0934141883900fe210409992e909ce1acc89b86812295213e39d913686cf12c489f402f8e7a00bc89b42a18a8e3f4a0cfc73b228d00be35c824d01be03647b98fcb050600bc0cf82a106ce213c2709121108629144689146942f143c28c913701b23f2a477c7ef227d016635c805907f2213c45e94c111de083a405c5a5100e342228ac71722950b76367880b099244dc16e90ef04a24384355872d01290b767bf86cd22960b7428a8fca941f1e1c1938396941717fc087856a940b04bca3049fd8c02135c2ec49ef884e56aa4f4c6950d261efa31bc1dd03b6176c559434f869e18da4f0c011001e05ba4ecc1a5139e0fea4adc44107d60c9419389cf12b5225e220827105da08fc21289d9139e069444b49d9884a110413883fb26fe256a4e9c4490f9d271e1e6835a8f3718bc3cd49b7935250824d6c5ab14a506de2ff81b68d7b0bfc35e479b82c21e6a4d2c6111cd9007e008801e934707bc7ad4877878221da4d0c3f313d1265634c89a28d031324340432f886e4f02119c409065d0806100823292af3d3475d495387b651ea196c2ff06591f8e211953a809739f4025467b85463d7a254c40128c91286209947088d318cc2504439879a4f4a1f7c4351e510f9e2128f0e85930f1421c42c78c5e106c21f82b285870c9c3a542b395264e6a152c43f29d1088e1528ce923690826192815327e904e620b8138840f11241fe41398cee19a41038203056504ce01787e3278500961638f4b1f920b0c7de40138cf618d42548205041211a44ca801307d20ffc2128421084e53a45208a7512ae26dc2fc80250f1a254a012cabb13de067400d802504062a3c0b98e89086a0c740a3882f1d2641c441187e5050206ea009c4a90cf618d4234899507de27bc3108013004a082410192d104464c3c4ab842b0892111452d8a8f026626dc55a819d040a004c0128a750272102c740831d021e20843fa8e7b203e4b7c1f382c903ad0fbe4f785e107ea179c0d083ef1e3e53a48d28957136e4b4453a8abb151e560c55a49958cee19a4103820908362b4c21f8acd07fa1e7c792467b895219ec561841b146255c448bc43f261d11a633b867108d112a633b86710fb619ec234844d0cee19c41028a0509523924a7489d312ae2bec2028995084a10845278a850616266c54f878d280a1c5448b83c72aa1266e218951f1cb52656a748afb0cee19a49878acd0bce1d9c8d287cf150a2a7c3bb8d5289532814226820904060fa422292d1153e2bc411189d312ae10142ff84a915f6396cac1882f150a208c3b38f33037112a631784a8844719dc334822286b30e8418e953484931d9c12441338ece0d641af83cd0265263e1d089dc8cf719fc33d4963817a1c3c29690068ef706542d14751878e1dea3a7c4050c0606e232fc7510e9e197a4a9d551078e0e5205bc0b70c5212a63c58a70816f1f5c75086770ce202dc0f29011141502de226895316023a8410280b7083a258c505898f0952208496f8e5b069a2a92254cae90c06101433b8669040e080c0dd808b0951263e05b841d12c6282c2188b011d4210141038203015e0ae415886e505f228dc0268f83154a396c1d38e7e92df1c3c6b840b794aa0c2c580862b1d42004c0108a83154a193c57480b715be024441092df1cb6282c8da8f6b01b619424b5cdb31ee236a47b482851ed5259e31093a485fb0bf422c49638346112c987494fa062) (ReplayFast.packedGroup 6 0x1a0c044405f80be025a1a5c11503650d0e27c8e7c866f1b94a4b42ad887e106c30a82ac85df0bbc06b82f685cf09dc04442dd805204c409b809f2abd0b3e21181c8858f11241899316857f5044a688159292d013e02782bf1632043c5ce42bf820e0434616404f980e2ddc0848dc08027004c02742b38026225a157c01313b10ab600982b28553004c16342238026088a020c01300810a6e0098d4684ab004c539424b80261e6211dc01309a908560098a9a841f004c584420580262d62101c01315cd07860098a2e8367004c4b640a9802602a20d8c0130f2d002e009800a835b004c414419f802628a208dc0130235061e0098a1282cb004c0b2400980260022075c01301d506060098a0282d3004c4f9414f802626f209dc0130bd504e600987908267004c4ef41278026049a08ec013023903be00989ce81db004c4e540e980260782073c0130275033e009867c8053004c0144055838607141f4801b8bb6077a009c0130036015409c80e6816f043c252407f883e192a00dc013003501b61e68a9c804310044cd401b8cee19c4334801b0406008402a8315062e1c5438084f727364eac0b485db0bca179c31780cf122e105403680e301ba000c283820d14fa279c4b18a5880db28dc3ea8a3080ab19dc3388669003601fc02a862b14e21e2c9a3864f237a1bfc3288541281e02dc0368ac915762ad455486e7093616b494e4097835a3db203fc055160a2b0a036caaf016e2b8a02fc179035a092a02ac7db0faa2b22028c34b008e15fa027c41b01d500dea1494b70f9500d610c8a1a8067017c01e86a311f100be01a91470066448401784bf227d00be0289103005e00d48a380370d5a44b4264884e806f0144881804f0066448401a91470d0a00dc391873b229644dc34086b30066448401a91470d0a247499b94c50aaa246c9e5804f005e132489f912d122a2e7c076914d205a420c0c883f901ea212c87040378066448401a914700a2440c0188f73006e01b48704051945600d439b9146809f00bc01a91470066013c870825b05ba440a027c04f012a0154877805f00a2452c01a91471d9e1aac34f803d2b2a440c11288f9055a0a6c12f86cd222244b41a1823b0a3239d41738fca80ab00d48a3825104aa4384355910280a300d48a380512206015487782510d56438202ac0511efe440a028c035228e3b3c12a825b04be43bc8709111007a0ab442d404f806a451c0199121009e440c12a825b04be43bc870911100a23dcc0a7871d1f9605348a54051805e00d48a38ecf0556216c8a58051225a132450e40518a1e037c89b404f805e00cc01a82dd228d00be89f802f006a451c028912d0d5a00cc890880b07260edc816402f805e43bc01a9147009e438412d91031efe452c028912d0a3204ca027c051225a00bc8778035228e00cc01e804f2206097c888913f08ce0ed402a88070afe158c2d28e24809f035c0274051805e1f82027c0e30cb500be0278095006a451c01790e10d561ce4881404f806a451c397872d1456440a017c035228e0944017891d012d00be027912d005e440c0199121006e00d48a38251266e210c0d988d109c209fc074891b25d203bc04a815900a244dc7ee80dd1ee5014611486810fbe3f2c028807e81df00d48a382510066448401b884311a24cdc37581b281d300d48a38097806644843428fce80b319cc381404f805e440c515802f0302440a01ac04f21de00d4870802f220603bc816805901ae3f2c04b889901c603a204bc04f21de00d4870802f030e440a02cc0ef205a00d48708097009e43bc01991212222093c89f819f099644b415480592105067e01a90e1009e43bc888824f01de40b404b839306ca420a077c04f21de00d48708097006644840779111049e23ba077c04f21de00d4870802f220603bc0c3c4d3099644dc89681818a2204ce06b8fca81df025c01a90e10066448489f891f116a24c42b080ff0f4645342bf83370cae37041e587d71c0100d689f88f7225a41bc1018097009e43bc0199121006a40b4497835501de45342c285a50d1a157c107805d01ea22f44e79337026500d601991210ac2060435d914b009e43bc47b912d0d72025c7719083030e00d406c8686830f23dc896803d076a134c33a418191ee44b49c584d3226e14447e580d70e7a440a099cabf1ee500d68888187226e013c87780352206094c232865113e900d601991210ac200d404b82150d5606b423f40efa222013c87788f7225a1ae48378995083a025c019912106aa45342af818121060abc56780070885025e0199121095a44fc2588891225901fe877914b059e2372027c033224203bc81680350d823b3c15f90e1009e3dcc0998fcb00fe067c89b84e7040a440c7bf914b0362025c14480951076132c26341b18ffa22cc38d81b1012a12b441d42059f963dcc89b80332242139c14189e50ffa22cc0d884bb227d067e26982cd012a038c881819f225a1a0438e914a833f00cc8908367029d04ce02f86c109060534881914b026644dc26982cd033d04ce2878204809f037c0688fcb00be44dc099804f040b24e4896404fa106013c01991211d9e0afc87086910d823ce41b180ef205a1264257913f100e241a099c0390066448476782bf21c21b0479c805f01de40b424e9111201e44b4257913f0fde096488185191efe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c56240978bca025a08ec0c50239120e141833888ff106421e81e08703109c30c8a35126601241c084970d3a27ba1fcc43d0036387a1c9c393025a11ac23783f90906281c4ce861d03ea17cc4f8934313f611fc27884ef09da022c98e86e7141913c6096852b140d11fe235847108da232446688eb11ca11fa274d1b5017211b4237861d0a491316357829688ff164c0bb856887f30e4c1fc812d13aa17cc30e8393133a11ac238846d1fb21ddc73c88ed0fe2238c48985690c8e04344d7847f13b6108497c852b138511fe09687d513a90fe61fc847f090604b43ea8a0689074eac3858fd90eee11c4236846f0c46164447887f31dfa149223fca0d025a2c1c2f9846b08e211b47ec87771cf223b44718569021a2a3435784698fb62b2a1b9c22b06e50fe623584710c32109c1da861d0be613a42b843b5825a4c0c5034393825a11c4237819d040a18940a183b7098a23b447a87f111c620dc1c981d507c2227c2f985fb13aa2b149a18ae4872704b423581eb13aa2c1ca3480ff29e61d341c9412d825a11fa05fc46b08e211bc05f412d87f20ed4234812c87f30fe42418adb08fe16b4a0789be88ff0fe423f940f13990fe609684830aaa11fc56d83f915a218aca0d843f160613c42da864d297250543048a81082e2b846778a4c89e30fe428f84830bfe11ac23884d509e1147e096848308fe0424087898b29722a02278c4f107f211fc09684f70e160ed446b846d08de147c31380b9236a2802278c3f908fe04b4a0d8b0309ee1c2c0cd83b5090611c4236846f1a3a235c28d43f989e219d431284830bfe066c096855508d611c4236941b19961ddc2c8835311da1ec447183f9132e15a4a5c810f151919d60e6812d09062b6c2d685af05a225f4a5c8a8314f6560c54a44f1825a120c56d867d13ee292427885af0ca219d44be467d89060ed409685ad08d113c61da812d090611b42378a490cfa160a234c4f709e2332a0b8c2671ae104b6096868513e211a456594cd0a4e120c23f8abd15b62aac2d68171017a297422494d91fae13c638587770d0505c623f812d157a1a144f8862508d22b2ca66852709062b6c55585ad08e211b4237851d1c9a236454887f109e205c2342c12d08d22b2ca668527090611fc55e8adb155616b4236846f288646d433ec13d0172169a234c12d090611fc55e8adb155616b4236867d033a27c42348f3c8cfb120c2fe87b1025a11fc55e8adb155616b434289f1288604f433e4685890617f43d8847f025a2af456d8aab0b5a189428781470d09119e2338aca8907120c09692ff156d1a165418a9089074bfc241468388e211b423786230a3653b42c8435388e211b41a94483a8362be43d8940f139218ac0cd847f15da1944293864d0c122b7431184828cfb188c28746778c02143a33ac0db277519c60f1893c817f17ec27780bf0ad119a621b81d68cb7234c4158ade8ac31364067447f8c5250943148f4108fe04b456d846b08e211bc15289b915562ac40cd853528aa2b2c3d886e709da232444d8a3b0c4e27c2287c47108da143a234d1b51faa11a208ec0c1023a233a245d4ed0a49049e0938029091615ea096c12d0c56515432785608bd7051c72d93970b2516d62f585bb0b6a2bb22f5c9870b5a262a28ad40b0b421e3c3ef44f18eee16421a9c3531ef5137ea218957002e137a255c7450ad104b6a07812d09c217aa102c625076e4e5cad8412da8aa1f5c28a865b15b611ac4ed8ad90c1a14d410286690bf62be42558a570dd613c404581c5089604b411144ab8c5a108c22581e0840b196c3eb89db0c1a14543168adb15b214d446988671192081452b86eb080612ac55c80b911aa11b42378e5d0a3d12ae52b808b294247dc53742058c1a108c255809f25aa02c422582048cd32b6c56c853508d611bc27684ef0dd6022c2558a568a2b145432d899d0cd22f144ff46698cb62674213860d25aa03fc0e4808b15b627dc29a846b08e211bc2fd84ef119a23942b7874d29e5196e32d866903de2b6c236846f0fae14b48da9443017204f4a2a8ad9132e2404a718b0314da2be2334c52d0cb6112c334465b8fae196a334c62b0fa21f3c3618adb08da4b947ea912323ee036ca2f90f50e6644a232dd455141917ae3eb85eb15d6270c30581e50c5619fc5418a7f152e0e8418e865b15c253a41f492d10f864f5456e465b8042354c182877713a629922f5c43115b618ac2f581e528aa2b6429a8a83154e11b4237862703ae29bc22494d729d21c2c581851b26b2396a32bc405075e53245e941d7817a075a2f5d45513b5176622482028ae3522496a456d8c1619322b1c145095115863eb8aea8a2b1f5c50645118e9a2842287c35311da164a27cc94b117e13d226ac8e30ad1133e213820283af11b4237862726b6075a159c31305651316312819d08e211bc2d78d1d0989131e0ce847108de176441b81d4898b23b41db44a58f6211ac238846f0c02226c46486e709e9127668e88d6890711ac238846f0c02226c464944688ff17c43264467956253444dc43f98c4a0edc47a88372b62238c0ce846b08e20d4c3d883e115f22b2c49e856903c603fc95e89da87734b6c44f43b788e211b40a18592876b149c32843938ada17242b8438b88421d9c78b43679a221bac666436597a63d1c6b0435388de11c442640978366) (q (ReplayFast.packedGroup 6 0x22b408f812115fa072457643378fb62bf20e4c5670a6e0de447341218eb61a6c235846d1362095493740a5825a27541ef8005054a273202ac46d08de14cc28d4005825a01544ea80050c8a0cdc4ce80a51fb1001602a8005039226e419b899d087a0d2c02a8337133a048409689d50c3a11b43d894431fb204f49c78eb90a1d0cde02a81c9137210fc0ce8121025a275430e8005066e26cc0a3850f0f620d2ea5689da866f04b44ea83c315a6076e3ea89da824301540ed81211371076e02a812d13aa17cc1db89c883930154090c12d0fb62752052c77727561c2c34140558392001409680550a0a2554a4a934b038e53841f583e9014a026409081db03c22bac2fa8b0683c304b42fb860115c9076e045812d08d611c423781db160e2b945038a510f62067431286ed1136232427a41db811611c4237861d03b606740f087b10fb2226c464835283c3161406881e08527054c0ae81b283c3295c54680df11fe000c1068a3883b7129450641219df6147c00481da80ab00140e4829300aa047c1da8121260627fa090d469263a03fc045846b08e215a447388bf2606232c4fd411f825a0cdc57985fb15c9015609680550be2171c2e78c4b25ea0784583405580aa047c08a812106962832090c055022a047c07f846b08e211bc23f856911c2239c47488eb117e1fdc090808b01560fe44fd846713c50fe60558099011604b428f8009124a12941a983f915c904860908115023e03fc09684f1140e2a1c2aa84ab0ea62a840c9835927de2b12278c115023e11b44d6813d09561f6457789f08957147c31b447f93fe0d2e28f91b480ab04b402a8af315f227fc1a587550fb22ada1a5c0a501320d2c2524055825a01545838ae5140e11fc052809907f20d2c562447f825a11ac23891bb03862a1c211875314a2159c9e78a6687f304b4235846f0116029404c80ab0012294468286ed14d213d472894e480ab0fe423f8a0d15d60154052809909550156236846f038a070c02a85db07d204f497280b90a56169a23fc61d08e211b425291bb09e223b42c9813d00aa11fa278c46b08e2238c2b387530fb229da252c0a5013212ac23f43f988d611c4236846f1c3e1d542ed808b014a0264055834b141a278c4fd86ed09ea23244758e790eee19721a5c00907f10a4e0028aef0392001428e8293066f17cc2fa8adc852700140e4851d052618941a588c911c2243c19b8aeb159607b42958646866f11ac238846f263a51a404580ff0ad22b7419b84f4869714741498625033a11ac238846d08de23ac44d8593094a0d2c5588aeb03da0e0475b44a5a63a12921a5c34b28d212962788aca8697022c07f834b094a0e0429580bf15f11296235846d094914761498625033a04b4235847108da11bc5838af315ca4c74a3483810bf60d2c07f856911c223ac44d8593094b3adc79681cf00ce39a2149c625033a04b4235847108de1ec414992f5024246ec4d485f10116029444d88c910a20d4c3ec8a5108ce2b921a9c46b08de290c2338ab085271edc3d88625033a11ac238846f03c2312c1a9889b0a1e106447081470a3a15a414980ff14fe070c04584a48a3b10648498a9883c304b45798293150d0726002812d0c2e269c9a180ad25ea072498e88cf01660fa408a809703c2281c583862315e62a1c0ce829283c3078423f851c812f07241f4851f03b62ae40ab80970011147e062851e8aab53dc00a851f818200a228ec2231419078630e80ff033a0d4c57c8acb03c213c60f68ec486a706743ec835289570024a21447f8fb227c21dcc0b90a390e4e238846d0bd50d4e55b8a7705271ec4235847108de17f43a983b883c311ac238846f0be612aa002c12d000a26444ac81e10be617dc4c38bc5132d078609689910c3a11c4236846f03c21ddc73c88ed0526265c3d8884d033a257c3ec84c512ed0a4e213812d132211b423881e10eee39e447688e308d653cc3a6856725a2261a0f0c1e1132e04b44c8861d08e211b4981895f052610fc222897712e207b42f54293a92e1b94213861908d611b423787cd0e160a4c28d88d71162072427680ad13010a4e09685331321078609687d5132100560628292800b00540a18005133a04f4a21400583c200541c98143000a1f6c09e944313e1001609e814309e210f400281db03be176c069932a802b07841c9847f06a6005426284f193fe529c274c7d5141911fe1c981e106a6005423684710c3a164c47887f308fe11ac27494690fb653cc55b8577222d13a623684710c3a164c47a888f09d21f6457c8a0d14be18cc8d28fd9151a533c55344e98c3a2b2c3d885f71d82143a23fc1f513e2397427444678dda13d208ec11d23690d4e00a89c906a60f7e3ed89b886a726741db863308da11c430e859311ea223ca538f2f0cba276c4d987770f620d4c1ef8d610d5e26ba1dbc5f7076d081631982ac802b11b4238861d0b2623d440f8837033a08140f581d507c2143c2f885f50bee00544e489b9076f529c4ed401583d6075421b842b03d6119c70f80ff031e0e7c5698015062a29ba0f0c393025a275457981e1140e0674102862502860edc56288ed0c26387c07f932b0116106421f812d14be2a1cac2864b14a22b9423f8b0715a653cc3e28463073e1d3437282f9290911fe3d8867683c304b4319844b03c2109c583847f092f) (ReplayFast.packedGroup 6 0x2bf4312803903b62bcc00d8b07000a0a6c550838b150e513c410882325be229c0ea81bf00b50a6e14d812d00362c1c08f8afd0426281c312803903b62bcc002958307262a1c2d787670f520f344c8429b825a047c57e8213140e189401c847108da1ddc3c684671541084e01c812d05362b949d5870b1fb214b4109429b825a006c5838f2f15424eac7ec803903b62bcc002861529023c7c09d8a870db654f46994213825a047c57e8623000a076c57985ff033611c4236846f0a36235c4268ebd271e510a01cc12d023e2bf4002803903ca04f4503863308964b9405c81e18c4611c4236846f1fb24eac3bb870b091616620edc12d00362c1c00294a725a240e4562842503b6079450381ad27561ffc0eec15928bd076e096801b160e529c56292d1084a294418583e90eca0fac9b086111e3e2a1c81c811f15fa00140ed8a0708620084550878d280a1af453481cb03022b94761839f13b9076e096801b160e529c56292d1084a294418586111e3e2a1c00281ad1e5e2b94550842d131d072e30887c30f7e0fac37b86f102720a6c2a581808383188c238846d08de23544758593027a46a42c880b90eee39ac29241bf83ca1c3208fc78b0c5e04b43e783e9087e11245628a69023e04b47ec8a0700362c1c3e1861515ca00140f2852d0cd1047e096811f15e600143c5862f0f9e10fc5628fd9140e07941c78aa100362c1c3a68d330ece2a1a08fc12d0f1618bc3e783e900364b445834039800a04b40f29443140d006e0968039089618cc3e787d10eee1e2c385801b15f900e60968a07025a00e45628431000a079430287b1033611c423786271136213426388a5105e1c3402dca69089204f4218800503ca04b4a748afd028e2a8443b8a8705e628ca01cc0050c0a1edc3d8819b025a11c4236846f054a2bf401c8a070c4a226c42b889d109a208443887f3105e016c3be8e5b0e1a022c5508a69234a1e341e29405280e16742f2870b14a2146c56f852715ca140c9f6850680b7001409681e313224eec17c8315062e29a452880418e1e10dc8634039825a0a9457e93ab1fb21c2c3bb801b800a18143d8819b08e211b42378623113a006c3f9813d1dd2149200dc0050c0a1ec40cd847108da11bc1094005825a076c02d8af300362c1c01c8afd000a16bc4c889d515de125a01cc12d03b6006c58382a5092d006e0ed812d13aa534409681db0036281c0ce805b15e62754002846b08e211b42378ae5023e0e040208afd0b5e18944c8919115de2a1ca79949700722b143ad876311363cb412a94051542051c1d08e9f1e3a064ca34404180b6047c0ed812d15ca006c5038af313aa00e446a94e9136211243858a690c4e02f46934039a92e1b94a79874d08d611c423788c911c213d42b7808b01fe24ca00dc12d03b600e456289d500364c741ef403983b604b402d8af3000a00e44c885af054a2bf201cc12d03b654fc4ea401b825a076c02d8af313aa001400d8039158a10f40208afd0b5e52744c84041887a18c402082c0807304b40ed80390396264201cc12d03b6275400d81c101fe016c579846b08e24bd4543863325de2a8401c8b070bfa1d4c2b7814fa8de0d6201cc12d03b64c0c4ea401b825a076c4ea801b119e2b9200dc1db025a2754a348b070116016c579814f0bba176c0df8a510162027c0e589910012006c0ee83f101fa00e20e5c12d03b6016c57980050b5e12920dfc5fd025a11ac23786ed09ea22fc4a58a670ea62a1c3578496829f076c09689d528d22c1c2fe846b08de4b547278423150e29443a986ed09f2299a052c4230156072a02dc1db025a0d4c583805b13aa184c70f849680b7076c0968353160e2754234805b236a281c0ce862701161ec409681db13aa11ac238846f015a02ac57281e10149016e0df805b029d11a609681db13aa184c234932b1589129651d8afc88d3076c096835307bf1f5c5834353825a076c5e289d483b700141a983df139a16ac4e4846903b50f7e1a982a507bd11a61a994a707bd119e0a38e5b272e16621dac4670b720ed2233c9870b662bb21a9c0050faa11a423384a506a60de64d894970d8a14121a9c61f26060d4c0ce84f103da0de404044f1a63a525c27f86e529e61d34045946901fe11ac238846f1d6e18ec31f889b1686445447084fb09e22b72282c427136203ac36d820e89e311ac23885f30add0de61bc83b6894b525c235846d263a13fc321911288ff06cc98e446795f216ac23344698faa00145e2847f132e1414234447f8b66119e3ed833687f3121c29e8ce70a050ede1db85b90b660a9457643b7930e0a941dac5ab1315088e225822286f32bbc0404097919e02b430b80b3022a025a1a9ca010b5627fa040cabd0b562ada01cc08100b600e4014434b83ee46ec03781b2839311ac23885f30ad104861f98088814b226c52888c908cd010602081de80ab1c2c02a4005814a0014096812103920cdc3ea8afd054a2b1219bcb03054a2b2a0e4c7d7025a1f6c5834121825a072419b94f3292e109c968812109fe4c720e4c42725a207240968379069617cc08f8afd06a62b121a5c42725a20de4a79874d025a11ac238856711c223541a589b1054a1c2c562861f00a90de656e8aed156e0d4e31782ac86972af49a18ae08393109c30c812d08d611c423784e1292e53cc96886e50e9a))) (q (ReplayFast.packedGroup 6 0x115e303893686f3078c4c1432983c6571a042c52b0a5e37fa01cc5330fb60ca451d80851b062d9c63886c10bea0e3c6bd8435028228f42dc8d8500724b42194c7db0652021451d862f0f161ac42f686b886530ca421b808514761b341c794e907d24b44ad383791bbe084c70443798f1618bc2f643299476326c04286cd0c5e0e3c3c594e907d20ca4a4b8379232214140ac80ab08ad0ca6a7483e925a232742dc85f5178616a41948c7e8b5353a41f492d1193a04242dc89b10f1618bc2fa87670ebe212478f85dd004e317caa6861f047a095432387a70b52244c1cf863e8d9b2e4c3178b2f0f1617b2364cadf17a634ba361d5b518211b063ea8d8a8d731f5470746b3821236da042c6b303da07d451d80850fae2cea359ca3b010a194c0f586b18faa328a2b3d3571a4d021631789b1147608dc30c931d28d253fc042856709d104ae20f812b03851ab613382ff1ae10aee3a882ba8d5718bc1c78036842716e4109469d8d3a0002348c6910e291a76ade91c504a2488a348c27511f9115e2d2859f2832152422b46878d2651da2e7d45f0b9d1a163178f208d0709cc044457b807e00ec2bd45cf8b9e1c5233ec2b705621bfa021c043056d095e3ea8d98849f3d5c12782571e89093e86d824f21d119de000867704ba093c8f54677a4b209448e842e38cc20b8a33ad2270cd24adc39192ba8cd31c7439792b8834b06949b246658bba169c9d3859e85630adc34f82b0813f00a404f80888b6f17e42db837e8cbf31cc3dd465b863a041c74a45ed89ae02f42f6463f90363d82125c62f0de61be44f5824b2719001e4da80068097123c350804a80d715242cf806b285518ee64e8c7f289e2f0a31bc5f70bf230a2318c5f90be6308a28ac5a30b3e057c32a415b82b618c428a45eb905a16922b3c1a525d9028e2b380a30051173e13a82b6840f09c410345b58c3e349a2c8c9eb101905360a685908b33166472145a78bba1eaa2ccd42f1de9164618f839c8aef1bec37a80ce8acf159c014435f86be1e7c1ab45719376022222bc5dd0aa2115a2b7c6d50dae033a2b3c9bb1219155ea168fd5262d14762a7874a8163057c28e409f813e02c22aac3252a39152e115836c8a77135c2ab84ec8a3b055401445118f160de42d24059868e3f844f7866500b1143e00c800f026d141e81c94b50de204e2281d2df08020ebc72f44ff884a4b42096c12d05d913eeaa6813a89f304ecae244f5864a0e72058c0b1005113beaa693ab09de3f62278d54d042a23040c087892b8913be3c1818089d3109c8c892d1026d131e086818e894b1c3c9fb44978bf217d461b448b8df21bcc06744718e1e349a237ca05027511b611582d48623199440a417d862209c420b817d05621a7c441880f0afd11ae23e84ee876b108caad417982f20ed2234d0e523464432233c6df12ad0f9e07e8028800b0f7c002865e8403001410043df800a1fb21dbc0050fb90ed600288a082f300143f4405f80be05e21ccc5fd0ea61eea1c9c43502820424ae541498c1214ec0a443818c0a2f4a1a9c31d06dd0cde2fc8c44864f1f543ed8e1885831f5465e429ba8b6335a109c1411479078621f933a803b02e400e41db8c4e07220ebc4250405072638780bd0e1a4d646934133aa524e92096c0f9017f01a40b740818d86517c4244051843e45c402840678622016e1e593e280ab1b24033403987d253a200dc76d26690016002801b007207c40f981e700aa27c44af843f295a13a202ac01b000a00e40f981e7025a19143218fd908964eaca2191b50eee1c2c02a805b0d062af202dc70b0eee1abc02d838d0346106c1fe8e45010d016e3418b0280ab1f5400d403980b600e415294e9025a10ac22481e103ae297201cc01b0faa016c0028081087e015419b94a715da072401c8f1f10920f2c3b38ea90bb61854099869f15c255341ae8537149a03fc04880be8393016c00d87d50102015419b94a7087e084a02ac05b00361f54040843f0392015431f85b303b6529c109d4ad0769076e50689970cd229bc0e0c3152775015600d853301020704002801b0bf2076c3238777121e0154272420586ea0e62040c1c90382001400d85f9157a27c456581e101020e4c3238a91121e501402ac8d500a9020655e801b000a11ac2d8808115564ecc968903914ee109450f93a1148608341848f651562121c86941c98382001400d85f908d611bc7ec877703922af456581e103b602043089039035a0f9c3728ab11486196c27641e18a66006a0e4c1c1039218cc22592e503be02e409e81e083b7001400d85f908e211b44498e788393001400d85f9066e204410294a713160edc5708aed0a6e042432394c30391070630f801a825b0a9451d89f080cf4d1c9c780672351047e1938a2280b71f6c00d403995da2a0400d8005289e043c41288e50391006e109805b025a00e4562843f000a076c57985ff023e2bf400d8b0708d611c4a56899103c60424503856903822382109c12d00722b1421f81db15e6047c57e801b04262c1a02dc12d00362c1c01c8ac5087e076c579811f15fa016c109c5af295a264202dc12d00362c1c01c8ac5087e1d5c096805b1542076c579811f15fa0014543944f2b0620840e08a0680b704b400d8b0700722b1420d81db15e60014238838b1e2e14445434039825a084c5038431023e) (q (ReplayFast.packedGroup 6 0x13cc0458933280a0d1a369c42723224b44a028db91c221f846f046898c420a6c32d835129e61d3430c85f5007214dc27f919109e2568442786470286244451e88e3086e3614a968d6e86a310fc1a8837c8cb70a6c2fa80390cb620b4358861d0b66050c0f585370faa191c51e890f086e10d446a88eb1b1637943c694050e161c4438984d70fbe146c485849b1c2a381c42881690d1215ba32dc039087e106436981eb08c6118416083cb078a1f5462c8c8b192e55ec18a81450cb631ac4258c7a8da700e436982c10faa1e64382865b1f9a05b464b814520fd1b4e2fa80390a6e1f5436985b3028628f421b84351f9a110c6c04799887e55ea369c7d5083210fc99f957b062a4d043828d6b1b463cfc68f8dfb0dd61dc2221c419259d0a6e01c86d3053608dc3cc880d08862f0a406c5f50c4214dc4068c250b66050c3238a3d122210d441186c30f1a5014449802e901b14dc31085f50fde16cc0a18647147a244421a88230d860e2c36447ef804635323ccc6d3053608dc2fa80390f322f0c64f85370c3a16cc32384ff121e24444418c9c8f3317d401c819d0c4214dc3cc8c250b66050c27f8647147a308c48783e119f11e6631087990b66050c3238479147a244421583d310463d6410c84ff1b6d1e6631084ff2b42191c23c890f1b724b7c1c5880c853700e431a829b03e207ac3f781e1267a0c5c5de898917721bac40f87fb1782215c5df429b8bea00e49db829b0a6e110c5e5861d0b66529c40f864717922f0448789130a8e0514475881b0b2a131c3bb8bbf144e1972221c5370bea110c30e85b30c8e243c488882311c61e6456f81b71051110e0118c6685374edc2fa819d0c420a6c2d981430a6e191c51e890f12220f4c1f084351046529c40f844319f2305a221cadf1eb234fa14dc039276e10fc29b94a7103e1d5c31085f508860a6c32385b91879207e20d91a51e2e50142ed876328c6528a38ac71515bd0a6e40f85b91bea374414d8966903f18843238479121e36b496f89668da717d401c881f0da620b42d9861d0d62225c29b87d50c8e30a45308d50912f00e440f86d3105a16cc2fa8621028614dc3ea8a3d185210dc21a84791b1637946de8ac7234920b63ea8e18903f1f5441646d3a76e1c1401c881f0b6618742fa88970e2a1f543694897903e14ac44b4899a80a0d343668876912f050c2d9861d087e17d43238a3d122210dc21a88230faa225c56f87dd1a560c54187489797e63074375878d280a0254449c70b0fbd207e21f87ef103e1f5462280231ad5207e16087ef0bea0c5ca86830f1122516c40f48918c424e94405481f8faa207a447c8e32a590b9608382e49107208c47181b690b710549a04857828a212a429c43f0f1a4d041e2947e90a3061c3d247df833a18742fa84d70a56191c51e890f07c223543ef484f8c3e17d464f8d870a562882425c267063a1024106821b05f655f4443484384564332420d0c32742423241fc3ab12e920ee10683b1206509d613a88488da71b4c63548398ea654b2416c1f103d62f3a074c423015603a2414d3b318c904b6225812d235102fe22581a304e2033418980c912d246a405f82ec8f7702e416a46679cb634ea271c7d51aa10df620c843f0342525ca34931d267a2b4c15f945f010613941fe837d12fd0dee319844b1e9a510c8da81a30836199c569808706f5110e2fa890f0f764b7c5e58967183103a6a2191b513c203a40e1421b8866138a10cc41d0ece2124aa686f3159905361cf8ad2827310742218273088a0c7c0d18f030436086409c81651cce05348d443d9a80e298a0dbc19b0a8e3d640db810907b1207e6228bd31bb10c1e2008307041a4ef41f183388a974faca6e813689c70eac2a543d98ad20f642714815861225ca406d3a51bc1202e3ea8dfa8ffb529c6cd47df8fbe146a3f7c1f103d62f2a3f6c0c9264634123efc58d11351eee48887df0f751f1e1d783a91b551e5610683090dd245aa37dcc350b721bea263c3a5098d1d86184820d22d5153e2a78a22807353ac01c4659914622022f0c42301560c4c98686ff084609c405582b08b23030c06380288497112431794d70f9e1e54389827106261094125848b277d092e2128449062609c4066824b0bc2044c1fd86e5014e4b643e3880d04361d840c0424b88920c4c138824b0cb24b64053821b0b211fa61848bda8fcf14ac51e47e183d6188438047df921e244496f8823274a2f4c56f8d2c8fbb2f4c56f8d388f77208c3cc47ab841a3d9239ac141086a1cd23cccbd315be317201cc2a500711e5e3cb8b3303ce2c6a3cbc1f103d62f1a3c8cc1d17e61e3e29b84330c3e135c38786ac8eff10cc11595788efb0bfc133843709ae1c3c6c64481833612023afc20d07a91d560f38b228e8b2c2c59d8b2b19de2cd239ac10915fd1c6e56f809122b51c5629595d480e7188403947018b72282237dcc091412305237cc22b208d12061338480893f231424f46f787560dca37ad593294e394a36bc8d525be067426b851b0932167c2d28545027a226c1f081d48da72b7c5e746cd8d8e3b9a334c6e70dd62d8232dc6e70dd631aa13ac3f11d590876077848b056e0ad413a89bb043a033a04fc9bb013d0fe630783f88caf07bc32b463f8f6227f22d4c7350cd11416205865a823f1e1c08f41d18742074211dc6db0475) (ReplayFast.packedGroup 6 0x1ffc7ec93ab1e5e510c5b7877701022e3409e830509522dfa125c63f1752053459c877116be504459084ff175e076c5b78449049613c410c8bb30bb62dfc8d2958317191dc631f8b391752053437581db16de03dc3b88b2081ef11240d0842728d253fc15f820f09d203dc3c047718c06095a39ac3a11dad1bee53c86ac8aab09c422085548d932c5c5ca810f16e91ab6362942d05e118fea2a814c88bf076c59743878c4611c20a6c387176e2ea430086e7029a10fc22f870516be095c590841908864d045b78f3f171a1dc45a6445f854a2ecc21f8417062e3914a86957b061e117c59c8b8d2a8a2dfc1cf86251cb60c7441988372862135c296863f0fe61ddc2c68a4709c90e1e0a686ad070e2a0c5c3940f163618ac3fd91bd168e2de45d283a31d450e1e0a693b70e0a1ab43d886e70d9213dc3158ccb281e1c2c37d82f90f1e0e1c8758735234a1e5c0138b1504562c323cbcb5504562cf239ac7fb0e691e3e21f8ec908c2443c1ff84150e6a46943c7802704ce2c4c58a935516191e3e5a98b5507462cf239acb5116222d8c3d58b3e8df7332c23290fd0e721e848a046c988760c5423290fd0e7245043d08fd68d5b2eac5c28b230c064edc5b0866904af2b7c0488827117e114a0a6d3930d5a1f5c5418b930c021ec43158257165e112c51d814d23ee2e5c58b8b6712a246f40cd80b9172a135c31182a1854211c212bc7d717261b9c37d870504ae07345418b8329d61b245cb46fb8fae2e4c12b9427162e104c0ce8a8317061b9c30087b129d62e5c26b852d0c4e396c41788b1128a2134a2091850a8a151c23d874d1a1e2e52356d39317562e6c54186ad1676053459186fb16c2009c8fb8b708df72a0c7ec87890eee4eac51d844b03462e3c31591f716e2077c7a68305027a05bc25480f90a022e02356d39317561ab43828669150607345c781db16e253ac5da86c982da051c83f46ad97364e4c356830d169d1ab65d586ad039a2a0c5c7831329d62ed40b690748d5b076c5b8414da75628ec306814c89bf0684211820684af076c5b341b38f1619e20b1c12b017e0e340d9882902c61fec37d4163871a13140b18967106222240a0831d071a110c12b821b0f1d06ce05f838d1f9a04aa0b1c7d519650536319844b09bd04ae05f8039025607c43cb81b30d122032095c0bf0072053435c86f50d920e34095844b1fb21ddc3ed85f90b66377c0a281631b6a4ecc10c8e091a92242c9cc84fc825702fc0a686f50fb602fc2fc80390d7216cc364812b1bbe1ab464d46f58fb63082364d1a50c361ae42d9838d07161f6c38a8db48d731f6c705438d8fb61ae20dbc5b30e29058e5e988251036213c0db8dde829b0e3405f80390d12529c37a87ef0e6a18742d987fb02c604ac44186c9109e320c21a814d15fd1cd661b8caf1c6218842dc8def0e6a0eac68847efaa1a207a39accaf1bde1cd47184799a7461dfa240c7990c8d0e363f786af0fde510c09e843f0c664b9472293ab010e1c2c7ec827d0346564c05f8039071a0ff41ff8f2f090216cc42b88839b5633c460a883f87620b92240ce39186e35746ca8dcb1bde34443d884808fdf10fc05f80390da61fbc1e5830f062a226479f816d025620a43ea8d15107e366242bc80d0df6213e1d282e490531f546f947ef807202fc36987ef101b1f5461d47ef8df61f7e2d9861d0e291e3e3ea8d148df71f546e742e585ca2f4a369c7d51c71005e225863301d2510c7a691b5002e278450a8087275506ce0fa81f11841058e37d8bc6825705140a18c90802b510c00a91b502c606cc095851e8d93041c0848dc88d8f1e34733834d0d8e0c7c0d184450a011ab621a865b8a6628f229bc6d310410bf613b8028817f1f6c05f429b875e100422c4227880610bc17e41b7875e089a05fc29b017e4c0c05f865b053600e441693ab1e5e187438585330faa37948da80b9019203a46c58d510866135c35640bf8cb60a6c01c80bf0fbe06dc0f88be71e5e46d43ff8c1101721e3c5fb41b78a6e17d47ec8777036e2f9c6128f2f0dd618742d98c110c8e05144878911122623ac458881b1e56165461185d30a8a4ecc308876509da301423d83a525ee16020dbc5370bea1fbc30e85b30c8e243c488882311c61b2456f81b72766352a3efc0bf053613be0d1842509de112c9d58fd928860204491838d1e051c562998478817f196c2fa8039105a18742d987dd03e202fc38a84e28fbb1f546144799a1ce243a05fc29b0cb618d47ec8777007220b42d9861d1e5e17d429b87d50c8e30a46f2890f08f205144428dbd017e362c37b8aac8f232084475890a8cb700e432d868905351b4e4758f2a8d1339141bd465b8536131414d865b03e21f548da8f2f0ffe3914344465b853617d401c85370faa391432d861d0b66191c48888231e5e17d43ff86af236a1f74344c0b90f22300232dcd6b188a1ffc0138da2853717d401c829b0cb6109ca4b94f30e9a1a6c1a8868903d651a464f941101fe317c38186db23224b44a028c7f193a3234204952d074a0c74a3946898536196c1a894f30e9a109c2fa80390d12327c29b861d0b66191c8c892d1122231fc4478c9c8d130a6c32d8351292e53cc34d86e5084e06842fa80390c421a2438186dd0db614dc36985b30286191c51e890f122210ac47588b10f9a0ff43bb85950ba6)))) (q (q (ReplayFast.packedGroup 6 0x794469882b037a03fc18586eb0a5a135c27988d310ce0a441f288c90ffe53ac65d86230ab22d0c65b85450c225452276c17109da2fc4224878089db05c4224811f041e14442768c0c8a233c7c3b383cd1092176c78894d689db047c224820f18361ffc5e694eb18865514185852d004213b461f903906561ffc0fc93a1041a000403d854289db189c29684d70a8e2f74183c5fb07420c743758403041a0c1c430886510fa228c19d84ed06710c1e10685fb0dd60c2c201828d07ca227c44e887d117e0c1c74b84ed8aca13b2107c1a10c3251a497a8427057e53cc10781150e8d05c629684d70a2218cc4809303236a4bbc05c8e8302e2066c301863f1a5235a438783050c4611c46b887f307ca22742a38d65207207749d5463f880a180c8da80b91202024437584531192234c46a8867294236843118e5d1a4d05c66218bf117fe188c185870f02e1144628881a90cb231a43fc863e8cb3101430180910dd6092c22981e511a631e443394a08a2314b426b865917e231a46948627292a0674218870f060a02f46b284711ae217ec46f87f307ca20dc44e81d90a8e04f42888d688cb3100c37586590efa2f3430c931d28d24bd444994f3011603fc6448c950e9a53941d0831d292519665ff8619263a51a497a9495112653cc04580ff1aee36746bf95310e9a17ec18e833d0cb2114a3c0c1a10c3251a497a8427022a047c15f94f3041e1d1e3a38780914300dc7664897863a1fe413381f9063200dc106822b1de60f521acc6e50e9a5394a488358824b045c092802891270afca4b888fa8be5012441d4050f1a0f1c0b487a89053092c84744f189e2176ca6b87cf0e2213ea3a7c6d710421d3ca2780ff138e35da1adc4ff03b636846bf8d9d1cb6560c4178d77104608641e6874f07e203fc1ad4745a9d61d123dec24b18d11d1620284310cca047c1258d691a86396c96f88a50e8a11641d38cce8e970604a6b4745861a333a332c24b0c7f076c694411fa34a1e34a0283c70bc6176c3898711023e033c3b18ec30f7d122e20283a108b2229445392df1046513c71f848b1cad14a61828bfe8a030c341828cdc89d3515c3d2449d86162772245c13d03aa17440e8439b8bba1bcc24587bd09f61d2a1c3c40500420e844958cb68543353c0488c2680af2c2c0a38b148097015c152804a80af012c9db804b09d2015c21e862d0b063d3456d91a501f3278403e4057809613a402b8adb05a203e45d38b5b0936506c3158ccb281e1fec3828bab237a0e6c58d8b79026a1ba45d2810f20d103e656d82d1283613dc3158ccb281e1fec382870b237a0e6c09a80f9033a0a843d886010ca2149c3348387093a18fc294850116b918fe5d6845327e22032294c6010f6233bc5be85018a8e39da24ec09103562d7424d9068870f2c7c58e8623101a151c26b849c85432c8c5b08bb1170214b4334928e81f31d14593404b89d2015c294804b01f22e4c22581d70fae2eaa07cc0f909d2015c294804b284e2c5c301819b23ee2d9c31691b5089628ec05c81d7237a2e5c5cd8b950c46135c3d882a081f314a42748057009613a48fb81a3236a510c2258a83147603140eb93ab1fb255643c480f90a020e1c3eb8b70870f3f643bb9443027a46d405c863f0cca22ec44587d70fe60e1c5da46658fae2e0231fc7d7171d156631194de809718fca138829162e104c597819d17261b9c30087b10c562a0c8de8b9509ae14b431386510a820b4423e94411192234c45f889b1056252c2a39185172e15743a985590f164aac0de8b750cca012c8ab48298fae18fe447942728aa2cec0f28b228a5313a429491f710522e4c5ab8b67103e47dc5b38267236a112c05c84d70a5a1c3c7eb878d0f162e0c5cb84330c7d20a627485290fae20a4441888fa8aa2e6a441d1f7138a2d845b8830b085e099c8fb8b71147646d45da88578172188c26b852d12dd14a629488570fae2e4a42bc4e90a5218043db87b10cd2215c5ab8b2f08220674a078b170122135c296862708a62d0c8ae88d30e9a20ac0de80ff0aba115c5ca48578fae14a602b885709d111ae2fd84d70a5211aa42bd45517362cec0f2940f164520a6a2a8baa903f0c1417f8b5684071084101480d8c46135c2948a8889d313a49db878e8f570c5c0f0478f8f1e13a418a8ba916be1bac0f08bb70c021eac590809108a6234c43387fb16fe20545a647ab8f1e110c274478f96be2dbc5d486eb0f1e2c843cbc603081e0244a5088651146114a3c7cba909d21e3c2628b388f1f2dbc5af877d8a5a189c3be44e989d2015c9c99411084a211c0d186330896510c7a695591fb203e478184fa89d313a402b87ff108e03dc9c944e997322dbc2178b5f06162ea42748b3904ce46d405c84d70a5a1c3c51d8d710c462eca274c057039a211c5af8b9917521bac9c98b6f08064644213931d29fe51a4a4b94f316fe022c27480ff01061d34a5081a510c2111443e835917190c062178301074e11623b8d45b037d1bee37d84a28c7f188c6b844a991e621c2145d44f075a532212bcd0d289d0536048828b15bd020621783a1063a25e41134057829a18fc5d480810836015c9678b6e80af106c12b843d1c8a1abc9a0933b16be2dfc5a695390e1e2e34375820d04564374866805721bd095e0ed8b388497180c3758256810318fc5cc814d0496) (q (ReplayFast.packedGroup 6 0x37320b8c1cd003e38340b89411029630e420281791be209046cb81bf25be22941808d1282f3504461c821d1b2e13fc1c58e331b9a1dc4a274171839a007c0258d5f02e2112408f8179041e052a0bcc11f1be238341858403086253ac0bc4171803e357c0e68e0d0096365c0b88df1045e052c98e946929a6525ca79808b01fe0d646e64171803e365c0e68893029605c2117c01f02e2365a0bcce371cb64b7c4528459074e344a0b8c6bd1abd055e189827109d9027e055851f0956055c04f40f180f63812070c4050515007e02580e1003e05c470d86e709ae14b4680804d01e2362413883130ffe26dc6508c272a8a104c0bc8de308920c4c138806f00ea01ec9888e050aae02e40618e4d1c2e1e2c05885a482f31ffc6508627062614b426b86e70c021e341e389691b760c1c1498e131286252c3cd88d5117e385c229808b00f638142a1849b07720392078cac10e1e08d41818031194224047708e171bc6188c115846880630c0c387852d09ae1b9c30087b1033a189c21b8d271ae2235c46f83d704da09bc4588945109a20dc4398453288246140ec82d500621a343a180f1045a08bc0bc4293881a51d48c241718096038400f842502e2378c26b852d09de553465084350c4e09046c4870f046a148446f88372b02076470b813d13621e2c3368658851f1c3c11583030e7e24a443482d5046b02e405e91b5194106669ac958082e30874279401f9a9e1bac1558e1b0f62180420881710ffe32840cc801f184e0a8426b852d1cee114c8ae88d31056219c0de855d046a384c1598dba803f378c3ff8ca11c36135c296828f1b760f348dd808b22ba1d3400f428f8c4e14b426b8435033a18043d886eb063a0a3c73b915d0a8a1d343a994091c250a3e20886010f621bac04594e11c261d4c8c289431292252c44d874110fa22fc140855b067d06663ff8ca1033a353c70d84110c021bac26b852d0c4e0f1c68083090332309c150845322ba234c3a6882b10ce06f4147881501fe082c1ae8dba83330f1c6a784110e8e36ec1838e1329c2048c1498198860f1e3426b86010f621d4c8c28943113615642a28e170c5e05842d142ab82e2047c2248d4f0dd6083c61382a10c06103c22988d31056219c0de80ff046a36ec78f8767079a212475485db06ba1a7c3a54235902a34020b8cd4f1b12099c17f81711bc610cc11a8ca1120246d442b8e16846b353c0e3c77d1b1105c66a78d891dc21df465040e1809605c407081c70dce0aac18987ff089232fc2968307046a37f462387330e321caca7581e521fe43ec72090f70e2200842a18ddb1d5215ba183c7ff197e0c4c1388d21136e0c3462381e51d620f92155c6e70dca369418287190e560c1c78682ab197e24048da8e410172188c234c2d5233a11c2155cf0d0f0234846fe8da5085e0aac623840503ca0c0423488a5079a4b7c6ed8e5b09163902155c42f084626a405582ab1bb6070c443888b08020c7407f887b10de0ce474282d2860f3b841838cbe89db1e4c22387ec89bf3b0c37f41c7838e09c418987ff022626dc3eb8aad29d632fc623830d1c8210c420281e507ca1e0477c8dfc87cb25a41e38ddb075a43c20e3c501038e1f5c6d28cbf085e24048da94431dc2159472080b9027a1e046fe8f0d07c6188c238932f06d9071e3eb8aad1b4a071c6d283071e1a37f43c084310556222c3f984ec860f1e34a038a63038d0aae53189a91bb60c741b7836d0eee04f40a385a71c8108d621189a90bc2137c05586731fc2070a0e3c63f188d03860b882350ffe422c0258171046a1d1427d908f033a1c14a91844929d20c2c3eb8aad1bfa311c3c08e410a5a189c0e38ddb079a46ec90180e124b5071e29684d70616548c382820d07ca0c1c71f81c729c20aac8b580e100010c1e2a3830689f705c484781710e8a012c3eb84fa8f0337f41d38d20803f46ec00f919f01321d3e03780288e8f0c7c7dd44fb878e548c38284fb07ca34823a2c1e510510f96195820d075a23fc8be423582e20f9411a44858a5a12122aac62309ae14b46b843e58aaa012c0b887d7060a3a0c6b6826707ca32fc2b2c901236a215c7204555809605c4770823521161f5c1f244fb988e376c278d1bb052621da1f2c77d1ad90d6e5ff82c78efa2fc2126cd370efa35da0b8c24d02e10ace03d8d24849b0934120c44909e10876224831304e2109415980c7055e15549bf821d04821c4c163424da822012c27f84f309de09345ff8d9d18f214b4313860303ca0d6c31789b129d21e2c38583f10e9d093674184ff2a9a109402583050aca32545e68cb70a5a0f94644810f0742093465d89b129d21e2c33683f30d56315c11584fb032a19662d285a704aa1f1227dc7a90f5a410c8e891bf06aa08f448243e5992a3c7c10c8767079a21242ed95ad0546315c01b8eca849b1c3c29684d7179a180c27f8cb7060a5514212810f07420c741c381f904560f9443c89292a6a1d343e086e50de61cfc27d824c87cb21a42ac83e505a515961828e8309fe159431fc1e503b515960ce8c3f183617ec26b852d0e1e189c05e84711ae2237c3f983e5106e22740ec95810a8a04f4a228c4289e710943c69405280e1f1411e8a6a89db189c148c0bd08e105c6025817109da06a414887ff18d21fe43a24291880a180c0cd852d09ae1bac048824b09e6) (ReplayFast.packedGroup 6 0x37c2245cc391b9a1f1c6f8810705360c74245422181020814145814f044112ae1068c5684430e2c185835d089a20046588dcd08620a6c45292df127a0e3c71b4081840a0a2c1858f1b029e088404093051d0611344008c391be20ea422c849d914e208c4d193b31c6502067419545089a200418582ab093a2f3463c8c950cae1734040449d9d060c2c14d88a525be11a432b85c7274a0aca245c233114d08861c58205089a0a2c40082ab029e122c185948106320884867820d0772315a155c2ab1911122e226880119621af46cb444f87064e8428443bd8a62148a102c44d003e0d74102432389364652102c2051e5e28eca2186330346113400f8615064605441c3c0cf29023f649d58783094e04ea191c44b0c661854140c95709b2520409d8fd8840b113400f86151e3e08141458f1b061631e4191838f192a18bc21795450502113400f8615191253a41f487c50dca225a191c44d003e185478f82050646325463c826705165514140844d003e0c2c78d8c8929021c3c0fc83190442083476a935486b3175c28d4323889a007c30a8f1f088a081465d8c7904ce10bc1458bcd1672113400f8615061632243c69405078e033c3858cb7064621ac1ac4323821e151c2ff91a50bca0f1ca02878d1046238c91d808b064616b45358cab047a14f478243238ad215ac23d874d0a120c1e11e87a68503113400f835d089a007c30a8f1f040a0a2c140830712022f341918e8303360814185828b1e36322464a831d0742116445388230466513c07f89a5196d0c8e1c78280860f28ec59c4281889a007c30a8f1f040a113400f861506160a2c78d830706460a047419481019e0e1c0d186331fb24eaca218783027605442534387997632241c38c94819f5204968876520720fac1f493610de204ec06787cd0d761e92140c32305163c6c1028307089a007c30a830b088a3b8463c8c89085e099c3c69405078e0a043858cb7289e2084434835985a608a41ca83eb0f8a08f43d6432385163c6c1028307089a007c1858b6f16fe2ce42178f2f171a0e8422c88a71046513c0d68bae860f0c2c5908bff179a30342178ee1236a1c3c60d80b927ee0e8443788aa85030f1ca408506840b113400f828b040a0a04a7581e508620c2c5ff80bd17fe1e2c4d894810cda53a4385862707d24fdc32c8871027a0ef2140c20529d60814218844d003e1854185828b1e360c8c2348f1f055653a41ac83e908b24b4445394fb060d08ce43d8823037206d419c833d0b9a0a24140823286470e3c102c44d003e0a2c10281e518860c8c60d844f06ba2ffa227c43106160f9605e870f2b0243149fb432386ba0a2c0f28c430c4a11340e6884708620c2c5ff84450c2a1e34a0283c70e1602f49fb8871106a0f940ec4205889a007c30a828b1e36081478f844d003e0c8c1ae835886470c2c218844d003e1164452835d064508161c5844d003e0d74218844d003e0a2c227839f040a04f43c691a5055652d430d830703aa20bc411944f08d31af45ff4205873e111430a878d0409113e2228431089a007c30a830b05163c6c22c88a525be1e348d282350c360f1c0ea83e5827a0816a3f820487731af466e435d889252041ad80eb07d60d740c08909019d0d763ad936086b719ac38984f886b31af4a984323a5be0c0472d82b283971d940e543078d7a3672180c6bd1b410816222878d1e2e283ca0282050f890a2e0a784270516192c6af428b884e192c145418f82ea3ad465d818f0b5e4b4465b42b38d7a35fa145d30305663a3418584030516053c6588df103d20b5e1d48459114a4b7c76e42b3884e192c14942ab8d7a35da149d48328090a2e213844d0c96007a11ac6bd16dd053e22684e1003e053c11a8bf10c062fc40f78f1b05163cbc51d8fd91a8635a43bb842d075205141b28d37276635942d786ee85172fc40f78f1b02ea31a4218828b1a860ea40a08293060a1c9c39c87331a5253ac0b6907f20fa515c840429383de116432b88a71a6e208c9d989a31ac90a2e1c5838f1a6e0ca46b44235829e109c22684e1003e464498192d129e6520c69b8c691aca1d344d8810d03d210c42fd8cd91ad108be29a8bd8829f0c2c201844d09c2007c11a814f045e28ec2258fd927561c2c14581ef089e1ffc8da8c4317fe02e4133855485171ddc18584030516212421093b30ece1b6c566869f04961ddc6218c1b187e051421683a90b5e116445288a9110a206c1b8818f063603fc1af428b86161bac201828b0c061c6c1ee849d0cae40da145cc0d1886158c60d422f88060c2c22684e1003e08d40a78e8d100208bc5e68c9507521272117c40306161134270801f046a053c400822f29d609be332835a845f1134270801f02ea2004746830b080608bc7918e7e829f1134270801f2322109c98194f329064b44746874d136208e465d8c95191232dc2fd810d029e54b211cc1e9045e4b7c4528459053640da117c93d045d08d6270844d1e5e0e2c1c794052906200411a87bd179908d6185824b043b10c4606821d188508be76e8df8843b140c49e415b82b653d2107c3f7064608e20dfc20d19e9007e00f8e0d02e21f5c71d4179862609c44db4171803e38340258171196213bc6af830b0ffe46d4a218ee11b2e02e409e8e831be2099c38782d710da22247ec93ab0eee1e2445d945f1092))) (q (ReplayFast.packedGroup 6 0xf440e5421d908e076a0e4c1c9043a3cbc650421d82e201b421292d11e5e32dc6588c8918f217ec182842f0cae50445e641c982e201b421281c91b1236ec70692d1071e3c5c21b8e131c2e189c3a685fb028602f4a968ad703b107260b8806d084a07a421892d1071e0724ad8882f25be208c4528275043a10147ac8dd31b3a0c1414d41c98c4e36840e48e36839705d409a81cb2046554c606421d83d214a410e417180da1904036804b283a05c213ad41100d903860f280e084df0e0caba42358d5a4d4a119c0c329f9089e47f845c840312a479541cb826a53c481141b59b7607a46444167875e33aa07bc0bd19b9023e24d91fa811b0eac377406d80da02341e78ad30119020607b8b4c80db01b404683cb08361d5c3b3827480db023499e808d01024d0c036808f036a2622047c08d036a02340f0806d011a02049a18167011e185420d82f92952529c09a82a502da3ad40e580f729e2083480a41cb96722dbc5d98b8d038f10d41f2416782ce2dfa040c08d267a02020b3cc8903c6303207bcc5703c62f72047d351011902063c7808d00da02041a881b51312023c1408c7919621bac3cb408f83c62ffc1638c38811b023c113808c811f023c11a808c811f02340ba801f046602046c48ca1086e353c13382ff1b7602340ba801f29a2309c207819b011e378c18e862707ca1c3c05e8e1727ee3f6c43885d7106a231c29281d9093204f43c585a4811f0e3c0408d89194210dc6a782ff011a385c312870f017a4fdc43888c7077a03c2046c0f703460204981863308961ffc8da9443184e3d34060808d011e28ec0b3416f881e45220b3c421017236246a78e1702de278431180fb1432063c73880871c1a1b7426c861525a5023e04080f7011a46d405c87ff1b124c0c6138d4f260a059c7068e170c46063a046c7ff1b121c3c6a7826705fe4c0c613840f0336510c09e91b501722e646dd81071e5e378c21983a5063a4fdc7ed886b10da17342ea87b30f6a208c43d888901e606f4282833906da023c046868f0401063e20786eb012211c499c94a081ef02040368b991002109c32580f70102353c0368b991002109c3258e0d038e3282036c08100da063c6a78811031e01b404081b51a9d063e036818f0d5e072a113c1750515072e0c793050102063c8c8826f184d063e036818f1022063c0ba801f046601b20c7c06d031e06d6152837a831f01b4040818f044e4c0c0e5418f810236ec5cc806d1b12099c0c78e0d29a2309c0da8de3063a10cca8585050e9a18547ec94810f7e1bc409d41b59e5e01b20c7c0272606309a036c08100da353c23b818e80db063c0da817505161d5c1f8806c85174c1400f41b5831e02040da8477194106d60c781b5038208d60ba835d003d06d60c78081036a106c1e793412a720aac15983b907464c52110d20122a2457a02dc31500b506d635e8d88831f02040c781b51a9e31a45af8351087e2fc49d98d6502120e2c6a1822129d235a2110c141086a18942d78aff0756333a0dac18f260a06d421f818f1e3e212418785db02b20c54a2f939a836b063c04081b51b120884113c35d1c19088604091910397092c61341b581021af4650418f810206d40c78d4f18d22d7c69b934317e2041c205861529361d3466783b103960d7469441cb8e1a0c0c7f4882f07c654920c7c1b50102072c113861504424d0c20d82a929361d3411a8b39179a325408383a50a0a20740c742358c2a526c3a694a30dca0aa49a182350515072e0da81cb044f0d7415541cb836a18540408409044e0884a51949b0dca1d341498b3918ae041c18483b1041a0d0443f888110c61fd414684fd04ce32dc0e58c7885271854a4d874d29461b941548235846a0d74083840906020ee418483b1041a0d0443c887f25be218c33883dd051908d61ae8234844308846504227836a0204140822726860a2e1ae8468844f020414081b504431af41ae8d88836b02043c781b51a9e357c6348d3706fa2fc4313860317a6208496f93a50fde350a0dac78f044e0a4c14582d7049606d41d28df0836b041c207824b1be2189c21a831d274a20bc411887b0442120c0da42d78f7a32c2149c24b1b990a2e04087ef04df092c70642278f1e0204140828b044e0a4c6138c39183610fc137862702661ddc27287cf0e22176ca51957f29350a4e3c780810502089c14583511c1a378ca41877d0c4e362409987772b890a2e6dd837d18190a06650837d1799089e04082930fde309a102c5c90b25053e7ec93ab0f06248c06784a681030204102814f06ba357a102c081040a350c6948305085e0a2c5f8814f1abe3c6c113828116be07bc1d48459114e208c4d181ad1ac90a061138081029e357c119c9012886054431981a30c2a0e1a113c081040a350c69483050516053c6af8f1b089a31a43fc93051a6e10bc39a4205810234a4182814f1abe0a2c6948bf1040a2d7c113838b1a6d089e0f7842f0536229496f870d1e5e31a2102c38b089a3b843fc8c691a5208140678d64840b34dc12b8bf0810302043ff82048443066c1194205844e1854040844b0c660884102817514760a02113c2211d060814185828b1e36053c61c8df11b2e066c0f783a90916127411342219e5e0206102828b029e020411082d68467041c18e823285af0c2c78d835d1d1a11344008cb105ae) (q (ReplayFast.packedGroup 6 0x6c41528d6906f22d7c1e781cb0412089c39887b90e564024801879d0d2a093c35d865d12ba1b62113d0050a6201ec6ab4209a8be198498d41cba80a3fdc1d18d4283631ba413393f7036221aa06dcc4717e22f345ee840d2955028603b8315062e34a466e820d010f0a9411340778142000c06d81cb25ae309c68083131b1202bc6dd806d1c363f64a2180771e5e1ddc3c48783027a378c9ed83730aee0c74443808710f6128470940db814232840368e1b00060be40e583131b122ab496b82090a4e14f406d8e050e1e02f43688243108e08e470b862f0ea21aac3c589b10a2a378c2a4822b051e093c3dc8fe6847302f43878627086e08e41de878d078e237c41b887302cd090e7e48fc7042f523c49a42098142072c00192d71942082442380d7042d08e621b8dbb27b6378c18e822b028e4d24ac0421780da2ab405083131b12000c6dd8e1b081a1ec417c807b00ea01bc70280a30da2085c9ed8de31cea0c74115880904c62164197872505963f92104c0a10396000c650831301ae01b470d92d7184e18146c48437155a36ec10493930526041c19488191c2e05041c78de28413362403a806f0146085c9ed8de3041239d41158e1721ca18bc3c585510ef5085e222878d078e054e0a994dc841310dc6dd93db1bc607fe18e822b1cb6051c9a440dd881a1d4c2fe80dd0a8e16b486a41cb863201b40508d4f155a36ec10694eb01c6089a0dac8151dd606ea0d8c40d0f6225146714171890e05c49d44173817a12920b8c4d905d24dac1fc41678e1e02f416a81d90452514a054c3c7072e0fac32540a180da398403682f9014202a4a2193ab1fb23cbc09e870b0eee1f5c6b68dfd062622ec6d28f0d111621bc3dd91b4815302840368aad075a100400182f90fae35b465f83130862369476b81e525ae311a050c27f06321ffc036827f063253ac556800302ce1f5c65f8e41086202848d294050bb6179416f82db05c202a40b840a180da1f5c65f843104fe0c64a758e41155a08341d6840100060be46fe8239063a00849c981e5188e02cc46780ff022a0ce443c92df2b0202e4050874e81531e341e382092ad206c40548509121a1234014416780da09fc18c94eb155a08349d087d7197e390421881670f1a501498d8ec3078e05c65db82812b624b841794167886201b4a758e4108920eb4200800305f237f411c831d0042051c9c981e5188e233c32580ff07da0ce443c92df110a56041b680b904520bdc03d95610e2638bc25186d1064504de0f483ba81bb1d4c759408785d24df424485608023004400781728007007c001407781b646d202fc08726e1007e06b91b4800701b400f8317062a23fc06b80e300be0a94001405f80be07fc03b820d051635b46af8d2904ea00c203bcdcd049a322202fcccf1a26315c3be8cdc803f037400f403b863a0f5200fc03b003e017c03b831322a206d4a7580d701c6000a03bc01f00be072c03682810dce200401d817502e201dc00f81671f32038c522829524b501de3d0831907b20f4202fc03b02e201b415480e3148a017a01dc01f042e059c189817502e201b401d81371002108cac281c30a1e0a040e586e7155a499c7cc86d105a20a6403b8709048611142a54299803e059c933806d155a475412880e322fa496c407829589ce49120e5ccb103d2383209bc03b003e059c0b8910f221a038c39691088077038c10b801f02ea0f443c683130546085c00f817507a21e3422281cb1002108cac281c3007604dc9f584f483970a6410b801f02ea0f440b3831302e201b4153878d088a4694a0385e7059e072c155820b053e0a5440783fd00be0c6c71d8dcd1d4e5422155c7311d1d0aa671d87d71c190a9e69086e71a250a660718217003e05d41e8878d088a0a6440084232b0a298c0e185db007604dc9f587d3064a3dfc1ce42a38d164e0a14cc17122821cdc8994217803e01b4a918171042e059c47f910f036a45f20b3c29302ce340210bc0e3042d0a0670d81e9197d085e00f831900da548c0b8821701ae53ac47f84ad00063b6c0da9133228212dc89442178632007c0ba83d102e201b4a9182172aaa035c03b8071050106d60da828b03d2551c6a7428b895631a2140c78d08921f343e7940705be0b6c38887130bca21440448029064a0e741fe93eb038a10a2127c66d1da21dd2122c07700e200a20b8c06d05020b8c0b88313003e05d444783d0834b1f443e685e30bb61e7c2be417180da007c1718175155a0a4c0b882cd0d261bfc36d940513623ad40b690b501ae132c7dc8519215505c6036828106260b8c0b8888f048905c6140801f00da2ab414982a302ea0a64153817101c6093c33b880114c6070c2ed850f0076469416e93eb034a0a2c3e486db09bd0a2e4d8828a85270ec41d98dba82e356140b8428b9d6a42d439090b0850301b4382427598d202f46944171908e093a036c06d0c8205c20e4d37b1c0905c60e4817100da1d9c42486f31e3e176caa6813b0f9608f43d2421d8a0236241818d0082e301b43d58170839730e45ff81db179905c60b881c9848201b20b8c1c91c1a362413a817102ea01b4277821d194107260e481cb02e236bc1d48d771d0601b41828275181a07bc2028459114e208c7ac84ff1ba5072e0b8806d04ea072c2778800839709d40b883af039205d4036842525a2) (ReplayFast.packedGroup 6 0xc4c057809d046e0adc15880c70051016e061805b04ee0e1a02dc0c3072e0cac124805b042609dc52f94eb0faa0df41afc7db105a0a4c70a427780b6107c19594230491084e9a1834a80b7030c1cb832b0492084c02d837d29d61f6c3ea87dd1aa218dc416853308923aa431085b302860a4c70a8647147a1db448884351046379418f83c10f1a501407f87a726e60602109c7fb0695030e19582490ece1d6498294f3004704ac3ed8b9316ae008c58b409d84ee030c26d809d0111083e29e93a8818f031c107412d988a396c60e40c9886a084a00ac03900b6032400a801f0072111c095837d0842212479791a927563f647548181025a1a7c4f093b106bd0e5e19587ff04910e1e0b1837c85fb0bf4988431f881e17e40dc412d87ee0c7c096437b9e6a0dec38e8723257d0dee962872f25810b1e3ea8bde846f0c4c138841d2a5507d602f82490ff607d208dc11b038507d60fa837d232208da0fac7fb03ea07ac31a82c7017e326a1b9c7d516750d06207871a84931fec12442cb8bf2196a124c01b054e017c124837d069610dc3ed834b028616cc16586370cb50b2e1a58a5f06e509261a0801b0c3a161402f8249232219043b793b310923c7c3b382cb0716394c37985dd0bb614cc03c813b1d5e1f2c12a88070c8e243c96f87db165e396c5c1424986824644124812a8683006c153805f06820df41bd85b3069610dc0a1893d105e208c3ed834b02c61f7431b9591037228f47ac80ff07061db472a87d50a72381a1c1c7d51c290dee1bd837d8fb6194a1bdc34b14be1f6c0a185b3086e0dcead1865a86971f6c3584341854e4644982812b0fb62c5c5c9802716ad0cde19b81eb03ce2c7a19bcb3703e22f2a19ac7d518890cc63ea8bb4865f04ac5d3401b8ff6006a192c6bd17dd0c8e35e8bf2860301d43a742f7967607c45e742138be6084a174c1f31795006e153805f0fb6006c4168c9f23224c1461286b903ce076a00dc7db003600e418082f7071a0ba40ed42f780720f3417b4301879a1ac417bc7670df9006e3ea87db0c6a4c143c5862f071e53a44d886b11bca0fa41fa842b0e16006c70a95a300fe30a40f382f717360f343d686bb0e1a02f435e88331aa221bc05785cf05f211b455642f783ce14cc10942eb8bee0cda174c34b05bb079c3ee4031817a00c2155c0af05690aa618282ff18bd0a9e15482a70fb635bc1e787d515a635e2154c2a700be0aac3fd82a90f6217dc16e81ed03ce2fdc4aa91bb135217141a58d850116348c6c18d870a8e1bb43228e7685bb0aa43ec8c7085571fec3ea82a705d20aaa165c7671e3e0864424954d0bb60fc4379839b02761e9c35d87ca85570aac9d982dc85570a9c02f82cb05560b743ed84210ece1f0c30a83cd1a462fdc6c18adf10420e2c37e92df2b110b2e153805f29a6171463d8d8b05963664218834b1b4656bc2788d81028e1f9a174c2dd05c310741e687670f825534379813b0f510b763ed8d8a85571f6c63842a9855207b40f38d8b29a62fda154cc7118f607cca698bbc854f0a9c15582a705522d8c02f8c6d294e35cc1528d750527151c0a185b90be607ac310819d0a66191c51e890f12220f8496f88eb109a0a4c65a42a9854e1f6c6b742a78ff61f6c15482a685af07ac0f88bbc859f0edc41e42cb8bee17cc6cf42c780fe211a159c30b17c10aae3ea8d7885534c1436042a796ce02fc6c1405f8012017a14cc2ff094907763ea8cec829f18cc0d1814e81f71f6c14f408d921653b42da405f83ba0a6402f8039098a1a2409582a280bf0a6431982ad2686510c09e844b1e9a07740d191a5054a55649cd8e6f1c8a017c07d83ff2a0a183c14a87d5170236c46ea959f19da07c404642a38faa2e0214cc1dd0fb60a6214fc7d51b790a6614c8b750faa36f49818a3b1e5e4be40d68c051b72369c7ec83ff1b6e05143bb879108e90a665ba80bf1b690a563ea8c0e83bb00240ee405580aa45fc7334009a88646d40608075001107763ed81dd083a510c8da80c1089618cc7a681a314761b1c4f08a1b1e0639ba0eec7fb03ba194c3fd81dd0c66112c51d8015025620b414a860f1e5e4eac7ec951b12ad0a563ee95911e5e3bfc30e87dd0faa379470a81450a6e11d2149c51713590a3e3ea8d1e850311f423581ab0ad109d62d585b11c0109be11591c6829f18540a742638852017a08ace5119b5027ea198a63076a04542ef809e849b373c05f8b80802f108422587670432005a0eec4210ece005e3e093ab25f2077200ac015002d006e7b1801b00d61954a4642438b56191a11cd05306620cd48b594ef2471089e761931a8397078c1c041b18e0a45aa09bc431026d017e0d1844b27563f648da805f288505ce18e84332a4e0baa093c437275903de307812681c31064ab240db88620382050c075032e0f9a043c1e908b101dea01844e8007007c06b8077062a0c5c17c80031a6e35dc6448437017a189c0b982a510e2375c41a83e503b236bc09e88528007038c03b800326860c5c17c806d0142036c20580871ada348465f8267041a10dc0b9886b10be0a34372873104de0002043c06d05f201dc18b80032686028406d86052a8a0c54387808718ae333c07b84370361021e050806d05f201dc18b80032686036caa281cb0516021a0e5c70f0c0a01dc18a831700060be40368437017a))))) (q (q (q (ReplayFast.packedGroup 6 0x52d438583e108120aa40f383a90a8e043c169874d1416238447388e910d224b441587f712a60f9c19f82890e7e1b3c53542d3860e1efa154c2ff04ce2f0c0ce8437017a01046b8886b10e2175ca93883506363c1c093416f8efa2f0a0b1cee102970214041861d0c6a058c0e681e717ee30440a3816f0c82052c0f9c29126b2049a0b7c1e718222fdc21b81cd072e236a0b1c6450c7a190c04280830c6a00245e183ab18e2058c170864109fe0f840a583a9021e1c3c25e8547101a11f426a88d682c72f0c15488db03361c3c08a8e4b019e4c141d483e102c6126c25e4163863a151c13384330c3a058c4d68e7906d60b4c43588712a4e231c1ac4115812205bc375811482c723b447895270fe60d62042c08305ba02140fa837d0fb61f540f885b30bf2362c14f829706f23794797834a810b1f6c3ea8163280a1c2c797834b010a362c38680bd10661fcc1de81f282c71f6c0b181ff8b6207ce03d945082c700241a583d9028e020c16e85f9086a021432d4157874607fa042c08501060b7431a861d0c8619140f381f306963b840ab8fd9275646d4a2187770e1602e409e818d0faa37946c5831d08660dc41d18aac810b020c042834b03da1f543ed816287b31f6c24142dd8fb61f720f6c1ed05b90eee2fc837886bf560c5a443478b6617e430e84790c8e0a9c48792df10d20d1c21b8670868f317463e877f18990cee2358b27041a2c920ffc43703fd0afe36486b3020e04346114297828a213a102c61d0901068648584a927ed0636445888d0fe623cc86b40a9921e244496f88230e1a02a2042c08500bd03865f98c0f041a2f7a05acbe7180a08345ea40ad921e244496f88231cb60f62054c3f917ed02161958262810702141a8808529a202145e280ad28220afca3480ff292e4c74041808b0dca53cc3a6842703424c0c447834707fa10ac3ed95a7015202d46c18d49072e377a05ac0b5017a336c19d88c9028e21a414c8d3a8153569c64d80a9193902d66c280a999b616ac2a38ad4810b02b404280a926860df42d980e1023a0d2c0a181eb0faa1f6c6c58437127a20c440d8163016a03fc0c6416387763542070c08501524d0c1be80ad03ea1614070834b0faa0d7a070d4431e5e233c4f093ea815302140468419015a07d421f82972af603843ea8705011a09340b18cb301522eaa0b1c585017e0dcc5b08b4f0cd24d04106816d171e051c84840a983d6058a046c38d017e0df2042c7db010a192c1f49343012e0d2c96b80ad09c61f546c58437017a0bfc14c83e510e2379441a878d024e04f4054408595de023452f89a900f60f34ad287db0e0a0e3431a838309c60214a2886eb08fa150c93c408d871a02b431a808d26961c1418c8aad00a21f6c0ccc29f09c61bac3b0408d8fb60e3414f8383011a0d2c0ce85470b5617d4056861d09ae081453180ab0846176c0e191a501fe122c6c58de5017a0664148448b8f621d4c401408da8863f649d591b5027a1ddc38580b90119120e3ea8de4840b1f546c5877d1aa102ce30e852f0936081451e40ad815a5344a4b94f30d36109c22481a12322340c120875b0b7e520cae2940512fe51a202cc17929a2534c02c40ad8fb61ffc22186b11a0602cc1be85b3017e050c0f5838d015a1224241820f841e121c26c818719cd122635885330faa18742c28e07093612242e585c90b2623c447a87f3106e146c78a958e8913187451e8647086a243c6f288d511d650142c9870b0ba6146a241c293070502ce0bc84431a06161431a8483134e02cc2e28383053e16ac03d8aad043e128c3ea8d511c0e083424d9192890705e42218d0300f614cc382838d0b0a18d42a184a30faa354470386eb168908ee243823b1ce511de0f582f688eb07d423581e7162511b658981f316e911ae0fa805f1655069e3c68a6b280e1b5410a40f78c5e152472b815502be069c07b439383c60e4a117c5fb045d11a6205943e877b188c1de40878862021a040cbb901010536207814c87370e6c10a40e9813e03a222ec37d272501164d38044819307ac06444598bfe3d52227c5fd107108de053823682c705d40b1444d8f0a153a223c2a71aed030e0ba80c283eb0cac0fa401b8656006a05fc4e1017d04ae0ba812a82af055c02f442f89360a72214c7d51b8d108606c8f3a879344e4397913a872b18840f395c9079105763c6940510a60e540ae89268677336ca5d812682471024106833a808b048c7218813008a01ec2cc435ba90626c202cc619084e1f0c3b1875b0342047c224835b0b7e0164a3443fb9916083462c433b87460cea1fcc2a7289e36121ddc6bd1b150e1ea75811f070d069e0d383ba87eb2f0c62f8c9b004e31c218fc31f1a96513c697431f95be0c7c704810f1b690f9e5e1923b07510f861f08c7f03ce3012174c2e903ce07b461243e183da07cc5df43d98d86377a1ddc60f0bde136c07b43b9a75639bc36d9038876f360c04894a4876b05440a742b3860a0aca1d5cc8d03e62f021d4cbc903e632721cec9a10dc50ba61748c9e872f0bfc1f243879822396c612434d9c32051c6f242779a9616ac6a642498cce353210cce0b0b563822109d3870699018e031936680b7030c02d832b04924b341be80c788920862061c05b06560924014824102c500a622480cd083a0c4c057802907f6081a014c41d04e2) (q (ReplayFast.packedGroup 6 0x18742c2834b03ce14cc05988831c2a316c1bf40b38fb6005c29980270ffe0d2c0f387d50bf216141ec834d086a07fc51e405784820d7427495c4804f005c04187db0faa009c028933d0ffe0c541958b23010a2f3c09582931882183c02b83c5234a54342f28bf3058e01dc3f44057828604ac2d9861d0b0a30740968513086a04cc41880ff0eee1fc427280b302d239546194051962e0b741ae812a804f005c0e080170ffe1f6c195808305ba14cc5e1835d023e09046108c1117ce17d4375831d086a051c2048027070e28f441785ab10f622c461194410eca11ec2bf8bd5016a03fc1d18338804f1f6c00b87ff01062f0c16e811f1822051c1208be706ba308437585330892190c0138c230eca40e41958bd5016a4e841d19179108200040c9857f099a0692013c7ff1786047c6088147086a047c608831d04820d742248bd50746009c3bb95c50f9e1c442ed805103021c0c3ad87be80a31d8c4f487a4804f4cc44854017804e005c02880831e5e02dc9a882a703ea0a5415180810bf2015c2d98143086e196a05bc027002e4d44013801700a23cbc041950d0c3a02dc3ea8085036e0dcc5b086bd16e102de797950d0faa02146008323179d017e0f880ce804f01440fa8083004e0a9c02f80b716e631f460185b303d610dc0a182ca816f009c02f801700a207d404180b7294e03842fc805702ae04ac32080130f1213943858533068d055e153843303ea11ac5bd81470b56196a070cb13177e0a4c60540b7804e1614028805f02da07d400b8083052a015c1518145054e10fc79f845b03b902063ea8c8a80af07c423a4027802e0144041802700ae02045b28c6f17ea16cc0f581430bf220fc66940818102529c05b80e1019e2ca4ac18b6a81c30b5c9e340b7977a2fec3f08b1081031f546008b71010a033a02bc017087e038479f808300a207d4a5381350836009c56981e1062e54e402b808102ae02dc2d98107204d02de5a08b55016e2e220abc1e7165902062c2816d1782305c58a8143021a07ac8094057802e106c02881f52a720e7c04194a7026a0c7402b8081019e05740ab835e82bb0cec2348b348103106c0fa95390c6a190c0408855045608348ac40578b0a05b402b815d0b66051483d415d961a055c58540578b0a05b431a808110aa08ac106902f210a05dc02b40cf8bf2033a070c027002e10fc02880831e7e03843ea8b8f183a0eec64b40e18b0a05b43ea8085034217e40708b4f06f23162070c22b02ae41cc0a28372810b11dc3aa82f6804f005c21f805103ea020c2c28e450d1218cc7ec93ab00ca46d4a218e6f0eee1c2c05c813d13c21b7c10f89570be2009c3ea8c0116e2057466f40278be21f540138b8f19ee057460e40278faa17c4219808501c2058c1b28bb116c2183c0138baa81c32f7c0708842810b0c7430e86430c8a06340f88085169d063630e8bdf272a063410d415d8b6607c441f40a985f602a2028c01700a255cc84983eb02970f0c21f815c80a3005c21f93190faa020c9dd94ad062e0144153805f1916303c69c81e70d79014600b93bb062e10fca5683cf1e7e4c643ea80830296069c6008d8118f6337c69581e72b060e8c10680511b3d069e21f83cf08c20ffc9dd831705f252b498c87d5010605640d38d450d7a325a0d3c3cf1dde334435e8c5883432f7c5e78157183905663ea81590336079c62c8c9718d608ac1d1831d08660fec1338ef707aa1c649aa415997be2f3c60e8bf304560e8c82e414b802e007c9dd405180a24342054c20d04ce1ec4219831d07460f543dc8360810b0e8c0c6836e802f020c042801701521f6c0a581f502b20684a02870b035a069c320812b08be2e4a0d6c61d16ce06dc15341a7834e2d5c40f89f9165d06860fa85850c6a06b40d0864109fe04ac4818307165d06b62fc8b67054e033c6bd41a18342069e3ef8c7f0d7a34ba0d0cb8316ae207c0e38b2e82b3020c042801701521f6c0a5858509de053e7ec878927561f6c0fa863500460ee4a2f8615120604d415f87bf0f3a41b4395906a829707d458b8bf7180a16cc095864117ce1af45e18f2f1fb206b460887771846051421984c7102e3582067c5b3052d02a600b80850106161431a88470fb602a40f88b6709de3cbc7ec93ab236a510c1dc8b57103e2e0c3bb870b017204f45ca8433034102a658b812b1e5e18cc9d5844b1cde185423340178fb6052c04280830c3a005c77083c70f1a52d4318814f0152190410282e081530f1c3c694b5015218c41c5861d0a66033c0d3827505a5033e30e82052baa0c7a054c6310c3a14cc61180a90485005e0a5808501060a242fc8585002e0cfc30880cf09fe1d9481c92d107ea05641f483ff28be1f442f1857d01fe06e4410882725be22fc12486bd076d0cfe2fc8585029e0c1c2d582051b0a076c3208218860f17e430e82e18a660b4e0548646840b16142d582770d7a36120a7c61d0a6632742d586471222208c31d930505c20fd200bc5f90c3a16147ec93ab236a510c277801707721ddc38580b9027a05440a78533063e208410288d51a4e0862144c08317ee052c04280091786076c35e86f50c822f9a0b1c791289d052e3ed86450c860214041814b02c64694a0282890bb6085435d8a6a85130a24154cbf703ce31c2144c8db05fe0f1c30e8445234a1e34a02838b0bb6) (ReplayFast.packedGroup 6 0xa94147801500360a940159343066a008c1988cd7104221a40f882eb087e0ec417d8875041a202ca8483c5280a1e343858952804700ac00d843f054a00549dd83cf295a4c6418a8461004e0fac1ff814b1e7e008c147880b1dde01463ea8dd88047006c18a843f1e7e005418b82f92686007c011402b80360a9400a802b00a20d44a538689092e04ac1978b1f175a2d2c19b8b3700b62df4a27882125be014c5ae82410e1a2db2029c40b01221bac0da40518da602fc198402b803610fc152801515de4eec1e794ad26320be418b831508c20fac1ff814b1e7e0cd400f8023004e1b4c01c8267068200ac4c640398faa35aa015c267068205341068366804f1f546d14023866a079c040815918ed006e3ed802700b201ac00a94eb003653a41f492d11b6e17cc51d8c7f0c420e3c6d389b10e1653ac153878b0c5e14cc0648b75011a05540af847f07c2008c35e8db50c8234ba013c32b00b201ac31a94eb071e28eca7483e925a2009c01c80570c2a1f0c3a694d10c6200ac15f95c11042209496f887d00a61c340284053965e1414646402b962e2f0c60887e11845009e02c94e907d21e2c03589b1004e03ac36286bb0bd5009e02c806b011a057c0aa813d29d20fa4968842b147653ac195801500be01cc01380ef0a66020c029802b1c120e5464d405398e20e546c2402b811a53a41f492d107e61e2c3178a3b0bda187c09e89b10e161e2c317838f065627b431d8c8d193a135c4108825063a043c2db88d508e2146c05c805301761264a46859f011215142ee80b101e6085401583df0d52127a041c61f0dea020c5fb4027811a04f4a7483e925a210ac51d94eb0c3e0fd4042802703a90236a7483f1089a0fa43c589b10cb2169c3b187c2810b1bd45fb816f17cd01ce035805900be53a41f492d12b4e0fc422683f30f1618bc51d838f136253ac32186390552392c039954d0cb204f40aa815f01de020c0cd840b03ce323464e84d7063a043c042839b047a09543d687a50fd60e7c0c9874d0a8a0cf47459540810b0ae415b87c1124e313c1aa86f8810707cc5e140739476017c72594eb0552236c0b781e70169017e30c8a6306b501663ed801500d618d402c835d0c82361c6a6870f04ce0bfc02f8b9700e630940f8814f13f2327a039c35d1b0e4c0c2138c9f00ae3fa202fc35d1b0e0bfc38794d100e627e402f8c9e80e70d74174805f876a510a02cc01500d61ae402f8059184a01cc6c382410ffe3534174824a80e7309403981151a9901ce2778c9f05d2076a02cd30300b218645318c9f1b0e1df46a6406b802a0c9ca75806b003603ea035c7db0c6a00541938a3b06961884a7483e9071e0f643c5862f00e6020c1be8057274a1f8441783831046395c0358cd7269a142c16e408380e6005419394eb0d8253a41f48a3b069603dc1c1864b05ba07b412b4073802a0c9ca7586c114760cac1a589b10e160e3404181ed00e5020e00a8327011a53a41f494eb01060114a7483e9136253ac3c58a630156169c0e18193049e1bf2041c635155a0e3438283192aca066202fcb97017e382a02bc64b108d01465b38d7b0fc23612013d45b063d008e29580730dae2fdc41083f8802f10ec18a92cf08ca0fb41e287ec802b009c00b8449010618742c287d5002a0c543ff93bb061e008ca5382a3181e093464580850b66050c2fc860f0a6628f432383d3086a24446d88823078a50148d2878d2a1a0b244eb81bb02d2089c2f28d3903ba01dc11f94c727e6022c72a8429061210ba011c015002e112418a830f27761ffc013933d0faa0a8c64582931ba900563ed8027002e020c00a805700a202b41ae8241276604ac236802280af00543ed8027002e020c3ff8057053e0f84602835d048236d41258d2e802b1f6c0138017010618d402f8051015a0d74120812b00462dd400a8846815b0df414f81f10185017e04187db0c62009c00b861d0b0a1ffc02f835d0482047c29980b3016e033c056864704ee092c10c40cf9936092c62f40b78c6218745e18c23015a090a059c24106ba14441f0405f8fb618c43ea84490c3a16141a5829f18b607b475483cd0a66191c48792df2b1e50143c683bf0e22060409e8e9d0ade122202bc449108a3c6475488af0d4a1d2a013c01701664cf40418017004e015c05987d50ffe0c541958585010a017c1e29405234a1e34a86938913ae089c2f185db07d604f448c9401016e05a416c87a70b021a5c0c040b78656087c3ea85f90c3a1614acf80b708f20b94398873d047102de5d88b6118c62d3a02fc01701661ffc041802700ae1f5404283151a06187405b80cf01c2017c0db8b8e80bf102c2fc805f086a051c72d882f0a66208c51e81bb0b62022c1078ba281c318742c2959f01c21c545c740e180be560c5d840cf86e6017c64b40b78faa021420585f91a060cac224812b171e0dcc5d595831cb6092c5d8882f16c2208c138859d03763a44045816902f902ce02b8027002e020c31a80b306ba090401187ff108d02ce30e81b706f9015e00b81c1002e1ffc01385f9010618743ed80b306ba047c1208533016a079c05686470b5602dc3b2903900ae1ddc0678ddf049634ea067c31d28620e8c662824b19f502de704824b1a9502d62fc86351936317c375824b0122114c4698867102a07e2059c7d50fb6005c3ff80270bf2))) (q (ReplayFast.packedGroup 6 0x3be407b42a180420f4214fc2550e0a4892053c06d155900d620e83fd143200d4053828a852f1f5c0f042958fae08620f2c0f70372079410c4293a4864774129920e85230b8c166428f81f608ac0fc428d8b5219d4394873b25950a2e1f58f4881430654050428989a200fca4c401380263b620e4c01303910876009821c8503004c14540038026000a036c01300d9012e009804a84ef004c150427580263ad2131c01327b5095e009954484ab004ca91424d80263c8a124c0131e19090e00989468483004c5af423f802634a211cc01318f108be0098da48437004c71d42198026311a10ac0131afd083e0098c1a840b004c6d741ff802637aa0fcc0131bc507d60098dfc83e7004c65b41f18026384a0f6c0131c7d07ae0098e2a83cf004c70b41e1802639020eec013195507360098bcc838f004c64a41c5802632220e1c013194107060098b98837f004c56041b98026386a0dbc0131c1906d60098e04835b004c69b41a7802637320d2c01316fd06860098dd28333004c6eb418d802636ea0c0c0131bb505f60098b2082ef004c5db417180262e820b7c0131a8505ae0098d6c82cf004c63441638026353a0b0c0131699057e0098cea82bb004c66e415b8026333a0acc01318ad055e0098cf482ab004c6804151802634820a7c01317e105360098c268297004c618412d80262742095c013181904860098bdc823f004c685411580262ffa07dc0131b1103de0098cbe81e7004c71740f180263882077c0131b89036e0098d90815b004c6ab408184e254649864073802603c40568e191c3601cc97f808080e7004c0398ca3015a386431180f11c0e126c70d862b0c9e383c07780f3101a23643f880db0b2d03ce0098e1b0e161c3ca6c8d8a81df004c70d862b0eee03bc385870f271a362a077c0131c3602b470c80ef0a8e4bfc70a40ef802602b470c8e1b0c56193c70780f11c0e203446c87f100e6328c311849b0b26036e541834c80e7004c70d862d0c9e383c0778e150bf602b470c854701e2020426b91f71b16188c703870f101a235c45880db045e30a4a13807281df004ca718e1a815b004c70d865101c6004c70d86290c9a03c4703864f1c1e03dc70a847d015a2e6c2dd80ef01d64832056c0131c36194406f80131c3619440788e070c52193c70780f71c2a19342ee815b194603ec6c581150c4e177c293847d01e630a4301811f11ae22c4a2086e500e603640618271015a3cea08fc4d71a4e146c05c84990b4201d4037816102aa0bf409080b0822b004c70d870b29b103ee313829111be20dc093813d0b4245d42d140f78026314470d40f38026536c70d40f180262b6c70d40ef8026386c3048607095a267a075c7390e661c9c93e927f25020386349839081b7066c26b88b111c621341408ec4819f08ac8e540c988923f5a061c3e90b8502fe17c8333050a0a1c7bb40bb8a8e135c7e98d26808f008402380131b12385c65080bd0176378cac088330fe61c3c1de80f08177004c6c4870f078e1e3405e84370c4a01ec70283bd11be20dc439821d02cd02ce0098de31b1234049ed821d1141011e3ff8013004236247708de3184e000c2259443236a18cc0328f4d02a2147c05980ef275639bc36d82b5008e340410e822b21c63e140d590408167004c03682628043004c041806d00121f5c6ed8e41188e32fc0f280b31bfa00841868d208167004c0f284310c4a01b46ed8003078e1e3469083ad061a0bcc90388a525be54cc8ff406b828e4b7c442806a8107512c54194550c12181c32880b3010602dc05d87d71c7232cc6e78df303ca560a05dc7d71c69020e05986512896181c3049455150602dc32885411db6020c05a87d7195a32f4645847d093616b4087926f0b82419205ac7d71971020e05a80830fae376468f830d01b5020e0f287d70106371cac18dec816b079405a80bb0fae38f205dc7d71bee346c1868020816b1f5c6ea40b3a8961824a2a80b30fae30ea059d4552896182430386510a822a0c05980b5016f03648da40b58fae2f3a059cedb016a02cc0e687d7183a30cc0a3847d093616b485e926f0022124205ac7d7188102ce3eb8c44805f201c2c7802e815b1a1434095b2811b004c6a795471b7502160098dbb1c36378c206831d0cbd020e2d6939e8103381c2d68e1480ef1e1c16140739aa21bac707406bab02469c1b6405f80263a6202ec6e90dce356a02cc01300b1016e37486e71a9101660df8d4280a714f40b8401b8742006a028c71102d211bc3d4403980ba05aa011c799004500ae3d687af0d4604ea013c011043d008e1d18352803710049c04017a80645540e240159a060e7427c401380360054152802b2686008c00b841b0d120d7498282ad002619049c883370c361e2437284e50e16009c69a82a70d7a321a013c0270ffa2ff45b685b90e29009e19b94a7004e4d4431a805100722d746b18c670e02350201cc2fb007101465a58d1712c231545048cf28073099c205820d051a217443288690fea1dfc66b8b8a804f0c945e540178046006c0159343054a005419a833103e2016c0288cd7020e208496f80590072014c0138315002e187c16093a510160f148d289d70bb6179448c9401051e01dc41d4059802a006c152802b26860cd4011833103e2016c0288cd710424b7c722950d11220b02029c0150036) (q (ReplayFast.packedGroup 6 0x345204bc6e90dce3322043c087012e45ac12f91b2812f097412c9232810f480c933825b22f901fe220943c80cb06e41d9830d00aa002c07b8065045e3fa438683d725be229404340659a0653ac0f08137080a100c200821902d606040098985054d01560f4800b01ed00de0098318803f007c0bd90510972413200fd09d09724282005c009236a28eca2180c50182007c01b81c100161ffc02a81d100da01940a6807f083e06dc08d852d01a6035414f4065803e00dc0f38623027a02e43ff80fb00aa058c036818f036e3cbc07c8fd9275639bc0fc853d0eee082436f84331ce60a6410081f0801728ec3ff800b006e019404f86e90fae3cbc7ec80fb031a079c0fc87770146070404b804681471ec417a8145074a07c40b9811d0336053204fc03700aa002c3eb816280cb00dc3ff805503a201b412a870500ca05d40019443013e414c1118f2f13c1027e00190fd030a48b2032c0090095015600f80652756015403682e30ffe517a032c06501a246d2032c00b006e01540db86e70ffe03ec00982b500ca00dc3ff80fb013e070438780a2813f027c48080468147002c01b818d081a004c15a820b00aa06dc30086e700da3cbc0fc83a5010a1d4c0f89585029a0ae443c88d5236a02e451d80ad03cd019609c8155043a07e403280ce80ab1ffc01b821d236a007c00487ff006e28ec7ec93ab297a510c06280fb0026028c0fc806500aa438c11581548147004c15580c1007a059202ac013015e01540f3944325ae053407d81f900ca278411180a3093606d429e81fd090e0554481826e81473e340d5904c803f1f5c005c7ff0c66112c03680370566007c51d8f2f275639bc36f86e10db6028c9d792e51e9a0304004817704fa255c4f080e90c26185c0058a1504aa07b40c0810d20a5028e797806500da09248714037806e18cc8d28e450146056a01bc7fb00060404181843d0c663d34a2187ff098a39144c9811f1fb2119401b80a304821e2c0d6816f0266041c9bb92f2820318cc8d287ff0146391411f40a38ffe13140368101045e028c08a41018ff6040403684c5043246d405c81f508660a64435819b05fe1ffc032800303020c74a9382491de504063fd86e9288604f43ff84c50146047c107812b02fa212c09040a38d5e000c232839f27761ba413f819b0f6e1ec4a2180a314763f649d5813d13c21ddc104821f0ec205740b9815681471fec8da80b9288604f43ff8205088e10cc14c886d023e3f6444481a50eee1bdc0af40578cde00da009c1a300ae3aac03680a306260c5c17c827f022e138496b80a7002607040df81b901f6070c0a68fe90e1e02f438684130c0a09b44178833104621bc0dd8f5105aa0414080822d059d004e05382f900261f5c07b822f02ee086438683b3080a39fa08bc06d063e1f5c036811701ed015e7558003083a01b40518313062e068c02b804b05d60c7e018815485d707a41754031837e06e407d80310385068e8da8eab0006107406281a30896510c05183131cde55641908f02860f2b6ca26867885fb450c47b912a85ef0bdc5e381ef19350bee05482d0835f17740d742f783d2078c61042f383860bae3eb80f685d318a42cf82e18bba4aaa16ec60b0cfe0b669558020806300c40db42d7852e1f5c0fa83a70545035e2d3940c81473aac06b80ed06260c5c0368aad236a028c16b87d7038606dc0df803101f50b5e07b81e5022f086c0ed822e8147000c20e80d701c601ec03a806f0146045c19083cd06ae10e433d427384e6026c04484dd0cf90b4e037807501be03642b883008597041c0f195ca83a307440b18305047d0b1e03681b9061a054207ccf2f0c66112c51d800928863d3407c42b383720c14117427d837208640f7817683a30bfc18580fa823f112c98c8003277502de5fc804a815302dc32880a8815b188c69340a980da03cc3eb8633036a131413e8e450d5e3cbc0a580db015a03bc08f81ff0336103c054414f85fe253a0a4c06d02d504ce0e8801b1776053c0998a490172506c5f984f70e1628ec3fd94e302922fbc5f18bed17d610343a991850c46159a0e8c01b1776053c099844b03a20e7c230841517c62a0c5f283a317a107465f4814f0266506c5f9801b1776112c0e88b0f299652e4a718bef17c62fb43a985ad29c652e4a0d84f7079e52bc127926483a3053c099941b17e6006c5dd8a3b0ff6538c5418bef17c62fb45f2840d0ea60c74227810d28e504ce5f3801b1776053c4e281d08037006c5f99455029d006e00d87d717cd006e00d8b0f033a053c1598beb0c56332ca0d94b90eee2fcc5f187b10c021b9c099860717da194415291a50732149c5f78be51286252c31281470a8e23ac45f853b0b290ace5fc814e8267512c0a7401b80362f9c15282c717dd006e0a7862b234a04cc5f28bef29d62f84159801b17c619fc0e8c7d717e5006e0a081e90036074445285d12b0d0b1e0a7862b02662f9c327941b237a1fec5f58bf317da1d245f14133829e18ac8d28be5086a18940f495b125be22943eb8bf30cfe2f8c099829b0eee0324159405d80ba359a160c2c1198e000a160c3cb00050afe330932485730c740839500856f05b413a884720fa094483942a9853e0aa43eb852d036d0ab607d80cf03f10aa6296821a854f112413892d70156108c0408e9085470864202842d03ca) (ReplayFast.packedGroup 6 0x54349668f3e800b4eec152843f267e002c06580c11a0609d40b6800528d6006400781312616002cadf801d0c4e03bc02c820d01b6006a077d015210e041c1848132803b0a040b38309210d00169dd82a50016032c060816d04ea10fc99f930b000a0a040b381cd0612041c8439155203100161d8840d04ae1ec4313801d041e10d418e813306121ba4002875e803b18140f181cb01b60b2c41083db25be54240e9801d00b1032e9dd82a5087e4cfc00580e904ea05b479f80ef04720854065811481df0c0c84a811b0456071c3138437059503a6a0282c90d9a275a06dc43502820b2a066c6bd045d032e0f18107086a050431395ca818f0a740638f79050a3ea2063c283050e465a03bc75d00ed02a623e804e81230aec765404f8122013c0da80a91c06314402780910152380c0da862b0f1626c406385150bba512a063c091009e06d40548e031476326454180cd1c0203c408580c71c0e2e4431383928153024402781b515060bec066804f012202a464c8e5b105e251406580c71c0e03c4085841309c210d48c2874d0dce18940a395cb01fe22c441b85850c0a1ec40cd852d2882051423d857f1c01032e048804f1bfe2fe40da40c78122013ca2a81b4809f0bec06d80e9138a032c08980f102161abca7180c7009e513c7a88e2881d3036c08980f101de03cc084841b0c16529c09a9341255603a2084c10901de04e49db8d308273032c06d80f102162b7c5fc8dbe8213036c07980cb01e2042c1c08bd30c062fe471140f38226012c5fc80da81df0f2c73180da8197036ca0d80f310424b7c08980cb16ee1abc0778b308197036c079882125be03c4085813902aa032c6e38c810826160ca71813d02123702065c0db10424b7c09c8155104a2394357815307961ea406587ae82a703c4085874d0eda054a09cc0f3054a370c35781131b8610541e593411a124b7409c40f390424b7c06d82a501e6055406a870d1b1d055672d815481e7036c08980f30096346459840f38152036c41288e501e632b41528ca9089e4bfc6534155950603320a9c459194d03cea0d80da81df036c08980d50e1a2da206dc0a903ba036c0668435022605c4078810b00da03cc302843f29d207ac19480ef02970b0418740db81e2042c03680f30c0a02a40ee811302e2030406d8437071e07ac194885b01dd044e6f482c1277503c6089934301e1044e04881b517f203c6a0780f1012206d426281dd05a2044c0ed80da8227024422181b48123044c0a580a901220bec3eb8d93195a076c711414b97f2052a089d455029502460a5940f02161f5c0a9844902960554218815b0a7e044c0488e230616182c1018dbf02ba38742ff865705b2012a0aed2ff0295044e0a581530a7e042c31581130c0617fc8de8e1c8227052c0a9853f02161f5c22481550862056c17d95b71046229c185824b1c46080c6df82dd0536044c1ae804a82ab0554224814b02b60bec3eb8cad06ba133c652824b0215056e0aa82fb029618ac22487cf0eee056c0b287d71ab219fca758a831a6205746aa41658fae052c22481d70c561f3c3bb82fb0052371ca758a831c5a05766a980cc82b7052c63081d727f505568fb814a82a719440a5c06d0fae03ca0a2cdff1172380a027c0ff257a013a084c5af021242247ac413990b603340b69076825b1794326412382460ecc1d8818c824705541d7815e823f327c0f18c24800f1b8400341138fae2e8a085c14b26f2052c315810b1632047c603840d022630bc54191bd019a30b4027831d074a113c3a99472823f1f5c3fd8c1e82271f5c1528c1e8217052c0858bf91855042ea2a8c3302161f5c60f410b8c5646f4616810b129221f454180cd297210fca0a8c07082e1d4c099812317ad042e3eb86e7183e0e64a5c8c06819b03346ee810b05f602a464781ff0c56193c6f381db1afa176421384251826092c69e40cd8226379c0ff80d51afa02a416880cc82272fe40ff410b8fae37b2066c1db191d031e0d4804f1ea2371a040c675051a1cdc398923280ff002c423406980d24c1c99695c5138100d62a185310d3900a620e8013046e11240148271018e03342c882731e9e00d2033c237089203342c8827100260bb40638029083a09cc01a8069235201fc006808101161c442f082290e16019c089810b0fae070a089c1b902a20c34a7582d68217095c753810b0fae06da085c7b10c4e1b9c29684d70226114c5a187d7040e2324a7581f90636235444281e7086a146c0a3858d06ed00d61578034820705340368294800b0ec40ba820d04fe0cac002884707a25522002c1cd04ce045421d82c1041e05041f183dd04ca0ec408188790009040e96f8885020651e2002c06d0432099c08a843b0582083c0a0826904d60f8c1ee8265076204b4106840902460ce4002888d106a3cec081c0b90c4e0762002c10302160c741d8814107de0db435b82310009047613b81b68237083c1158114822f101c208816280b30164102410d84aa06c2082c1e70c4606d40e492c8814301bc05041018e4e432207cc49309221a8422b40e982da013c16892dd2025035621d831508c60fb406084210ca1034e24d921881a305ac38282550ec1033e305806c818b06a40de81bb020e028a060c3c51a0d02fe05f8f88815b1ba40c040a3838a078c095409f82a60c0204bc0972bae)))) (q (q (ReplayFast.packedGroup 6 0x2144a4808d10fa4b5c250814c80a3001400383d10006065485340458b0a0104003800507a2000c00f839f00da002c02287a50eee1f240288073038606343d8819d086a051c206831d06e2221c44687e5106a0994ac080b900a6269c79d804680a701b4002800300163cec18f4051800e00141e88003014e01b415087d7134e4d2c3098181002e0342022c041000e00141e88003005601b40b48047134e4d2ca7080df055101060158005014e001c036800b071e46943c683c1078e178c2f2800308ba01943eb81e7031a010402280770f4a05a43b4831f0a7a08ea022c0050fae079c036845d03e2240c17a872b2455010602788050da2034a015c005014e0be4399830d043a0c24681871102c6019c138818d005607c40c380410f1a1e92020c005043a340c053830d05f21ccc184816304e2019c0c6802b03e2061ca7581e70892002c0e18007073e007c21a8147063a1e943bb8371111a20d4ac080b91e7500ae002806d29d6079c224800b038601cc003839f05ea0e640e08943078e007c21a831d00d500a600287d70dd21b9c0b181b7015e030a00fc00500da07e43eb81f4803705b413a90a0802b05b413a90a2801f1c149f6853d2136013c40284b32139001e00780050fae001c0b186e90016070c0ce806d014e0c2400a801b0f1a089c00f80fb0632226421b804124060634196886a803f01b40028015000e006c3c68227001e1f5c1c781e7234a058c05383090dd2007c0148213000500a604a81e72146166c90d85872459007e3c68095027a162c43b80032459006e00a8005001e1f5c0038163014e0c24374806d00360c64147942923965584898847280370054002800f0fae001c0b180a706121ba422494eb0e22079c00d801f0052011439b80510056021a028c0e300f6093492d4045a4ce01ec12640298d9e15bc7548003011a098c110401f809e2014298849b0b79006e03680150e22001cab0936b0f5d005600780050fae001c0b186e90016070c03689b1280a079c0fc814700360c646818015049a05b485a90b30e3e1c9438290b1215a14f4166401580da0014003801b0632535c2f285e30006112475495c51a06002c4d89405014e007c00a812f1e15007e382809d01c6007cac58300803f004499691af00f6013c16685310ced006e002800b001e1f5c0e189b103ce50140fc8147086a001c0b180a706121ba408b819d0f62006c00f83e501f5007ea0281f902c611246818e910466571413283f707da09e409d801f031a023401d401fa3421dac0928ead00c6428a00dc0050016003c3eb81c31362079ca0281f9028e093400d4007801e1f5c0028013000e03ec2248d0304e2007ca028e90803f003c3eb8005000e03eca7581e700ce0634009801f0382048c02881f112060bd439991fe803f001400787d7000e03eca7581e700ce06340098179029a01ec02786fb0936007c02881f0803f013c08785ad01ba1ccc90b401b936205b484c87272169001e002800f0fae002c00d81c3057a007c21180ab0026029c01494050f1a501c33685cf1da21aec00387e30f4d00a615e821d04c60a3c05e8ef0803f004c44c89a903f207040a0824d014e087484c828f00d246fa00dc0050016003c3eb81c3086e0af4009814d0c0a006c0e08847003e43c4014818d11320932014c329074a079c1c781f8803f001415e821c80370af4009800f0fae001400f821d0035007e023838f0c5e02ca00dc00f0fae001438780130016070c05e82bd014e226414781f91de20b544388835024e56041b481e70f160aec8e7400f80da00140058073001e006c00f8013005226a411782b302a2226416b809103e9007e0228149001601b407b8005019a007c0f24045800a01b403981490616006c0058449003e08640f2824b0436027402281f50f1a027a022c00500da002c03994eb06c60b5c053401f80da006c007800500e6171403d870504aa086c2a18484803701b4002845d00ca029a007c06d03020014039800f08ba0ebc02a8003058e43c2007c00500da002c00d81e5001e53ac4d886fd008a093a007c00f0006001403680730036115414b807b009e3b6c047401d801601b407b8625033a05e49a58a6325ae08bc0f685f1043602f438780ba8037003c03681810006001403990f1075a029a007c00500da01cc159830b29d605240bc8020800b003c001846500da00140078181087e000c99f8219001603dc313839f054a4eec1e2827502ee07d408381e3086a062a007c43f0295001600582c1000a003a00cc49b009d003e21f933f02b204849dd830f0032189c0b0815f01b6055a002c43f00164bc415293bb000a0694007801904ea05b479f92cd048256fc184956a80330304074400fa776002c00281a5054a0b2413a816d2616090418486e9041a559a002d3bb054a10fc99f800b000a028c0e2812b0332189c30284130286003c164816d040a10d49d283932b9620bc41981a101fe208c45b80c501164c2c00581c50332050c03681ad06121ba435e824b212a428c22381a7057e4e840299087009e1bec16682510a62007c261400f801600140e282a50332050c313843f267e04ac05193bb00da531c00d81ad06121ba435e824b088e069c0608d0302da0814a358e87213a428c1c98019001e3edc28c849b0622068409890a5009e0dd472a401b887e) (q (ReplayFast.packedGroup 6 0x23fc02d8049000e33140a78cd480b7014c624805b2019019e06c80df06020b4c04488ff0e0a09ec353813a80cb1944001406380ca01ec8ba806280cb000c314819505c21682031c19528fa000a02fc629035e266406b40598bbe04b202bc59105cd01565fc800280a7483c90c80372455014690680432411013e00181970c1a4b541f5893f01be02640d780a0809b065c0ca80030c5a077c1f8917700ea036428f81af01f90126368804e808f12fc02740458b5a013a021c4b9009d010625a804e807712cc02740378962013a01ac4af009d00c6260804e805f535c02b402b819e067a014c6970511009e33f806c803f12ec027401b8036000a00ec30d06160c14660401b83661e2c95582e915b64c042d340178b76013a00ac02f0221004e13095a5025215cc3b9857b092500461818d82801f5154036400799fa2f540878ce0800b15b4036400380da0014003800f1362501400f801b086a004c00b8625028e0074039816300220be400183cd063211742248d0329ae57142f185db0eee005442e802711f6022c01481d512f620c40f887f11cca14340828487023900a60028013003a058c00882f900da01cc003800f280a000c18c83cd0892340c013801510ba23ec04594d70bb6250403f402784ca3ce41774015801e01b400280130022001c00183192b8a1ddc1e6845d003a006ca02801f1362005c0a38625086a4b7c4758e591e56017c03f401180da001400e80730026058c37481170f62003ca02801f003610d40ce8007002200542248d03079a3a44053818d011a0994184803a803b006c0368005001e501400f89b1002e051c0098007073e002c3eb81490616100c1518137014e11741e68003004e065400e401780da0a5c0f34015800e003c00895c50f4250144d8800b02da09d400e401180da001400794051362002c00a845d02da09d4008801c802b004c00281d100da003c4d88007079a011c053801507d2559432582550e0a45ac04687d701a2060200ac3cd1362011ca0287d10f9a3cfc2ed87a1002e065c03d88cf006a013a009c0150026003ca0284491a0609c47484015802601b4002800f1362001c00a845d079a011c53189b70bb60fcc3e840158026003ca0289b1001605d40b68275002a007600e873902010076852871f2141006e002800b00da0bca00ac013002301b4002800f280a26c4005817504ea05b4053821d2346019484a87d7051d003e003806d000a029c00787a30f421aec00894eb071e53a4355821d07e20fa41f9851d002a004c00d845d00ca1f5c14791cd0f72472c2bb80e08037004c1e6823d00850056036800500220e3c00f94eb043a1aac00780a70e16001c00595610632005403980f700ca09241178149033a117477991cb04ce100c1e69355015900560368005002253ac18c800f2ac2087435594e9071e029c3eb802905590046003806d000a003c3d087a3014e002c0088015003611148d29407078e178c2f3845d058601943eb818d003a070c0f3814300da01941cf802b0206211c302837905ca03ec0e487110add00ae35d80a50156108c497828b0d0e16fc348401b802a004400786bb000a029c003800b00da007c1e8801b05421f5c14b830d01ee051c01380ab084605e42e7402780da06048a8814901a208344678193210d006e00f80150022001c0368005001e1e843d180a7001601cc0c6801b003b55848a8879502c5006e0c6831d00da01cc0e1843503ce0f441cf801b089205e4138806b0f9e053443c85e30bb612840f8857d0af2046402485911e75006e036804725ae0c7a00ac011000a029c003806d00160f041e6807908ba09d403287d7002a019c10e9429051e425200ac005014e01b400383cd08ba01943eb83c10022003c005956102c61ba418480148023001c0368005001e029c005801300060c641e083cd00f21124388845d04ea3aa4032856f0fae013c40281c915ea079a007c005014e001c036800b0056010400883cd08ba01943eb801d001e1cac374801b0026058a007c0070022002c03680050056010405383cd08ba01943eb801d00f2007c0e18141004e005400d86d10e6e013c84f800f0a7a019c0184027800a029c026800b00da001c00883cd08ba01943eb81c30056010400e81e70c4a01e400f8141086a06743d88013022e058c18c844905be0b6c1a28349004e107c52f857507fa07c40db8705063617f42a384d70a5a39dc44a9090804f211c15b9070803b001405394eb0d560a3c01b8005014e002c03691c90da21cdc02791c50a7a0c7a008c04100560014053800700da000c1e88011004e1f5c0f394eb0f160aec147801c804f00440208007000a0f44001802b014e01b40f094eb0f160aec124801d8f4a472436887370e56013c8e291cb0a7a4f92008c041000e00141e88003003e00ac005806d0b0a011400882a10fae03dc0a380270e563c4c850801d0326233c12a40278082007c005806d0056011400887d701ee051c0c08007000a0f442c282a10006029c0768149041a009c467819322aa421a013c1810e0a034401390a280231614002801f001601b403981c3031a07c43d8819d0c4a051c20685fd0ea6151c00881b7129a4612008c06d000a01cc0c6875300a2007c18e8003000e002c02986e50e561ba4850816300220d3c1554053831a1d4c2fe839f0732) (ReplayFast.packedGroup 6 0x267c00080210016012c075802500f601fc4cf80210016012c228800100ca037c01380d9006205d4004800d002233ec1218c9b04be0e12008c0a909d633f402795170079003603d80010016004403f899f0042012c03280d9001a00c2008d2c100764a7a006c7230a324a6a005c07b00fe267c03280df01b20004012802100160184016809300ce0084228800d015233ec008830905e235242a982b480030194000801f004a01fc003807b01b2037c035899f2196004c228806c80270084037807b000e267c09f8037008600ac0198061005e004c031402f80f6018412c8253005e454c34c808c8067012c3d687af007a0a4c365803280271464038400180d601bc03a807b003e008403280df027e002c03f80010026022c4d58039004a1144089802a8073097c129803d23ca1a7c47c402b80f6006c01f4013803e009403f80650016000422880df00f603640038021002600c4027806b007200ac063803d21963312015c8ff2076198433186a30056025c12f92711f4e4a94143855f00b900e6228800700f6008400780890d6a030c0399199010e073c39790bf032249c47d39067035600e201fccfd008a33fa01ec25904be0122009c07b00d6267a000c0df000e01ec03a8021009648644cf89ab04c2124c01f805b056a0004350801304ba330c90f4003807a000a02bc0570005017e02f8002811f0354001408d860e000a03fc64f000501f6064800280d746f4001405b8c0e000a02cc62b0005010629f8002806b1924001400b800601d403d80250c9e00848bd805900ce00d40058076806b000c06f80d908a246f4001807b00ce0164010800708ca01d48bd800d006a08440638d49198a02a412c9182806b000c03d805900421a1c183400d804233f418483031a963614061800c803f000c327800700f600d402093ff2496267c00f923c808300848fd8041247a26ac52292510e5e493a020c003004247ec023924f00b2494c033871d24a100d600180250c9e001c03d80210082010c01b803501b2037c02d92431fe601640c1405b8006010c4cf89ab148a0984a7080bf1fea0ad40998f97032245dc67290b1039e162463340358006001c03d93ff133e48fa012c0030c9e001c03d8075004a00d4883808d221500d600180250c9e01ec02d912500d64ffc897899f006a445a035c02121f2036403589ab148a0f22035c0031f8a449403480590a3244f2033c08b0599016e00180250c9e01ec010806b00b643d403e806900ce016417e800f05221c7403f407da1ea26ac52291290e5e449a02dc00301be01d403d80d9000e008403e8043006e016c4cf89ab148a0984249860721b625ac15a86a100260964661914480b7000c034805b00b2146488e406b80064ffc4cf806b224600dc88a406b8082007c889402591ee000c327807b00de1944001802101b2037c340942d286a08d4045803d004a25ac15a806a811b010c01b910522f64432045c00f05c500fe001853f004200fc13080df018d00a6001853f00421a0401492110e2e484a044d4270005021e3738c9a804f009c7d6406d804201b422a807d03f5021666282ff19a9020ea07800280fb010c01b90fb148a43ca02cc6bb00b1014602884d300c31aec00180598db204bc02b405180461a04027403da86a198476d8061007a40ec112807d03ee0164169404f8106013c028804324e5020e93f92bf00764a7203fd11b006e44a203cd2c5254e00dc9454077a422486c01b922c80e348749098037245d01b68fc91fb006e47fa031cfef1fd600dc7f640578cf203247684055823e07a40f78bca80a74bfc0014051809e4a1a00ac01503c607a4611404f808e00dc950404d816e000a025c053007f014401d8047242d00e661180a9184100c60188ffb1ffe00ec805403180623fe40239000806300dc0218ffc804f009c7cf803b1f49009e02180471f35002e38c921c80030194005915f0002459c03d853d004e012a005c0010a82000400384c922ce01c4036853d01b2037c02590cf001605fc0c29087206203d401c934d048a0e24a468683021900060008002804f06248674001a2ce009c8b1804322d200dc8b08a45008214fc0004029807e00a2013d435004e0004340916d22ce1afc8b4804722c226ac38b916a80531de42494027a2ce007c0189161058a45a2011c5410005004e03d801280433aac0014015802a32740f987d728aa32e200ac1f31506324c00a8c650042321427b8ccb01aa1c2c3bb8c53004631d200ac00f276e0052010c0270ff6005605a8c9c800f0f3c0018197002a001c3d184570051001e001865100f6005401f80d91356018c003804f0006065c037805501be038c4cf849304c20ad44b5804d0cc21a842f4854d0602015c04482472b1a4f240108cc4802b01dc0318007009e06540cb893b0f4615fc1e687a1002a00847088c25149636e203bc06300f6001c76d806880d74f24660406980ce449c89c80372231019e0338043008e444a033d1250076445a02dcfc51f8600dc7e0404d8c0e540a024d1ab232a00dc8c44007879a01ec001945525fe012400387a10cf2032410b40498f3e19e4064824e800f01d40cb807b00aa000c07c944b0bbe177497f806300ca3b6c06c80df01c6013c1e6808328aa01cc315804d032a1e9424a878900ce03f41f583f107ee1f4417685cf28be))) (q (ReplayFast.packedGroup 4 0x26006804100020084045800f001648d4004921901b214647f8400b8082022c0048001001e00340118041091e1c9c951800b2511003601180410002123c01080110dca022c006800f8082003c1c8401180221cac02840118042001c01087390e3e48da006c7390e3e48dc1a19213007650d490e400b806e4b02003c7190e661cac91a40018cc6198402c800100ae1f441f48007019e039a003c00100ae037c01080590fa20fcc1f482b10016008c09780410e0a001a005c6610011001e4cf800300090006340800b1da21ffc0208023003601f4041808f025e0004034804d002a001c17b8017015249ba005c0410046267a004c0232869001e00c8054800b01c438c80768003016400040038e66013a000c00700f601bc010807f0002044c00280d901be4da4a169435046a000c0458473056a002400e808480131a04010943501160dec06f8003056a0024919800f012d00260238028800b000403f807b004200140728fd50012020403d800a801323dc0004005801200140004009806a033c010807f00f6000403a806f11ee50d400486610cd6026c38380808017022ca1a4009a6ba02c402f400580f601bc32a400180d6001403d800700fe00044cf800b02260022005c02123fe4934920803b24be018403392630e3a4982004c07b00fe) (q (ReplayFast.packedGroup 1 0x8c0208001091e0014399872700f1001e47b80038042003400480030d02002c00392328007002401180410002123c01080030095002e00387272595) (ReplayFast.packedGroup 0 0xca014c011800300c20104000802300ce000a000c0070042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41194 : (runProg 6 (evenMask 217) (s41194,get4 s41194 0) p41194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h39 h56 h64 h68 h72 h80 h84 h103 h108 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41194 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,Z7139,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4231,Z7637,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z5113,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z5710,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3569,(R Z7303 u80 80),(R u65 Z221 65)⟩,⟨Z1101,Z4447,(R Z7750 u108 108),Z1101⟩,⟨Z1735,Z5237,Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6186,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z460,Z3733,(R Z7431 u80 80),Z460⟩,⟨Z1206,Z4686,Z1206,Z1206⟩,⟨Z1971,(R Z5368 u84 84),Z1971,Z1971⟩,⟨(R Z2782 u120 120),Z6426,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z575,Z4087,Z7519,Z575⟩,⟨Z1392,Z4989,Z1392,Z1392⟩,⟨Z2187,Z5530,Z2187,Z2187⟩,⟨(R (R Z3024 u60 60) u63 63),Z6954,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,(R Z7190 u80 80),(R u65 Z29 65)⟩,⟨(R Z931 u84 84),(R Z4272 u84 84),(R Z7660 u108 108),(R Z931 u84 84)⟩,⟨(R u93 Z1533 93),Z5139,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),Z5756,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z282,Z3595,Z7337,Z282⟩,⟨Z1133,Z4495,Z7782,Z1133⟩,⟨Z1799,Z5263,Z1799,Z1799⟩,⟨(R u113 Z2556 113),Z6258,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z497,Z3799,(R Z7451 u80 80),Z497⟩,⟨(R u93 Z1286 93),Z4916,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2001 39),(R Z5410 u84 84),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 Z2846 56),Z6502,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4126 u84 84),Z7540,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,Z5016,Z1414,Z1414⟩,⟨(R Z2237 u108 108),Z5572,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3087 124),Z6995,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,Z7215,(R u65 Z66 65)⟩,⟨Z980,Z4326,(R Z7690 u108 108),Z980⟩,⟨(R u93 Z1590 93),Z5176,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2453,Z5855,Z2453,Z2453⟩⟩,⟨⟨(R u72 Z328 72),Z3647,(R Z7377 u108 108),(R u72 Z328 72)⟩,⟨Z1154,Z4533,(R Z7819 u108 108),Z1154⟩,⟨Z1835,(R Z5313 u84 84),Z1835,Z1835⟩,⟨(R u113 Z2605 113),(R (R Z6321 u80 80) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z518,Z3868,(R Z7474 u80 80),Z518⟩,⟨Z1333,(R Z4940 u84 84),Z1333,Z1333⟩,⟨(R u72 Z2074 72),Z5448,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u49 Z2895 49),Z6578,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z715,Z4152,Z7568,Z715⟩,⟨(R u124 Z1443 124),Z5061,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2266 u60 60),Z5610,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7072 u80 80),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3530,(R Z7250 u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1010 u4 4),Z4384,(R Z7713 u108 108),(R Z1010 u4 4)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5212,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2506 113),Z6118,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z395 72),Z3707,(R Z7409 u80 80),(R u72 Z395 72)⟩,⟨Z1184,Z4599,Z1184,Z1184⟩,⟨Z1924,(R Z5341 u84 84),Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6369,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z548,Z4056,Z7502,Z548⟩,⟨Z1359,Z4964,Z1359,Z1359⟩,⟨Z2151,Z5479,Z2151,Z2151⟩,⟨Z2979,Z6682,Z2979,Z2979⟩⟩,⟨⟨(R Z774 u80 80),Z4194,Z7594,(R Z774 u80 80)⟩,⟨(R u29 Z1476 29),Z5088,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),Z5657,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,Z7092,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3405,Z7149,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4236,Z7643,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),Z5118,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z5718,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z244,Z3575,Z7311,Z244⟩,⟨Z1114,Z4452,Z7755,Z1114⟩,⟨Z1755,Z5242,Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z6206 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z472,Z3739,(R Z7436 u80 80),Z472⟩,⟨(R u56 Z1214 56),Z4704,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1975,(R Z5376 u84 84),Z1975,Z1975⟩,⟨(R Z2786 u120 120),Z6454,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z584,Z4096,Z7525,Z584⟩,⟨Z1396,Z4995,Z1396,Z1396⟩,⟨Z2198,Z5537,Z2198,Z2198⟩,⟨(R u127 (R u124 Z3030 124) 127),Z6971,(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R Z7197 u80 80),(R u65 Z34 65)⟩,⟨Z936,(R Z4280 u84 84),Z7664,Z936⟩,⟨Z1552,Z5146,Z1552,Z1552⟩,⟨(R u109 Z2409 109),Z5772,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3616,Z7343,(R u72 Z286 72)⟩,⟨Z1137,Z4514,Z7788,Z1137⟩,⟨Z1815,Z5271,Z1815,Z1815⟩,⟨Z2575,Z6274,Z2575,Z2575⟩⟩,⟨⟨Z501,Z3826,(R Z7456 u80 80),Z501⟩,⟨Z1304,Z4923,Z1304,Z1304⟩,⟨(R u39 Z2031 39),Z5426,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u56 Z2850 56),Z6518,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z671,Z4134,Z7544,Z671⟩,⟨Z1419,Z5024,Z1419,Z1419⟩,⟨Z2241,Z5588,Z2241,Z2241⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7004,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,Z7224,(R u65 Z70 65)⟩,⟨(R Z986 u84 84),Z4334,Z7694,(R Z986 u84 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5193 u84 84),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6050,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u72 Z334 72),Z3671,Z7384,(R u72 Z334 72)⟩,⟨Z1160,Z4546,(R Z7825 u108 108),Z1160⟩,⟨(R u68 Z1851 68),(R Z5318 u84 84),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2615 113),(R Z6329 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z533,Z3876,(R Z7481 u80 80),Z533⟩,⟨Z1344,(R Z4945 u84 84),Z1344,Z1344⟩,⟨(R u109 Z2110 109),Z5455,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),Z6606,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z721 u80 80),Z4163,Z7572,(R Z721 u80 80)⟩,⟨Z1451,Z5066,Z1451,Z1451⟩,⟨(R u45 Z2298 45),Z5618,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u127 Z3255 127),(R Z7078 u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,Z7260,(R u65 Z128 65)⟩,⟨(R u29 Z1050 29),Z4403,Z7723,(R u29 Z1050 29)⟩,⟨Z1659,Z5217,Z1659,Z1659⟩,⟨(R u113 Z2510 113),Z6131,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3715,(R Z7417 u80 80),(R u1 Z408 1)⟩,⟨Z1192,Z4614,Z1192,Z1192⟩,⟨Z1940,(R Z5346 u84 84),Z1940,Z1940⟩,⟨(R u56 Z2749 56),Z6378,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z559,Z4064,Z7506,Z559⟩,⟨Z1370,Z4969,Z1370,Z1370⟩,⟨Z2158,Z5494,Z2158,Z2158⟩,⟨(R u124 Z2986 124),(R Z6932 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z783,Z4204,(R Z7605 u108 108),Z783⟩,⟨(R u93 Z1484 93),Z5092,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z5666,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,Z7107,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,Z7167,(R u65 Z21 65)⟩,⟨Z904,(R Z4256 u84 84),Z7647,Z904⟩,⟨(R u29 Z1509 29),Z5127,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),Z5732,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z267,Z3581,Z7315,Z267⟩,⟨Z1119,Z4471,Z7763,Z1119⟩,⟨Z1760,Z5249,Z1760,Z1760⟩,⟨(R u49 Z2532 49),(R Z6234 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z481,Z3759,(R Z7442 u80 80),Z481⟩,⟨Z1229,Z4907,Z1229,Z1229⟩,⟨(R u39 Z1984 39),(R Z5384 u84 84),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u127 Z2828 127),Z6470,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u68 Z593 68),Z4103,Z7531,(R u68 Z593 68)⟩,⟨Z1406,Z5002,Z1406,Z1406⟩,⟨Z2210,Z5546,Z2210,Z2210⟩,⟨(R u124 Z3034 124),Z6979,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,Z7203,(R u1 Z42 1)⟩,⟨Z944,(R Z4294 u84 84),(R Z7670 u108 108),Z944⟩,⟨(R u29 Z1556 29),Z5152,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z5796,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z290,Z3633,Z7347,Z290⟩,⟨Z1142,Z4519,(R Z7798 u108 108),Z1142⟩,⟨Z1820,Z5280,Z1820,Z1820⟩,⟨(R u49 Z2586 49),(R Z6302 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z506,Z3847,(R Z7462 u80 80),Z506⟩,⟨Z1321,Z4927,Z1321,Z1321⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5433,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6542 u108 108),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z688,Z4140,(R Z7549 u108 108),Z688⟩,⟨Z1427,Z5040,Z1427,Z1427⟩,⟨Z2247,Z5596,Z2247,Z2247⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7029,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,Z7232,(R u1 Z100 1)⟩,⟨Z993,Z4351,Z7700,Z993⟩,⟨Z1623,(R Z5198 u84 84),Z1623,Z1623⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6070,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3677,(R Z7400 u80 80),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1169,Z4567,Z7846,Z1169⟩,⟨(R u68 Z1860 68),(R Z5325 u84 84),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 Z2647 56),Z6350,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z539,Z3881,Z7490,Z539⟩,⟨Z1349,Z4952,Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z5462,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2964,(R Z6630 u108 108),Z2964,Z2964⟩⟩,⟨⟨Z745,Z4169,Z7580,Z745⟩,⟨(R Z1460 u84 84),(R Z5073 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2304 45),Z5632,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7084,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3542,(R Z7293 u80 80),(R u72 (R u68 Z174 68) 72)⟩,⟨(R u93 Z1070 93),Z4422,Z7735,(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5224,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6146,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3721,(R Z7423 u80 80),(R u1 Z421 1)⟩,⟨Z1197,Z4654,Z1197,Z1197⟩,⟨Z1947,(R Z5354 u84 84),Z1947,Z1947⟩,⟨Z2768,Z6402,Z2768,Z2768⟩⟩,⟨⟨Z563,Z4075,Z7510,Z563⟩,⟨Z1383,Z4977,Z1383,Z1383⟩,⟨Z2162,Z5511,Z2162,Z2162⟩,⟨Z2991,(R Z6941 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z790,Z4211,(R Z7613 u108 108),Z790⟩,⟨(R u93 Z1489 93),Z5097,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z5675,Z2329,Z2329⟩,⟨Z3333,Z7112,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,Z7176,(R u65 Z25 65)⟩,⟨Z926,(R Z4264 u84 84),Z7654,Z926⟩,⟨(R u93 Z1529 93),Z5132,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),Z5741,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3589,Z7332,(R u72 Z275 72)⟩,⟨Z1125,Z4487,Z7773,Z1125⟩,⟨Z1765,Z5258,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6242,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z489,Z3774,(R Z7447 u80 80),Z489⟩,⟨(R (R Z1249 u84 84) u120 120),Z4911,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u39 Z1996 39),(R Z5398 u84 84),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6486,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4116,Z7535,(R (R Z614 u80 80) u108 108)⟩,⟨Z1410,Z5007,Z1410,Z1410⟩,⟨Z2215,Z5557,Z2215,Z2215⟩,⟨(R u127 Z3042 127),Z6987,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3469,(R Z7208 u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨Z959,(R Z4307 u84 84),Z7679,Z959⟩,⟨(R u93 Z1580 93),Z5160,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u64 Z2445 64),Z5805,(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨Z300,Z3641,(R Z7355 u108 108),Z300⟩,⟨Z1146,Z4528,Z7804,Z1146⟩,⟨Z1826,Z5296,Z1826,Z1826⟩,⟨(R u49 Z2591 49),(R Z6313 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z510,Z3856,(R (R Z7468 u80 80) u108 108),Z510⟩,⟨Z1328,Z4932,Z1328,Z1328⟩,⟨(R u56 Z2047 56),Z5441,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6558,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z694,Z4147,Z7558,Z694⟩,⟨(R Z1438 u60 60),(R Z5057 u84 84),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2255,Z5602,Z2255,Z2255⟩,⟨(R u64 Z3169 64),Z7057,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3508,Z7238,(R u1 Z104 1)⟩,⟨Z1000,Z4370,Z7706,Z1000⟩,⟨Z1627,(R Z5206 u84 84),Z1627,Z1627⟩,⟨(R u49 Z2493 49),Z6086,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z3683,(R (R Z7404 u80 80) u108 108),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1173,Z4583,Z1173,Z1173⟩,⟨(R u109 Z1905 109),(R Z5331 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6362,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z544,Z4051,(R Z7494 u108 108),Z544⟩,⟨Z1355,Z4956,Z1355,Z1355⟩,⟨Z2139,Z5471,Z2139,Z2139⟩,⟨(R Z2972 u60 60),Z6662,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z750,Z4182,Z7589,Z750⟩,⟨(R u29 Z1472 29),(R Z5081 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),Z5641,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3280 64),(R Z7088 u108 108),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3563,(R Z7298 u80 80),(R u68 Z182 68)⟩,⟨(R u93 Z1083 93),Z4428,Z7743,(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5230,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6174 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3726,(R (R Z7427 u80 80) u108 108),(R u65 Z446 65)⟩,⟨Z1201,Z4667,Z1201,Z1201⟩,⟨Z1962,(R Z5363 u84 84),Z1962,Z1962⟩,⟨Z2778,Z6410,Z2778,Z2778⟩⟩,⟨⟨Z568,Z4080,(R Z7515 u108 108),Z568⟩,⟨Z1388,Z4982,Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z5519,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3015,Z6950,Z3015,Z3015⟩⟩,⟨⟨(R Z799 u8 8),Z4216,Z7633,(R Z799 u8 8)⟩,⟨(R u93 Z1494 93),Z5105,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z5693,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3372,Z7128,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,Z7146,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4232,Z7638,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),Z5115,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),Z5711,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3570,(R Z7305 u80 80),(R u65 Z226 65)⟩,⟨Z1107,Z4448,(R Z7751 u108 108),Z1107⟩,⟨Z1736,Z5238,Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6194,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z462,Z3735,(R Z7432 u80 80),Z462⟩,⟨(R u56 Z1208 56),Z4687,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1972,(R Z5371 u84 84),Z1972,Z1972⟩,⟨(R Z2783 u120 120),Z6430,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z577,Z4088,Z7522,Z577⟩,⟨Z1393,Z4991,Z1393,Z1393⟩,⟨(R Z2188 u108 108),Z5533,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 (R u124 Z3026 124) 127),Z6955,(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R Z7191 u80 80),(R u65 Z30 65)⟩,⟨(R Z932 u84 84),(R Z4274 u84 84),Z7661,(R Z932 u84 84)⟩,⟨(R u93 Z1534 93),Z5141,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5759,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z283,Z3613,Z7338,Z283⟩,⟨Z1134,Z4496,Z7783,Z1134⟩,⟨(R Z1812 u103 103),Z5266,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2557 113),Z6262,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z498,Z3800,(R Z7453 u80 80),Z498⟩,⟨(R u93 Z1287 93),Z4919,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2002 39),Z5420,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u56 Z2847 56),(R Z6506 u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4128 u84 84),Z7541,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1415,Z5019,Z1415,Z1415⟩,⟨(R Z2238 u108 108),Z5575,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3093 124),Z6996,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,Z7216,(R u65 Z67 65)⟩,⟨(R Z983 u84 84),Z4327,Z7691,(R Z983 u84 84)⟩,⟨(R u93 Z1591 93),Z5178,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u64 Z2454 64),Z6030,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u72 Z329 72),Z3649,(R Z7378 u108 108),(R u72 Z329 72)⟩,⟨Z1155,Z4534,(R Z7820 u108 108),Z1155⟩,⟨(R Z1843 u4 4),(R Z5314 u84 84),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2612 113),(R (R Z6322 u80 80) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z519,Z3873,(R Z7475 u80 80),Z519⟩,⟨Z1335,(R Z4941 u84 84),Z1335,Z1335⟩,⟨(R (R Z2077 u103 103) u120 120),Z5449,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u49 Z2901 49),Z6582,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z718 u80 80),Z4155,Z7569,(R Z718 u80 80)⟩,⟨Z1445,Z5062,Z1445,Z1445⟩,⟨(R Z2267 u60 60),Z5611,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7073 u80 80),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,Z7251,(R u65 Z125 65)⟩,⟨(R Z1014 u4 4),Z4386,(R Z7714 u108 108),(R Z1014 u4 4)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5213,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2507 113),Z6122,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 (R u68 Z398 68) 72),Z3708,(R Z7411 u80 80),(R u72 (R u68 Z398 68) 72)⟩,⟨Z1187,Z4602,Z1187,Z1187⟩,⟨Z1931,(R Z5342 u84 84),Z1931,Z1931⟩,⟨(R Z2731 u125 125),Z6370,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z550,(R Z4058 u84 84),Z7503,Z550⟩,⟨Z1360,Z4966,Z1360,Z1360⟩,⟨Z2152,Z5488,Z2152,Z2152⟩,⟨(R u124 Z2983 124),Z6683,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z778,Z4195,(R Z7598 u108 108),Z778⟩,⟨(R u29 Z1477 29),Z5089,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z5658,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,Z7093,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R Z7152 u108 108),(R u1 Z12 1)⟩,⟨Z883,Z4246,Z7644,Z883⟩,⟨(R u29 Z1506 29),Z5120,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),Z5719,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z247,Z3577,Z7312,Z247⟩,⟨Z1116,Z4462,Z7759,Z1116⟩,⟨Z1756,Z5245,Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R Z6207 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z473,Z3741,(R (R Z7437 u80 80) u108 108),Z473⟩,⟨(R u56 Z1216 56),Z4904,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1976,(R Z5377 u84 84),Z1976,Z1976⟩,⟨Z2787,Z6458,Z2787,Z2787⟩⟩,⟨⟨(R Z586 u4 4),Z4099,Z7526,(R Z586 u4 4)⟩,⟨Z1400,Z4996,Z1400,Z1400⟩,⟨Z2199,Z5540,Z2199,Z2199⟩,⟨(R u127 (R u124 Z3031 124) 127),Z6972,(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3458,(R Z7199 u80 80),Z35⟩,⟨Z941,(R Z4286 u84 84),(R Z7667 u108 108),Z941⟩,⟨Z1553,Z5148,Z1553,Z1553⟩,⟨(R u127 (R u109 Z2411 109) 127),Z5774,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u72 Z287 72),Z3617,Z7344,(R u72 Z287 72)⟩,⟨Z1138,Z4515,Z7789,Z1138⟩,⟨(R Z1817 u103 103),Z5272,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),Z6278,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z502,Z3827,(R Z7457 u80 80),Z502⟩,⟨Z1307,Z4924,Z1307,Z1307⟩,⟨(R u39 Z2032 39),Z5429,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6534,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z682,Z4136,(R Z7546 u108 108),Z682⟩,⟨Z1421,Z5027,Z1421,Z1421⟩,⟨Z2243,Z5589,Z2243,Z2243⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7009 u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,Z7228,(R u65 Z71 65)⟩,⟨Z988,Z4336,Z7697,Z988⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5194 u84 84),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6054,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z340,Z3672,Z7390,Z340⟩,⟨Z1164,Z4547,Z7833,Z1164⟩,⟨(R u68 Z1854 68),(R Z5320 u84 84),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2616 113),(R Z6330 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z534,Z3877,(R Z7484 u80 80),Z534⟩,⟨Z1345,(R Z4946 u84 84),Z1345,Z1345⟩,⟨(R u109 Z2115 109),Z5457,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2942 u125 125),Z6610,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z722,Z4164,Z7573,Z722⟩,⟨(R u124 Z1452 124),Z5067,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),Z5619,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7080 u80 80),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3538,(R Z7272 u108 108),(R u65 Z129 65)⟩,⟨(R u29 Z1051 29),Z4404,Z7725,(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5220,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6134,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3716,(R Z7418 u80 80),(R u1 Z414 1)⟩,⟨Z1193,Z4615,Z1193,Z1193⟩,⟨Z1943,(R Z5347 u84 84),Z1943,Z1943⟩,⟨(R u56 Z2750 56),Z6382,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z560,Z4070,Z7507,Z560⟩,⟨Z1380,Z4972,Z1380,Z1380⟩,⟨Z2159,Z5497,Z2159,Z2159⟩,⟨(R u124 Z2987 124),(R Z6934 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z784,Z4208,Z7606,Z784⟩,⟨(R u93 Z1485 93),Z5093,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z5667,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3326,Z7108,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R Z7173 u80 80),(R u65 Z22 65)⟩,⟨Z906,(R Z4258 u84 84),Z7648,Z906⟩,⟨(R u29 Z1510 29),Z5128,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),Z5733,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3582,Z7316,(R Z268 u8 8)⟩,⟨Z1121,Z4472,(R Z7769 u108 108),Z1121⟩,⟨Z1761,Z5251,Z1761,Z1761⟩,⟨(R u113 Z2549 113),(R Z6235 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z483,Z3760,(R Z7444 u80 80),Z483⟩,⟨(R u72 Z1230 72),Z4908,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u39 Z1986 39),(R Z5385 u84 84),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u127 Z2831 127),Z6471,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z594,Z4104,(R Z7532 u108 108),Z594⟩,⟨Z1407,Z5003,Z1407,Z1407⟩,⟨Z2211,Z5549,Z2211,Z2211⟩,⟨(R u124 Z3035 124),Z6984,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,Z7204,(R u1 Z43 1)⟩,⟨Z953,(R Z4295 u84 84),Z7673,Z953⟩,⟨(R u29 Z1564 29),Z5155,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z5797,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z291,Z3635,Z7348,Z291⟩,⟨Z1143,Z4520,(R Z7799 u108 108),Z1143⟩,⟨Z1821,Z5283,Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R Z6306 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z507,Z3848,(R Z7463 u80 80),Z507⟩,⟨Z1322,Z4928,Z1322,Z1322⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5434,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6546,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z689,Z4143,Z7552,Z689⟩,⟨Z1430,Z5042,Z1430,Z1430⟩,⟨Z2249,Z5598,Z2249,Z2249⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7039,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3503,Z7233,(R u1 Z101 1)⟩,⟨Z994,Z4352,Z7701,Z994⟩,⟨(R u64 Z1624 64),(R Z5201 u84 84),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R Z6074 u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u72 Z382 72),Z3679,(R Z7401 u80 80),(R u72 Z382 72)⟩,⟨Z1170,Z4568,Z1170,Z1170⟩,⟨(R u68 Z1863 68),(R Z5328 u84 84),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2652 u60 60),Z6354,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z541,Z3902,Z7491,Z541⟩,⟨Z1352,Z4953,Z1352,Z1352⟩,⟨Z2133,Z5464,Z2133,Z2133⟩,⟨Z2965,(R Z6634 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z746,Z4170,Z7582,Z746⟩,⟨(R u29 Z1468 29),(R Z5074 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z5633,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7085,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3543,(R Z7294 u80 80),(R u68 Z176 68)⟩,⟨(R u93 Z1076 93),Z4424,Z7736,(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5225,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6150,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z429,Z3722,(R Z7424 u80 80),Z429⟩,⟨Z1198,Z4655,Z1198,Z1198⟩,⟨Z1948,(R Z5357 u84 84),Z1948,Z1948⟩,⟨Z2769,Z6403,Z2769,Z2769⟩⟩,⟨⟨Z564,Z4076,Z7512,Z564⟩,⟨Z1384,Z4979,Z1384,Z1384⟩,⟨Z2170,Z5514,Z2170,Z2170⟩,⟨Z2992,(R Z6944 u80 80),Z2992,Z2992⟩⟩,⟨⟨Z793,Z4212,(R Z7615 u108 108),Z793⟩,⟨(R u93 Z1490 93),Z5100,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z5678,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,Z7118,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,Z7185,(R u65 Z26 65)⟩,⟨Z927,(R Z4268 u84 84),Z7655,Z927⟩,⟨(R u93 Z1530 93),Z5133,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,Z5745,Z2382,Z2382⟩⟩,⟨⟨(R u72 Z276 72),Z3591,Z7333,(R u72 Z276 72)⟩,⟨Z1128,Z4488,(R Z7776 u108 108),Z1128⟩,⟨(R u39 Z1770 39),Z5259,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2553 113),Z6246,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z491,Z3793,(R Z7448 u80 80),Z491⟩,⟨Z1254,Z4912,Z1254,Z1254⟩,⟨(R u39 Z1998 39),(R Z5401 u84 84),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2843 56),Z6494,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4122,Z7536,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1411,Z5010,Z1411,Z1411⟩,⟨Z2233,Z5566,Z2233,Z2233⟩,⟨(R u127 Z3044 127),Z6992,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3470,Z7209,(R u68 (R u65 Z63 65) 68)⟩,⟨Z960,Z4314,Z7680,Z960⟩,⟨(R u93 Z1581 93),Z5163,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u64 Z2447 64),Z5809,(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨(R u39 Z316 39),Z3642,Z7356,(R u39 Z316 39)⟩,⟨Z1147,Z4530,Z7808,Z1147⟩,⟨Z1829,Z5298,Z1829,Z1829⟩,⟨(R u113 Z2602 113),(R Z6314 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z511,Z3857,(R (R Z7469 u80 80) u108 108),Z511⟩,⟨Z1329,Z4935,Z1329,Z1329⟩,⟨Z2067,Z5443,Z2067,Z2067⟩,⟨(R u56 Z2859 56),Z6570,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z695,Z4148,Z7559,Z695⟩,⟨(R Z1439 u60 60),Z5058,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2257,Z5603,Z2257,Z2257⟩,⟨Z3183,(R Z7068 u80 80),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3512,(R Z7241 u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1002,Z4378,Z7707,Z1002⟩,⟨Z1643,Z5208,Z1643,Z1643⟩,⟨(R u49 Z2496 49),Z6106,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z389 72),Z3684,(R Z7405 u80 80),(R u72 Z389 72)⟩,⟨Z1178,Z4584,Z1178,Z1178⟩,⟨(R u109 Z1906 109),(R Z5334 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),Z6365,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z545,Z4052,Z7495,Z545⟩,⟨Z1356,Z4957,Z1356,Z1356⟩,⟨Z2145,Z5474,Z2145,Z2145⟩,⟨(R u124 Z2973 124),Z6674,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4183,(R Z7590 u108 108),(R Z771 u80 80)⟩,⟨(R u29 Z1473 29),(R Z5082 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z5645,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7089,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z3564,(R (R Z7300 u80 80) u108 108),(R u72 (R u68 Z185 68) 72)⟩,⟨(R u93 Z1088 93),Z4431,Z7745,(R u93 Z1088 93)⟩,⟨Z1712,Z5233,Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R Z6175 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3729,(R Z7428 u80 80),(R u65 Z447 65)⟩,⟨Z1202,Z4674,Z1202,Z1202⟩,⟨Z1966,(R Z5364 u84 84),Z1966,Z1966⟩,⟨Z2779,Z6414,Z2779,Z2779⟩⟩,⟨⟨Z569,Z4082,Z7516,Z569⟩,⟨Z1389,Z4984,Z1389,Z1389⟩,⟨(R Z2184 u108 108),Z5521,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3020 u60 60) u63 63),Z6951,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨(R Z802 u8 8),Z4219,Z7634,(R Z802 u8 8)⟩,⟨(R u93 Z1496 93),Z5108,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z5696,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,(R Z7130 u108 108),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,Z7147,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4234,Z7640,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),Z5116,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2339 45),Z5712,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3572,Z7307,(R u65 Z227 65)⟩,⟨Z1108,Z4450,(R Z7752 u108 108),Z1108⟩,⟨Z1737,Z5240,Z1737,Z1737⟩,⟨(R u49 Z2525 49),Z6198,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z470,Z3737,(R Z7434 u80 80),Z470⟩,⟨(R u56 Z1210 56),Z4702,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1973,(R Z5373 u84 84),Z1973,Z1973⟩,⟨(R Z2784 u120 120),Z6434,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z578,Z4094,Z7523,Z578⟩,⟨Z1394,Z4992,Z1394,Z1394⟩,⟨Z2189,Z5535,Z2189,Z2189⟩,⟨(R u124 Z3028 124),Z6959,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,(R Z7192 u80 80),(R u65 Z31 65)⟩,⟨(R Z933 u84 84),(R Z4275 u84 84),Z7662,(R Z933 u84 84)⟩,⟨(R u93 Z1535 93),Z5142,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z5768,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u72 Z284 72),Z3614,Z7339,(R u72 Z284 72)⟩,⟨Z1135,Z4506,Z7784,Z1135⟩,⟨(R Z1813 u103 103),Z5268,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6266 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z499,Z3813,(R (R Z7454 u80 80) u108 108),Z499⟩,⟨(R u93 Z1292 93),(R Z4921 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2003 39),Z5421,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6510,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4130,Z7542,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1416,Z5022,Z1416,Z1416⟩,⟨(R Z2239 u108 108),Z5579,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z7002 u108 108),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,Z7217,(R u65 Z68 65)⟩,⟨(R Z984 u84 84),Z4330,Z7692,(R Z984 u84 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5181,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u64 Z2455 64),(R Z6042 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u72 Z331 72),Z3651,(R Z7380 u108 108),(R u72 Z331 72)⟩,⟨Z1156,Z4535,(R Z7823 u108 108),Z1156⟩,⟨(R u68 Z1848 68),(R Z5316 u84 84),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2613 113),(R (R Z6323 u80 80) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z522,Z3874,(R Z7476 u80 80),Z522⟩,⟨Z1336,(R Z4942 u84 84),Z1336,Z1336⟩,⟨Z2083,Z5452,Z2083,Z2083⟩,⟨(R u113 Z2921 113),Z6586,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4156,Z7570,(R Z719 u80 80)⟩,⟨(R u124 Z1446 124),Z5063,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2268 u60 60),Z5612,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7075 u80 80) u108 108),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,(R Z7258 u108 108),(R u65 Z126 65)⟩,⟨Z1042,Z4387,(R Z7715 u108 108),Z1042⟩,⟨(R (R Z1657 u80 80) u128 128),Z5215,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2508 113),Z6126,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3710,(R Z7412 u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1190,Z4603,Z1190,Z1190⟩,⟨Z1936,(R Z5343 u84 84),Z1936,Z1936⟩,⟨Z2734,Z6371,Z2734,Z2734⟩⟩,⟨⟨Z555,(R Z4060 u84 84),Z7504,Z555⟩,⟨Z1368,Z4967,Z1368,Z1368⟩,⟨Z2156,Z5489,Z2156,Z2156⟩,⟨(R u124 Z2984 124),Z6887,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z780,Z4196,Z7599,Z780⟩,⟨(R u29 Z1481 29),Z5090,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2319 109),Z5661,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3323,Z7099,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,Z7158,(R u1 Z18 1)⟩,⟨Z894,Z4247,(R Z7645 u108 108),Z894⟩,⟨(R u29 Z1507 29),Z5122,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),Z5720,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z255,Z3578,(R Z7313 u108 108),Z255⟩,⟨Z1117,Z4463,Z7760,Z1117⟩,⟨Z1757,Z5247,Z1757,Z1757⟩,⟨(R u49 Z2530 49),Z6210,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z475,Z3756,(R Z7438 u80 80),Z475⟩,⟨(R u56 Z1219 56),(R Z4905 u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u39 Z1981 39),(R Z5380 u84 84),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6462,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R Z587 u4 4),Z4100,Z7527,(R Z587 u4 4)⟩,⟨Z1402,Z4997,Z1402,Z1402⟩,⟨Z2203,Z5542,Z2203,Z2203⟩,⟨(R u127 (R u124 Z3032 124) 127),Z6973,(R u127 (R u124 Z3032 124) 127),(R u127 (R u124 Z3032 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R Z7200 u80 80),(R u1 Z40 1)⟩,⟨Z942,(R Z4290 u84 84),(R Z7668 u108 108),Z942⟩,⟨(R u29 Z1554 29),Z5150,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z5777,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z288 72),Z3620,Z7345,(R u72 Z288 72)⟩,⟨Z1139,Z4516,Z7791,Z1139⟩,⟨Z1818,Z5275,Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R Z6294 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z503,Z3829,(R Z7459 u80 80),Z503⟩,⟨Z1309,Z4925,Z1309,Z1309⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5431,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 Z2852 56),Z6535,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z685,Z4138,(R Z7547 u108 108),Z685⟩,⟨Z1424,Z5036,Z1424,Z1424⟩,⟨Z2244,Z5592,Z2244,Z2244⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z7016 u108 108),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7229,Z88⟩,⟨Z990,Z4347,(R Z7698 u108 108),Z990⟩,⟨Z1606,(R Z5195 u84 84),Z1606,Z1606⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6062,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z343,Z3674,(R Z7398 u80 80),Z343⟩,⟨Z1165,Z4548,Z7835,Z1165⟩,⟨Z1856,(R Z5321 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R Z6334 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z536,Z3878,(R Z7486 u80 80),Z536⟩,⟨Z1347,(R Z4947 u84 84),Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z5458,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,Z6614,Z2946,Z2946⟩⟩,⟨⟨Z724,Z4167,Z7575,Z724⟩,⟨(R u124 Z1455 124),Z5068,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2300 45),Z5620,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7082,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3539,(R Z7273 u108 108),(R u65 Z130 65)⟩,⟨(R u29 Z1056 29),Z4414,Z7733,(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5222,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z6138,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3718,(R Z7419 u80 80),(R u1 Z415 1)⟩,⟨Z1195,Z4651,Z1195,Z1195⟩,⟨Z1945,(R Z5350 u84 84),Z1945,Z1945⟩,⟨Z2754,Z6387,Z2754,Z2754⟩⟩,⟨⟨Z561,Z4072,Z7508,Z561⟩,⟨Z1381,Z4973,Z1381,Z1381⟩,⟨Z2160,Z5501,Z2160,Z2160⟩,⟨(R u124 Z2988 124),(R Z6936 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z787,Z4209,Z7607,Z787⟩,⟨(R u93 Z1486 93),Z5095,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z5670,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3327,Z7109,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3430,Z7174,(R u65 Z23 65)⟩,⟨Z907,(R Z4260 u84 84),Z7649,Z907⟩,⟨(R u93 Z1527 93),Z5129,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z5736,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3585,Z7320,(R Z269 u8 8)⟩,⟨Z1122,Z4475,Z7770,Z1122⟩,⟨Z1762,Z5253,Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z6238,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z486,Z3763,(R Z7445 u80 80),Z486⟩,⟨(R u72 Z1235 72),Z4909,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u39 Z1987 39),(R Z5388 u84 84),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6474,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u68 Z599 68),Z4114,Z7533,(R u68 Z599 68)⟩,⟨Z1408,Z5005,Z1408,Z1408⟩,⟨Z2212,Z5553,Z2212,Z2212⟩,⟨(R u127 Z3037 127),(R Z6985 u108 108),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,Z7206,(R u1 Z44 1)⟩,⟨Z954,(R Z4296 u84 84),Z7674,Z954⟩,⟨(R u29 Z1565 29),Z5158,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z5800,Z2435,Z2435⟩⟩,⟨⟨Z293,Z3637,Z7349,Z293⟩,⟨Z1144,Z4526,(R Z7800 u108 108),Z1144⟩,⟨Z1823,Z5292,Z1823,Z1823⟩,⟨(R u49 Z2589 49),(R Z6310 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z508,Z3850,(R Z7465 u80 80),Z508⟩,⟨Z1323,Z4930,Z1323,Z1323⟩,⟨(R u56 Z2042 56),Z5437,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2856 56),Z6550,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z692,Z4144,Z7553,Z692⟩,⟨Z1434,Z5045,Z1434,Z1434⟩,⟨Z2251,Z5599,Z2251,Z2251⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7054,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,Z7235,(R u1 Z102 1)⟩,⟨Z996,Z4362,Z7702,Z996⟩,⟨(R u64 Z1625 64),(R Z5202 u84 84),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2490 49),Z6078,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3680,(R Z7402 u80 80),(R u72 Z383 72)⟩,⟨Z1171,Z4570,Z1171,Z1171⟩,⟨(R Z1865 u108 108),(R Z5329 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2662 124),Z6355,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z542,Z3935,Z7492,Z542⟩,⟨Z1353,Z4954,Z1353,Z1353⟩,⟨Z2136,Z5467,Z2136,Z2136⟩,⟨(R Z2968 u60 60),Z6654,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z747,Z4171,Z7583,Z747⟩,⟨(R u29 Z1469 29),(R Z5077 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2307 45),Z5636,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7086,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3546,(R Z7295 u80 80),(R u72 (R u68 Z178 68) 72)⟩,⟨(R u93 Z1077 93),Z4426,(R Z7741 u108 108),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5228,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z6154,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3724,(R Z7425 u80 80),(R u65 Z434 65)⟩,⟨Z1199,Z4656,Z1199,Z1199⟩,⟨Z1949,(R Z5358 u84 84),Z1949,Z1949⟩,⟨Z2770,Z6406,Z2770,Z2770⟩⟩,⟨⟨Z565,Z4078,Z7513,Z565⟩,⟨Z1385,Z4980,Z1385,Z1385⟩,⟨Z2179,Z5515,Z2179,Z2179⟩,⟨Z2997,Z6946,Z2997,Z2997⟩⟩,⟨⟨Z796,Z4214,Z7623,Z796⟩,⟨(R u93 Z1491 93),Z5103,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z5687,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,Z7122,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R Z7188 u80 80),(R u65 Z27 65)⟩,⟨Z928,(R Z4270 u84 84),Z7656,Z928⟩,⟨(R u93 Z1531 93),Z5136,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),Z5754,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u72 Z277 72),Z3593,Z7334,(R u72 Z277 72)⟩,⟨Z1131,Z4492,(R Z7777 u108 108),Z1131⟩,⟨(R u39 Z1783 39),Z5261,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2554 113),Z6254,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z492,Z3794,(R Z7449 u80 80),Z492⟩,⟨(R u29 Z1255 29),Z4914,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1999 39),(R Z5403 u84 84),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 Z2844 56),Z6495,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4123,Z7537,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1412,Z5014,Z1412,Z1412⟩,⟨Z2235,Z5567,Z2235,Z2235⟩,⟨(R u124 Z3080 124),Z6993,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3471,Z7210,(R u68 (R u65 Z64 65) 68)⟩,⟨Z962,Z4316,Z7688,Z962⟩,⟨(R u93 Z1582 93),Z5172,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u64 Z2451 64),Z5841,(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨(R u39 Z320 39),Z3644,(R Z7363 u108 108),(R u39 Z320 39)⟩,⟨Z1148,Z4531,Z7810,Z1148⟩,⟨Z1830,Z5301,Z1830,Z1830⟩,⟨(R u113 Z2603 113),(R Z6315 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z512,Z3861,(R (R Z7470 u80 80) u108 108),Z512⟩,⟨Z1330,(R Z4937 u84 84),Z1330,Z1330⟩,⟨(R u72 Z2069 72),Z5444,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z6573 u108 108),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z696,Z4150,Z7562,Z696⟩,⟨Z1440,Z5059,Z1440,Z1440⟩,⟨Z2260,Z5606,Z2260,Z2260⟩,⟨Z3201,(R Z7069 u80 80),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3527,Z7242,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1004,Z4379,Z7709,Z1004⟩,⟨(R Z1653 u80 80),Z5209,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2499 49),(R Z6110 u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z3686,(R Z7406 u80 80),(R u72 (R u68 Z391 68) 72)⟩,⟨Z1180,Z4595,Z1180,Z1180⟩,⟨(R u109 Z1917 109),(R Z5335 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),Z6366,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z546,Z4054,Z7497,Z546⟩,⟨Z1357,Z4960,Z1357,Z1357⟩,⟨Z2146,Z5475,Z2146,Z2146⟩,⟨(R u124 Z2975 124),Z6678,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4190 u84 84),Z7591,(R Z772 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5083 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z5653,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3317,Z7090,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z3566,(R Z7301 u80 80),(R (R u68 Z191 68) u84 84)⟩,⟨Z1091,Z4434,(R Z7748 u108 108),Z1091⟩,⟨Z1723,Z5235,Z1723,Z1723⟩,⟨(R u113 Z2521 113),Z6178,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z455,Z3730,(R Z7429 u80 80),Z455⟩,⟨Z1203,Z4675,Z1203,Z1203⟩,⟨Z1967,(R Z5366 u84 84),Z1967,Z1967⟩,⟨Z2780,Z6418,Z2780,Z2780⟩⟩,⟨⟨Z571,Z4083,Z7517,Z571⟩,⟨Z1390,Z4985,Z1390,Z1390⟩,⟨(R Z2185 u108 108),Z5522,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3022 u60 60) u63 63),(R Z6952 u108 108),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨(R Z803 u8 8),Z4220,Z7635,(R Z803 u8 8)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5109,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2335 45),Z5700,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3375,Z7131,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3386,Z7148,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4235,Z7641,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1504 29),Z5117,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),Z5715,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3574,Z7308,(R u65 Z232 65)⟩,⟨Z1111,Z4451,Z7754,Z1111⟩,⟨Z1749,Z5241,Z1749,Z1749⟩,⟨(R u49 Z2526 49),Z6202,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z471,Z3738,(R Z7435 u80 80),Z471⟩,⟨Z1212,Z4703,Z1212,Z1212⟩,⟨Z1974,(R Z5375 u84 84),Z1974,Z1974⟩,⟨Z2785,Z6450,Z2785,Z2785⟩⟩,⟨⟨Z581,Z4095,(R Z7524 u108 108),Z581⟩,⟨Z1395,Z4993,Z1395,Z1395⟩,⟨Z2197,Z5536,Z2197,Z2197⟩,⟨(R u124 Z3029 124),Z6963,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,(R (R Z7195 u80 80) u108 108),(R u65 Z32 65)⟩,⟨Z934,(R Z4276 u84 84),Z7663,Z934⟩,⟨(R u93 Z1536 93),Z5143,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5769,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u72 Z285 72),Z3615,Z7340,(R u72 Z285 72)⟩,⟨Z1136,Z4507,Z7787,Z1136⟩,⟨(R Z1814 u103 103),Z5270,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2574,Z6270,Z2574,Z2574⟩⟩,⟨⟨Z500,Z3823,(R Z7455 u80 80),Z500⟩,⟨(R u93 Z1293 93),Z4922,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z5422,Z2030,Z2030⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6514,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4132,Z7543,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1418,Z5023,Z1418,Z1418⟩,⟨(R Z2240 u108 108),Z5587,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7003,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3493,(R Z7220 u108 108),(R u65 Z69 65)⟩,⟨(R Z985 u84 84),Z4332,Z7693,(R Z985 u84 84)⟩,⟨(R u93 Z1593 93),Z5185,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2457,Z6046,Z2457,Z2457⟩⟩,⟨⟨(R u72 Z332 72),Z3656,Z7383,(R u72 Z332 72)⟩,⟨Z1158,Z4536,(R Z7824 u108 108),Z1158⟩,⟨Z1850,(R Z5317 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R Z6326 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z531,Z3875,(R Z7477 u80 80),Z531⟩,⟨Z1343,(R Z4943 u84 84),Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z5454,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),(R Z6602 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z720 u80 80),Z4162,(R Z7571 u108 108),(R Z720 u80 80)⟩,⟨(R u124 Z1449 124),Z5064,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2297 45),Z5615,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3209 u125 125),(R Z7076 u80 80),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3534,Z7259,(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),Z4396,Z7718,(R u29 Z1044 29)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5216,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2509 113),Z6130,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z406,Z3712,(R Z7415 u80 80),Z406⟩,⟨Z1191,Z4604,Z1191,Z1191⟩,⟨Z1937,(R Z5345 u84 84),Z1937,Z1937⟩,⟨(R u56 Z2748 56),(R Z6374 u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z557,Z4062,(R Z7505 u108 108),Z557⟩,⟨Z1369,Z4968,Z1369,Z1369⟩,⟨Z2157,Z5492,Z2157,Z2157⟩,⟨(R u124 Z2985 124),Z6905,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z781,Z4202,Z7602,Z781⟩,⟨(R u29 Z1483 29),Z5091,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z5663,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3324,Z7104,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,Z7165,(R u65 Z19 65)⟩,⟨Z895,(R Z4254 u84 84),Z7646,Z895⟩,⟨(R u29 Z1508 29),Z5125,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z5723,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z264,Z3579,Z7314,Z264⟩,⟨Z1118,Z4470,Z7761,Z1118⟩,⟨Z1759,Z5248,Z1759,Z1759⟩,⟨(R u49 Z2531 49),Z6214,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z478,Z3758,(R Z7439 u80 80),Z478⟩,⟨(R Z1222 u8 8),Z4906,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u39 Z1983 39),(R Z5383 u84 84),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6466 u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z588,Z4102,Z7528,Z588⟩,⟨Z1403,Z5000,Z1403,Z1403⟩,⟨Z2209,Z5545,Z2209,Z2209⟩,⟨(R u124 Z3033 124),(R Z6975 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,Z7202,(R u1 Z41 1)⟩,⟨Z943,(R Z4292 u84 84),(R Z7669 u108 108),Z943⟩,⟨(R u29 Z1555 29),Z5151,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z5781,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u72 Z289 72),Z3632,(R Z7346 u108 108),(R u72 Z289 72)⟩,⟨Z1140,Z4518,(R Z7797 u108 108),Z1140⟩,⟨Z1819,Z5279,Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R Z6298 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z504,Z3830,(R (R Z7461 u80 80) u108 108),Z504⟩,⟨Z1316,Z4926,Z1316,Z1316⟩,⟨(R u39 Z2035 39),Z5432,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 Z2853 56),Z6538,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z686,Z4139,(R Z7548 u108 108),Z686⟩,⟨Z1425,Z5037,Z1425,Z1425⟩,⟨Z2246,Z5593,Z2246,Z2246⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z7017 u108 108),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3500,(R Z7231 u108 108),(R u1 Z99 1)⟩,⟨Z991,Z4350,Z7699,Z991⟩,⟨(R u64 Z1616 64),(R Z5197 u84 84),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6066,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z352 u103 103),Z3675,(R Z7399 u80 80),(R Z352 u103 103)⟩,⟨Z1167,Z4556,Z7844,Z1167⟩,⟨(R u68 Z1857 68),(R Z5322 u84 84),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2628,(R Z6342 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z537,Z3879,Z7489,Z537⟩,⟨Z1348,(R Z4950 u84 84),Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z5459,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2953,Z6618,Z2953,Z2953⟩⟩,⟨⟨Z729,Z4168,Z7576,Z729⟩,⟨(R u124 Z1458 124),Z5071,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2301 45),Z5623,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7083,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3540,Z7285,(R u72 (R u68 Z172 68) 72)⟩,⟨(R u29 Z1057 29),Z4415,(R Z7734 u108 108),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5223,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6142 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3719,(R Z7421 u80 80),(R u1 Z420 1)⟩,⟨Z1196,Z4652,Z1196,Z1196⟩,⟨Z1946,(R Z5353 u84 84),Z1946,Z1946⟩,⟨Z2759,Z6394,Z2759,Z2759⟩⟩,⟨⟨Z562,Z4074,Z7509,Z562⟩,⟨Z1382,Z4974,Z1382,Z1382⟩,⟨Z2161,Z5510,Z2161,Z2161⟩,⟨Z2990,(R Z6938 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z789,Z4210,(R Z7612 u108 108),Z789⟩,⟨(R u93 Z1487 93),Z5096,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5674,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3328,(R Z7111 u108 108),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,Z7175,(R u65 Z24 65)⟩,⟨Z908,(R Z4262 u84 84),(R Z7653 u108 108),Z908⟩,⟨(R u93 Z1528 93),Z5131,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),Z5738,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3586,Z7321,(R Z270 u8 8)⟩,⟨Z1124,Z4479,Z7771,Z1124⟩,⟨Z1763,Z5256,Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z6241,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z488,Z3773,(R (R Z7446 u80 80) u108 108),Z488⟩,⟨(R u72 Z1241 72),Z4910,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u39 Z1990 39),(R Z5397 u84 84),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2841 56),Z6478,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u68 Z605 68),Z4115,Z7534,(R u68 Z605 68)⟩,⟨Z1409,Z5006,Z1409,Z1409⟩,⟨Z2214,Z5554,Z2214,Z2214⟩,⟨(R u127 Z3038 127),Z6986,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,Z7207,(R u1 Z45 1)⟩,⟨Z958,(R Z4306 u84 84),Z7678,Z958⟩,⟨(R u29 Z1567 29),Z5159,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2442,Z5802,Z2442,Z2442⟩⟩,⟨⟨Z298,Z3639,Z7350,Z298⟩,⟨Z1145,Z4527,Z7803,Z1145⟩,⟨Z1824,Z5293,Z1824,Z1824⟩,⟨(R u49 Z2590 49),(R Z6311 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z509,Z3854,(R Z7466 u80 80),Z509⟩,⟨Z1327,Z4931,Z1327,Z1327⟩,⟨(R u56 Z2044 56),Z5438,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6554,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z693,Z4146,Z7557,Z693⟩,⟨(R Z1437 u60 60),Z5049,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2253,Z5601,Z2253,Z2253⟩,⟨Z3158,Z7056,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,Z7236,(R u1 Z103 1)⟩,⟨Z998,Z4363,(R Z7705 u108 108),Z998⟩,⟨(R u64 Z1626 64),(R Z5203 u84 84),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2492 49),Z6082,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z3682,(R Z7403 u80 80),(R u72 (R u68 Z385 68) 72)⟩,⟨Z1172,Z4572,Z1172,Z1172⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5330 u84 84),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 Z2668 124),Z6358,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z543,Z4050,Z7493,Z543⟩,⟨Z1354,Z4955,Z1354,Z1354⟩,⟨Z2138,Z5468,Z2138,Z2138⟩,⟨(R Z2969 u60 60),Z6658,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z748,Z4172,Z7588,Z748⟩,⟨(R u29 Z1470 29),(R Z5078 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2309 45),Z5638,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z7087,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z3547,(R Z7296 u80 80),(R u72 (R u68 Z180 68) 72)⟩,⟨(R u93 Z1082 93),Z4427,Z7742,(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5229,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6170,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3725,(R Z7426 u80 80),(R u65 Z440 65)⟩,⟨Z1200,Z4666,Z1200,Z1200⟩,⟨Z1950,(R Z5361 u84 84),Z1950,Z1950⟩,⟨Z2777,Z6407,Z2777,Z2777⟩⟩,⟨⟨Z566,Z4079,Z7514,Z566⟩,⟨Z1386,Z4981,Z1386,Z1386⟩,⟨Z2182,Z5516,Z2182,Z2182⟩,⟨Z2999,Z6948,Z2999,Z2999⟩⟩,⟨⟨(R Z798 u8 8),Z4215,Z7625,(R Z798 u8 8)⟩,⟨(R u93 Z1493 93),Z5104,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z5691,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,Z7124,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3439,(R Z7189 u80 80),(R u65 Z28 65)⟩,⟨(R Z930 u84 84),(R Z4271 u84 84),Z7657,(R Z930 u84 84)⟩,⟨(R u93 Z1532 93),Z5138,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5755,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z281,Z3594,Z7335,Z281⟩,⟨Z1132,Z4494,(R Z7778 u108 108),Z1132⟩,⟨Z1789,Z5262,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z6255,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z496,Z3797,(R Z7450 u80 80),Z496⟩,⟨(R u93 Z1281 93),Z4915,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2000 39),(R Z5406 u84 84),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6498,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4124,(R Z7539 u108 108),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1413,Z5015,Z1413,Z1413⟩,⟨(R Z2236 u108 108),Z5570,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3082 124),(R Z6994 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3472,Z7211,(R u68 (R u65 Z65 65) 68)⟩,⟨Z979,Z4322,Z7689,Z979⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5173,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u64 Z2452 64),Z5845,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R Z321 u8 8),Z3645,Z7364,(R Z321 u8 8)⟩,⟨Z1151,Z4532,(R Z7818 u108 108),Z1151⟩,⟨Z1832,Z5305,Z1832,Z1832⟩,⟨(R u113 Z2604 113),(R Z6318 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z513,Z3866,(R (R Z7472 u80 80) u108 108),Z513⟩,⟨Z1332,(R Z4938 u84 84),Z1332,Z1332⟩,⟨(R u72 Z2071 72),Z5447,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u56 Z2863 56),(R Z6574 u108 108),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z714,Z4151,Z7567,Z714⟩,⟨Z1442,Z5060,Z1442,Z1442⟩,⟨(R Z2263 u60 60),Z5608,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7070 u80 80),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3528,Z7245,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1007,Z4382,(R Z7712 u108 108),Z1007⟩,⟨(R Z1654 u128 128),Z5211,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2505 49),Z6114,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z3688,(R Z7407 u80 80),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1181,Z4596,Z1181,Z1181⟩,⟨(R Z1920 u103 103),(R Z5338 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),Z6367,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z547,Z4055,Z7501,Z547⟩,⟨Z1358,Z4961,Z1358,Z1358⟩,⟨Z2150,Z5476,Z2150,Z2150⟩,⟨(R u124 Z2976 124),Z6681,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4192 u84 84),Z7592,(R Z773 u80 80)⟩,⟨(R u29 Z1475 29),(R Z5086 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),Z5654,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3318,Z7091,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3568,(R Z7302 u80 80),(R u1 Z195 1)⟩,⟨Z1095,Z4435,(R Z7749 u108 108),Z1095⟩,⟨Z1734,Z5236,Z1734,Z1734⟩,⟨Z2522,Z6182,Z2522,Z2522⟩⟩,⟨⟨Z459,Z3732,(R Z7430 u80 80),Z459⟩,⟨(R u56 Z1205 56),Z4676,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1969,(R Z5367 u84 84),Z1969,Z1969⟩,⟨(R Z2781 u120 120),(R Z6422 u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z572,Z4084,Z7518,Z572⟩,⟨Z1391,Z4986,Z1391,Z1391⟩,⟨(R Z2186 u108 108),Z5527,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3023 u60 60),Z6953,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4227,(R Z7636 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5110,Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z5708,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3376,(R Z7138 u108 108),Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41194 ok41194)
