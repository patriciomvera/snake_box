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
private def s19587 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 864790088797028376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1499191) (lf 891809493645049904) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 1071984262045827160) (lf 1826971) (lf 1826971)) (lf 3440943)) (node (node (lf 99516339626131) (lf 9298122869240100470812) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 1062927584633487374) (lf 8389107741) (lf 8389107741)) (lf 1990891) (lf 3309923)) (node (node (lf 999903581552459918) (lf 7084360467899201519662) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 126458200121538) (lf 882802288551657504) (lf 126458200121538) (lf 126458200121538)) (lf 1957999) (lf 774708756708950046)) (node (node (lf 97318390292621) (lf 9298122889031309770816) (lf 97318390292621) (lf 97318390292621)) (node (lf 16309199059) (lf 7231952435987167510576) (lf 16309199059) (lf 16309199059)) (lf 139104664527069) (lf 105564055601216))) (node (node (node (lf 4765048839) (lf 1008918473160097816) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651925142) (lf 108862053744710) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101305045) (lf 3178809)) (node (node (lf 117658348609682) (lf 7084369466302363254814) (lf 117658348609682) (lf 117658348609682)) (node (lf 4228309039) (lf 882786896731209748) (lf 4228309039) (lf 4228309039)) (lf 15638241477) (lf 3416479)) (node (node (lf 1368227) (lf 8265060175009817395246) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 1071964470836232224) (lf 1679437) (lf 1679437)) (lf 860209) (lf 1008893184392585246)) (node (node (lf 25841409253391) (lf 747682759690207244) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269653364932) (lf 8560226095687728234544) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 794689) (lf 1135012670153392192))) (node (node (node (lf 95118293049483) (lf 7084324429206577840156) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953526453) (lf 1062926485121400844) (lf 12953526453) (lf 12953526453)) (lf 778271) (lf 3375437)) (node (node (lf 84628054252200188107210772) (lf 8265096195010743402526) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4362543153) (lf 738672808166719510) (lf 4362543153) (lf 4362543153)) (lf 15638257863) (lf 105557613084696)) (node (node (lf 12282355879) (lf 1135006070465953844) (lf 12282355879) (lf 12282355879)) (node (lf 130305886822541) (lf 1108016358136594464) (lf 130305886822541) (lf 130305886822541)) (lf 16443547829) (lf 1135001675037114412)) (node (node (lf 11879702701) (lf 1062934733740933134) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038389123694614) (lf 891813887195267128) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3375389) (lf 1008922871206674499))) (node (node (node (lf 1712271) (lf 9297978754052024352796) (lf 1712271) (lf 1712271)) (node (lf 1564843) (lf 9076861010750892507148) (lf 1564843) (lf 1564843)) (lf 15101313244) (lf 3408215)) (node (node (lf 103914386137229) (lf 7527136367765052981292) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 8707800033984021921814) (lf 1728707) (lf 1728707)) (lf 1941613) (lf 878297595318222876)) (node (node (lf 1400875) (lf 8265105215404137693238) (lf 1400875) (lf 1400875)) (node (lf 12322920488879004368910) (lf 8707800041680603316260) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 16577880279) (lf 918833285130903604)) (node (node (lf 8929043885775664726162) (lf 127553751547936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691792317210438467608) (lf 8707908145663846449220) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260709) (lf 1134992876326060056)))) (node (node (node (node (lf 1597587) (lf 864791188308672536) (lf 1597587) (lf 1597587)) (node (lf 65424633258007) (lf 1062946279485440048) (lf 65424633258007) (lf 65424633258007)) (node (lf 999920077649821850) (lf 1108015258624950360) (lf 999920077649821850) (lf 999920077649821850)) (lf 3211569)) (node (node (lf 116558702747794) (lf 774706002158518302) (lf 116558702747794) (lf 116558702747794)) (node (lf 16980123837) (lf 9002686729286012026900) (lf 16980123837) (lf 16980123837)) (lf 1990819) (lf 3309929)) (node (node (lf 35736342749209) (lf 9297969756748374245422) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933703852103) (lf 1062946276330831904) (lf 48933703852103) (lf 48933703852103)) (lf 131407344877742) (lf 878301993499017246)) (node (node (lf 6936768500368374268044) (lf 1135019264605519944) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 64327403610195) (lf 7305793455477668479024) (lf 64327403610195) (lf 64327403610195)) (lf 139104060407996) (lf 918839882200670272))) (node (node (node (lf 13624254603) (lf 1135024762163740696) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 114359611883600) (lf 1515577) (lf 1515577)) (lf 14832804045) (lf 3473723)) (node (node (lf 18143619768341) (lf 9297978755151535980574) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575599) (lf 1071938082557329428) (lf 12953575599) (lf 12953575599)) (lf 15906676901) (lf 89620666875928)) (node (node (lf 10773348927599370608674) (lf 9298167915131978907694) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 100344827939109294114947140) (lf 108857557303328) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16577896691) (lf 878297596391964716)) (node (node (lf 131403384971407) (lf 936833944040112140) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002017000365523092) (lf 1071953475720118320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3482023) (lf 117653516124227))) (node (node (node (lf 112711552966797) (lf 8264916049926136627228) (lf 112711552966797) (lf 112711552966797)) (node (lf 516157) (lf 7674584201973245181964) (lf 516157) (lf 516157)) (lf 1827031) (lf 3539277)) (node (node (lf 221203) (lf 9298167906335885885470) (lf 221203) (lf 221203)) (node (lf 869299194305118384) (lf 7674638250666331865110) (lf 869299194305118384) (lf 869299194305118384)) (lf 16577781959) (lf 112155286855704)) (node (node (lf 1368229) (lf 9298113875234985246772) (lf 1368229) (lf 1368229)) (node (lf 8707854107422429315212) (lf 7674638258362913259556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298262528114529304756) (lf 878307492130979886)) (node (node (lf 12953460909) (lf 82471626735638) (lf 12953460909) (lf 12953460909)) (node (lf 1108003719927611542) (lf 936849883469054008) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490077) (lf 1008923970718318659))) (node (node (node (lf 1712305) (lf 7896071240443822080028) (lf 1712305) (lf 1712305)) (node (lf 1400987) (lf 1107963581577822222) (lf 1400987) (lf 1400987)) (lf 843877) (lf 3539287)) (node (node (lf 990895282651873420) (lf 9298023798844391161900) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681115941660810297348) (lf 8781695096670051434518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68726792233005) (lf 864776894858919964)) (node (node (lf 15772000427) (lf 954868679756546112) (lf 15772000427) (lf 15772000427)) (node (lf 663629) (lf 1044925280483475492) (lf 663629) (lf 663629)) (lf 16577896633) (lf 1135006073083625524)) (node (node (lf 64325255864357) (lf 882795697320525860) (lf 64325255864357) (lf 64325255864357)) (node (lf 761931) (lf 936857580050448454) (lf 761931) (lf 761931)) (lf 3211559) (lf 1008893184392282136)))) (node (node (node (node (lf 4630618117) (lf 918839882200645656) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957911) (lf 891820488761327684) (lf 101717107957911) (lf 101717107957911)) (lf 8389402717) (lf 3424565)) (node (node (lf 1237015) (lf 8264916051025648255006) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 891794094777696276) (lf 12684992669) (lf 12684992669)) (lf 7852597349) (lf 3252619)) (node (node (lf 53328528777241) (lf 864786790799114286) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729796874309) (lf 101160975794208) (lf 57729796874309) (lf 57729796874309)) (lf 909417) (lf 86866250981406)) (node (node (lf 8707709974640019669132) (lf 8265105227498765598796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610133) (lf 8707746005082144538672) (lf 64327403610133) (lf 64327403610133)) (lf 16510730462) (lf 954870336271843392))) (node (node (node (lf 24740957888523) (lf 711654507863588892) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737953542169) (lf 1062977065811017832) (lf 35737953542169) (lf 35737953542169)) (lf 14832738461) (lf 3408193)) (node (node (lf 48930482233367) (lf 7896071241543333707806) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819292319) (lf 828744798566613014) (lf 12819292319) (lf 12819292319)) (lf 1892455) (lf 86865915133976)) (node (node (lf 15369347237) (lf 9297978767246163886132) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939107644646129676) (lf 1107994367903711264) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2007157) (lf 94568939323436)) (node (node (lf 1450033) (lf 1071941932861472780) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 8781695110963702595632) (lf 48934106488855) (lf 48934106488855)) (lf 3244301) (lf 954875276826345539))) (node (node (node (lf 9961448981879698046982) (lf 9297942725255005323292) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1007679) (lf 792710506137124876) (lf 1007679) (lf 1007679)) (lf 6510321753) (lf 3457359)) (node (node (lf 1269899) (lf 7084360466799689891884) (lf 1269899) (lf 1269899)) (node (lf 106115490054320) (lf 8781442895090918227990) (lf 106115490054320) (lf 106115490054320)) (lf 1908967) (lf 117660831105048)) (node (node (lf 1908903) (lf 7527136373262611120182) (lf 1908903) (lf 1908903)) (node (lf 7449747471) (lf 8707691955289546227748) (lf 7449747471) (lf 7449747471)) (lf 2023667) (lf 918841538044854318)) (node (node (lf 1466419) (lf 101165472088096) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 9076861034940148318264) (lf 48934106603593) (lf 48934106603593)) (lf 3440927) (lf 1135030259721961539))) (node (node (node (lf 12013707411) (lf 963856087936204828) (lf 12013707411) (lf 12013707411)) (node (lf 4362575917) (lf 747675609374965774) (lf 4362575917) (lf 4362575917)) (lf 1892581) (lf 3440987)) (node (node (lf 86440483642843358226989070) (lf 7822338316140471222316) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 125358554259650) (lf 90165859352608) (lf 125358554259650) (lf 125358554259650)) (lf 139104127590605) (lf 918820090991370268)) (node (node (lf 1417261) (lf 7822338327135587500096) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 828753596807315494) (lf 5436448841) (lf 5436448841)) (lf 135256306679992) (lf 878307492667850806)) (node (node (lf 134702322573461) (lf 1062939682415673380) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007699) (lf 8707908146763358076998) (lf 1007699) (lf 1007699)) (lf 3326247) (lf 918828887084204056)))) (node (node (node (node (lf 2617368583) (lf 1135012667535654936) (lf 2617368583) (lf 2617368583)) (node (lf 135801968418967) (lf 1062957274601717828) (lf 135801968418967) (lf 135801968418967)) (lf 6241820701) (lf 3408183)) (node (node (lf 47832447049751) (lf 8264925058224903012382) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 1107966880112705556) (lf 1564735) (lf 1564735)) (lf 7852564517) (lf 3449251)) (node (node (lf 10625756967207516209176) (lf 8265006131814288850990) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 15772262603) (lf 936856480001851424) (lf 15772262603) (lf 15772262603)) (lf 893033) (lf 954849988058832926)) (node (node (lf 26941189349391) (lf 129752774959212) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974708232082422267924) (lf 8560181059691454447664) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 135255903944894) (lf 1008911876090232867))) (node (node (node (lf 9887797121270128132100) (lf 9297870667660967264284) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12416639157) (lf 675616915825278988) (lf 12416639157) (lf 12416639157)) (lf 794719) (lf 3293509)) (node (node (lf 48932092846101) (lf 1008893184392626206) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564831) (lf 1062931982679539734) (lf 1564831) (lf 1564831)) (lf 7986798663) (lf 98966985670680)) (node (node (lf 30239724199943) (lf 8265006135112823734324) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912724033677) (lf 135247849783328) (lf 114912724033677) (lf 114912724033677)) (lf 16443662517) (lf 963864889196724268)) (node (node (lf 4362477613) (lf 792718756098211854) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151174) (lf 882806687940509752) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277079) (lf 1135019267223158860))) (node (node (node (lf 95668115988618) (lf 9297969746852769595420) (lf 95668115988618) (lf 95668115988618)) (node (lf 1548467) (lf 1044912086343942156) (lf 1548467) (lf 1548467)) (lf 6510223393) (lf 3424597)) (node (node (lf 85837127537679366701088780) (lf 9297969755648862617644) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 8560181045397803286550) (lf 680003) (lf 680003)) (lf 15906726059) (lf 734173611149213724)) (node (node (lf 1515697) (lf 918834384642572342) (lf 1515697) (lf 1515697)) (node (lf 12322848423588385046542) (lf 7674737337554715590692) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 2023639) (lf 819754099167117364)) (node (node (lf 12282405043) (lf 108859906113568) (lf 12282405043) (lf 12282405043)) (node (lf 48934106505241) (lf 1044942872669519940) (lf 48934106505241) (lf 48934106505241)) (lf 3211553) (lf 864776894657298456))) (node (node (node (lf 29139004497941) (lf 8265060165114212745244) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074909) (lf 8707691943194918322190) (lf 4094074909) (lf 4094074909)) (lf 1925351) (lf 3375457)) (node (node (lf 86441664369572064459407374) (lf 9298113870836938735660) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 6912925767) (lf 91265370996768) (lf 6912925767) (lf 6912925767)) (lf 1135037413930598572) (lf 1008895937198424092)) (node (node (lf 59926672416781) (lf 7896161332227578953792) (lf 59926672416781) (lf 59926672416781)) (node (lf 15034097868) (lf 936839987864404006) (lf 15034097868) (lf 15034097868)) (lf 1007723) (lf 1008906383028650038)) (node (node (lf 9002857885867424759956) (lf 1062940781927301158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 1044949469739286608) (lf 1810635) (lf 1810635)) (lf 3457325) (lf 864786790262095896))))) (node (node (node (node (node (lf 1204363) (lf 98960878764056) (lf 1204363) (lf 1204363)) (node (lf 31339772698647) (lf 936845489918836784) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 1108013059601662040) (lf 1728715) (lf 1728715)) (lf 3457327)) (node (node (lf 117108525670547) (lf 9298167905236374257692) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559221) (lf 1071934784022446094) (lf 12953559221) (lf 12953559221)) (lf 1925315) (lf 3178857)) (node (node (lf 18144022470681) (lf 7822230230848925761582) (lf 18144022470681) (lf 18144022470681)) (node (lf 44535120453701) (lf 891809487940616224) (lf 44535120453701) (lf 44535120453701)) (lf 909359) (lf 878296495940796446)) (node (node (lf 130303739125901) (lf 9298167925027583557696) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309215443) (lf 7305739412282139934768) (lf 16309215443) (lf 16309215443)) (lf 139104597410012) (lf 105557948653632))) (node (node (node (lf 1006739467) (lf 1135019264605519896) (lf 1006739467) (lf 1006739467)) (node (lf 9076626847213796245654) (lf 1044943975603830854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101305037) (lf 3211577)) (node (node (lf 117659959222418) (lf 819741998432305182) (lf 117659959222418) (lf 117659959222418)) (node (lf 4228309023) (lf 936830092259754004) (lf 4228309023) (lf 4228309023)) (lf 15638241445) (lf 3441021)) (node (node (lf 1400995) (lf 8265096203806836424750) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 1098986069003108384) (lf 42336231399437) (lf 42336231399437)) (lf 7047094321) (lf 1134996726899245086)) (node (node (lf 61026049777679) (lf 792718755963994124) (lf 61026049777679) (lf 61026049777679)) (node (lf 990909030104334484) (lf 8707800048277673082928) (lf 990909030104334484) (lf 990909030104334484)) (lf 3293443) (lf 1135012667535679552))) (node (node (node (lf 11611119757) (lf 7527046286976412385308) (lf 11611119757) (lf 11611119757)) (node (lf 12953526453) (lf 1071933684510359564) (lf 12953526453) (lf 12953526453)) (lf 15101321431) (lf 3391821)) (node (node (lf 1269787) (lf 9298113863140357341214) (lf 1269787) (lf 1269787)) (node (lf 4362543137) (lf 6789194535126662774806) (lf 4362543137) (lf 4362543137)) (lf 16577847527) (lf 107215269134360)) (node (node (lf 15503581351) (lf 8265060178308352278580) (lf 15503581351) (lf 15503581351)) (node (lf 8117504253868195217548) (lf 7674593222366639472676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443416757) (lf 1135001672419401772)) (node (node (lf 12953460911) (lf 1071941932995690510) (lf 12953460911) (lf 12953460911)) (node (lf 135804116066455) (lf 8560181064089500958776) (lf 135804116066455) (lf 135804116066455)) (lf 3391773) (lf 1135023665269669972))) (node (node (node (lf 14027202703) (lf 864776895194464284) (lf 14027202703) (lf 14027202703)) (node (lf 1564827) (lf 882783596853854222) (lf 1564827) (lf 1564827)) (lf 123709958095056) (lf 3424599)) (node (node (lf 846763051944411276) (lf 7822284272944942678060) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 1044917583902081046) (lf 1613893) (lf 1613893)) (lf 8389501005) (lf 810733699330375708)) (node (node (lf 3154485291) (lf 9298122883533751631926) (lf 3154485291) (lf 3154485291)) (node (lf 1712209) (lf 8781587017975575740452) (lf 1712209) (lf 1712209)) (lf 16577781975) (lf 963869282075697204)) (node (node (lf 1482805) (lf 129752774836256) (lf 1482805) (lf 1482805)) (node (lf 12691792317210304249880) (lf 8781695121958818873412) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3309861) (lf 864777994168942616)))) (node (node (node (node (lf 106663500726410) (lf 1008906378532012056) (lf 106663500726410) (lf 106663500726410)) (node (lf 93694038668630720082395158) (lf 1071953478740197424) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 8781713156148537688168) (lf 1810525) (lf 1810525)) (lf 3244337)) (node (node (lf 116560313360530) (lf 7527046288075924013086) (lf 116560313360530) (lf 116560313360530)) (node (lf 12685058221) (lf 747678904554356756) (lf 12685058221) (lf 12685058221)) (lf 8929278100447367282850) (lf 3285391)) (node (node (lf 53328528793625) (lf 7084369475098456277038) (lf 53328528793625) (lf 53328528793625)) (node (lf 57729796874311) (lf 1107982273275625504) (lf 57729796874311) (lf 57729796874311)) (lf 7449976937) (lf 864780749256523806)) (node (node (lf 8707709976289488486564) (lf 1135024762163740744) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 64327135158293) (lf 7674728336952530599984) (lf 64327135158293) (lf 64327135158293)) (lf 1139544861982818492) (lf 918841539252813888))) (node (node (node (lf 11476787339) (lf 1135030259721961496) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558581) (lf 1044949473161969744) (lf 35737953558581) (lf 35737953558581)) (lf 16980353237) (lf 3506491)) (node (node (lf 31337759301653) (lf 864777994706092062) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953575583) (lf 9076861015148939018260) (lf 12953575583) (lf 12953575583)) (lf 16443547845) (lf 85766403489816)) (node (node (lf 10773348923200854310916) (lf 7084369478396991160372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344237589254090412032012) (lf 1044943972181000224) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662515) (lf 864785697394393132)) (node (node (lf 7010555477762724118670) (lf 85221547114508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269653250196) (lf 1098975073886994480) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3514795) (lf 123158389325896))) (node (node (node (lf 918828892453707914) (lf 9297933718055750565916) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1007677) (lf 738667310608580620) (lf 1007677) (lf 1007677)) (lf 14967038111) (lf 3359055)) (node (node (lf 1286299) (lf 783720897994670124) (lf 1286299) (lf 1286299)) (node (lf 106115624304824) (lf 792716003695263766) (lf 106115624304824) (lf 106115624304824)) (lf 15503777959) (lf 112163272884248)) (node (node (lf 15637733541) (lf 9298122882434240004148) (lf 15637733541) (lf 15637733541)) (node (lf 8707854109071898083468) (lf 792723700276658212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023543) (lf 95668450951214)) (node (node (lf 1450157) (lf 90170355646496) (lf 1450157) (lf 1450157)) (node (lf 1108007568553853078) (lf 1044936275599753272) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3522845) (lf 1135024764781297750))) (node (node (node (lf 1543675923) (lf 8265006121918684200988) (lf 1543675923) (lf 1543675923)) (node (lf 855787295240175770) (lf 7674584203072756809742) (lf 855787295240175770) (lf 855787295240175770)) (lf 942181) (lf 3178841)) (node (node (lf 8117414155484147122316) (lf 963864884029227052) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276964839618) (lf 9076861016248450646038) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 139104127639757) (lf 878307490923020316)) (node (node (lf 11745452171) (lf 963875879145504832) (lf 11745452171) (lf 11745452171)) (node (lf 6510223433) (lf 1062939679261392932) (lf 6510223433) (lf 6510223433)) (lf 16443580601) (lf 1135006070465912884)) (node (node (lf 64325255864341) (lf 891802896575283236) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007709) (lf 1044943972181147718) (lf 1007709) (lf 1007709)) (lf 3227943) (lf 1134993975837704216)))) (node (node (node (node (lf 2483200005) (lf 954868679756480536) (lf 2483200005) (lf 2483200005)) (node (lf 135802102669491) (lf 936856485035114564) (lf 135802102669491) (lf 135802102669491)) (lf 6510321693) (lf 3506485)) (node (node (lf 30238650343447) (lf 9297933719155262193694) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091053) (lf 81369766297620) (lf 16980091053) (lf 16980091053)) (lf 7047258181) (lf 3277175)) (node (node (lf 53330676293661) (lf 7527136368864564609070) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745221) (lf 1071957873766367264) (lf 57730333745221) (lf 57730333745221)) (lf 7449944113) (lf 107212987498526)) (node (node (lf 8707709976289488437388) (lf 9298122895628379537484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726248130400632900) (lf 8781532981377116962864) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16510730430) (lf 963875884313002048))) (node (node (node (lf 24740957888517) (lf 7526983236581629083676) (lf 24740957888517) (lf 24740957888517)) (node (lf 11511056563710617616408) (lf 1071984265065775208) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 16980353181) (lf 3440961)) (node (node (lf 48932092846103) (lf 8265006123018195828766) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564855) (lf 891795194289324054) (lf 1564855) (lf 1564855)) (lf 7047274567) (lf 107212987154456)) (node (node (lf 125906229502117) (lf 7527136372163099492404) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114897932) (lf 1107999865461932064) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68727329169461) (lf 107213927022636)) (node (node (lf 35737416622125) (lf 85221680873486) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426915254295) (lf 8781713125362212110384) (lf 65426915254295) (lf 65426915254295)) (lf 3293453) (lf 963882476215304259))) (node (node (node (lf 10671480971) (lf 7084360458003596869660) (lf 10671480971) (lf 10671480971)) (node (lf 417835) (lf 828739303156154380) (lf 417835) (lf 417835)) (lf 6510288977) (lf 3539279)) (node (node (lf 1286173) (lf 810742495758942252) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 8707691947592964833302) (lf 565315) (lf 565315)) (lf 1908965) (lf 123151745310744)) (node (node (lf 1450149) (lf 7896071254737473241142) (lf 1450149) (lf 1450149)) (node (lf 5033746447) (lf 7305793448880598712356) (lf 5033746447) (lf 5033746447)) (lf 16577880279) (lf 1008901980485607470)) (node (node (lf 3691421747) (lf 107762541953056) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603545) (lf 891820484265033796) (lf 48934106603545) (lf 48934106603545)) (lf 3473695) (lf 711654505045000216))) (node (node (node (lf 12013723795) (lf 1008892084880998428) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 792711605648752654) (lf 4362575901) (lf 4362575901)) (lf 1925349) (lf 3473755)) (node (node (lf 86441664234464075638292494) (lf 7896125292435443646508) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1026937276964839618) (lf 1062939679260966944) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 139104127590573) (lf 918841536836894748)) (node (node (lf 24741897609229) (lf 7896125303430559924288) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 8707691956389057855526) (lf 6510223437) (lf 6510223437)) (lf 16510681272) (lf 107214598111286)) (node (node (lf 134702591025301) (lf 792724804284579878) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608356753915930) (lf 8781695123058330501190) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375405) (lf 1008900880973791256)))) (node (node (node (node (lf 4764852231) (lf 116553870278680) (lf 4764852231) (lf 4764852231)) (node (lf 105015642742935) (lf 1071964473856475204) (lf 105015642742935) (lf 105015642742935)) (lf 8389369933) (lf 3424567)) (node (node (lf 84023517546404981246148614) (lf 7084360459103108497438) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362592311) (lf 7674584206371291693076) (lf 4362592311) (lf 4362592311)) (lf 6778560549) (lf 3187075)) (node (node (lf 303139) (lf 9298023799943902789678) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 107758045659168) (lf 13758980235) (lf 13758980235)) (lf 7315726385) (lf 963857187447791646)) (node (node (lf 26941189316623) (lf 698136016963354636) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726246480931749908) (lf 8707755012281399296048) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1024097) (lf 1008911880586788928))) (node (node (node (lf 10537246859) (lf 6420241642551826022428) (lf 10537246859) (lf 10537246859)) (node (lf 12953526455) (lf 738667307118886924) (lf 12953526455) (lf 12953526455)) (lf 6510338079) (lf 3342661)) (node (node (lf 48932092911641) (lf 1134993975838048286) (lf 48932092911641) (lf 48932092911641)) (node (lf 1581121) (lf 1071939182068498454) (lf 1581121) (lf 1581121)) (lf 7986798631) (lf 100066497314840)) (node (node (lf 56628540203047) (lf 9298023803242437673012) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306960662733) (lf 1071984262045827104) (lf 130306960662733) (lf 130306960662733)) (lf 16980549861) (lf 963864884029186092)) (node (node (lf 1369129474381430828) (lf 882790748645785614) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 103366625961301253300994070) (lf 8560172056890246201400) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3375385) (lf 1135019264605519939))) (node (node (node (lf 1171597) (lf 7084369465202851627036) (lf 1171597) (lf 1171597)) (node (lf 1548459) (lf 1062926485121859596) (lf 1548459) (lf 1548459)) (lf 106389051217826615441096736) (lf 3473749)) (node (node (lf 85837127663781805736280084) (lf 7084369473998944649260) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 8707754997987748134934) (lf 1614019) (lf 1614019)) (lf 16040943819) (lf 711654507528044572)) (node (node (lf 1908913) (lf 1008906378532159542) (lf 1908913) (lf 1908913)) (node (lf 12322920481182422974478) (lf 891802892078989348) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 2023607) (lf 864790095440904244)) (node (node (lf 12148170899) (lf 114359611818016) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 1062957271447437380) (lf 53332287332377) (lf 53332287332377)) (lf 3178789) (lf 85766739034136))) (node (node (node (lf 46731190542357) (lf 9298077833243826683932) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107765) (lf 882783598196326414) (lf 8389107765) (lf 8389107765)) (lf 1990887) (lf 3408225)) (node (node (lf 855771350710796430) (lf 8265105209906579554348) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5839052807) (lf 1071947978161569824) (lf 5839052807) (lf 5839052807)) (lf 1067481769849749676) (lf 1008892084880957468)) (node (node (lf 59926403915789) (lf 8265096213702441074752) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 1044926379995103270) (lf 1728595) (lf 1728595)) (lf 2072701) (lf 1008906378532118582)) (node (node (lf 9002839869819446395028) (lf 1071947981182058534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810587) (lf 1062963868517204048) (lf 1810587) (lf 1810587)) (lf 3522861) (lf 95662343831576))))) (node (node (node (node (node (lf 1335435) (lf 1008905279020367896) (lf 1335435) (lf 1335435)) (node (lf 65424767508519) (lf 96767425839152) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728667) (lf 1071986461069115480) (lf 1728667) (lf 1728667)) (lf 3506479)) (node (node (lf 117110136348821) (lf 6641602572536254922782) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953559213) (lf 9076861011850404134926) (lf 12953559213) (lf 12953559213)) (lf 1925283) (lf 3211625)) (node (node (lf 35736342749213) (lf 7896017207143898185774) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933166964805) (lf 96762929217568) (lf 48933166964805) (lf 48933166964805)) (lf 16040943791) (lf 878297595452440606)) (node (node (lf 103915728511117) (lf 954875276826345544) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134419) (lf 828759094365454384) (lf 14430134419) (lf 14430134419)) (lf 139104597409980) (lf 107215269199936))) (node (node (node (lf 9597722763) (lf 1008922871206674456) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651826838) (lf 1062958374113345606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16980386013) (lf 3359035)) (node (node (lf 117659959279767) (lf 7527091324072197799966) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228243487) (lf 1044916484390453268) (lf 4228243487) (lf 4228243487)) (lf 16443613413) (lf 3473789)) (node (node (lf 1466531) (lf 8265105211006091182126) (lf 1466531) (lf 1466531)) (node (lf 44535388872717) (lf 1107993268392067104) (lf 44535388872717) (lf 44535388872717)) (lf 663601) (lf 1134993975838007326)) (node (node (lf 91276186993368266130636814) (lf 882790748511567884) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1098999269653364884) (lf 1044931877553242160) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3350935) (lf 1135014321366990912))) (node (node (node (lf 13758603405) (lf 7822194192156302082076) (lf 13758603405) (lf 13758603405)) (node (lf 1515701) (lf 1107962482066194444) (lf 1515701) (lf 1515701)) (lf 1843423) (lf 3440973)) (node (node (lf 237595) (lf 8265105202209998159902) (lf 237595) (lf 237595)) (node (lf 4362477601) (lf 7231916392896497319958) (lf 4362477601) (lf 4362477601)) (lf 16040911047) (lf 4832387096)) (node (node (lf 15503646887) (lf 9298077846437966217268) (lf 15503646887) (lf 15503646887)) (node (lf 8707800064226900869260) (lf 747687704002871332) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104664461493) (lf 864786796906020910)) (node (node (lf 1450159) (lf 81372115107860) (lf 1450159) (lf 1450159)) (node (lf 1108007568553951430) (lf 8707755016679445807160) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3440925) (lf 1135023662652096579))) (node (node (node (lf 1450125) (lf 7527136358968959959068) (lf 1450125) (lf 1450125)) (node (lf 1466539) (lf 891790796242812942) (lf 1466539) (lf 1466539)) (lf 15101313232) (lf 3473751)) (node (node (lf 990878240020267148) (lf 7896071249239915102252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734412161093) (lf 1071939182068957206) (lf 46734412161093) (lf 46734412161093)) (lf 8389500973) (lf 819740898585133084)) (node (node (lf 11745468587) (lf 9298167919530025418806) (lf 11745468587) (lf 11745468587)) (node (lf 5436448841) (lf 9002947946860493013028) (lf 5436448841) (lf 5436448841)) (lf 16577650871) (lf 1008905283517022260)) (node (node (lf 64324987412517) (lf 747687708499165220) (lf 64324987412517) (lf 64324987412517)) (node (lf 778333) (lf 8781713136357328388164) (lf 778333) (lf 778333)) (lf 3326245) (lf 86866250678296)))) (node (node (node (node (lf 1409392645) (lf 1135007169977434136) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730989123407855638) (lf 1107982275759226928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321749) (lf 9076861061328427384936) (lf 6510321749) (lf 6510321749)) (lf 3375413)) (node (node (lf 954862087519248530) (lf 7822194193255813709854) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685058205) (lf 828743699054985236) (lf 12685058205) (lf 12685058205)) (lf 1876069) (lf 3482023)) (node (node (lf 53330676293663) (lf 819750794525327406) (lf 53330676293663) (lf 53330676293663)) (node (lf 57730333745223) (lf 882806686598234144) (lf 57730333745223) (lf 57730333745223)) (lf 909421) (lf 864777994370547742)) (node (node (lf 8707655931444491223180) (lf 1135030259721961544) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327403610181) (lf 882802289893998640) (lf 64327403610181) (lf 64327403610181)) (lf 16577847519) (lf 954868685058244672))) (node (node (node (lf 7453250302387237781643) (lf 6346391615862070296604) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772813337) (lf 1062963871671484496) (lf 31339772813337) (lf 31339772813337)) (lf 14832803997) (lf 3350935)) (node (node (lf 48929945346069) (lf 7527136360068471586846) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581247) (lf 738672804677025814) (lf 1581247) (lf 1581247)) (lf 16443547813) (lf 107212852920344)) (node (node (lf 10773348927598900822020) (lf 7527091336166825705524) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 100344827885064449117683724) (lf 1062958370958917664) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16577880243) (lf 864785690951942188)) (node (node (lf 8781505959783715651750) (lf 1044920335097200652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 1107982273275953200) (lf 1761367) (lf 1761367)) (lf 3547567) (lf 138546787188803))) (node (node (node (lf 1171471) (lf 7084333436405832597532) (lf 1171471) (lf 1171471)) (node (lf 516139) (lf 747674509863337996) (lf 516139) (lf 516139)) (lf 1826975) (lf 3408207)) (node (node (lf 1302683) (lf 8264925065921484406828) (lf 1302683) (lf 1302683)) (node (lf 106115624304816) (lf 8560081966206000955414) (lf 106115624304816) (lf 106115624304816)) (lf 1908841) (lf 116553870237720)) (node (node (lf 1450151) (lf 9298167918430513791028) (lf 1450151) (lf 1450151)) (node (lf 7449747527) (lf 7674674287159932289060) (lf 7449747527) (lf 7449747527)) (lf 1684411689229664342) (lf 107214061240366)) (node (node (lf 12953460909) (lf 91269867290656) (lf 12953460909) (lf 12953460909)) (node (lf 9076798001593970114710) (lf 1062950674377670712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359007) (lf 1135024762163740739))) (node (node (node (lf 82814444134824463330082835) (lf 9298023790048298139676) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1548349) (lf 738668410120208398) (lf 1548349) (lf 1548349)) (lf 827459) (lf 3359067)) (node (node (lf 1302559) (lf 1008900880974020652) (lf 1302559) (lf 1302559)) (node (lf 116561924366530) (lf 792723697592205344) (lf 116561924366530) (lf 116561924366530)) (lf 139104127639725) (lf 85766739353628)) (node (node (lf 15772016811) (lf 1008911876090298432) (lf 15772016811) (lf 15772016811)) (node (lf 663625) (lf 9076861023945032040484) (lf 663625) (lf 663625)) (lf 16510779624) (lf 864791194952532022)) (node (node (lf 93089501971846011145191444) (lf 936838892849070116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1007711) (lf 1062958370959065158) (lf 1007711) (lf 1007711)) (lf 3260711) (lf 864785690750451736)))) (node (node (node (node (lf 4630683653) (lf 963875879145439256) (lf 4630683653) (lf 4630683653)) (node (lf 135802505339063) (lf 107762542116932) (lf 135802505339063) (lf 135802505339063)) (lf 6241820749) (lf 3522869)) (node (node (lf 47830836387863) (lf 6641611579735509680158) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091037) (lf 1044916484389994516) (lf 16980091037) (lf 16980091037)) (lf 7047258149) (lf 3309943)) (node (node (lf 53330676293657) (lf 7822284274044454305838) (lf 53330676293657) (lf 53330676293657)) (node (lf 57730333810761) (lf 1107986671322202144) (lf 57730333810761) (lf 57730333810761)) (lf 909361) (lf 918821190502998046)) (node (node (lf 1433647) (lf 9298167931624653324364) (lf 1433647) (lf 1433647)) (node (lf 102762089264516544363790356) (lf 7674737344151785357360) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16510599358) (lf 963875879145463872))) (node (node (node (lf 42334217805837) (lf 7895918118056491204636) (lf 42334217805837) (lf 42334217805837)) (node (lf 1405158271937331224) (lf 1071986464089030764) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 1826911) (lf 3547567)) (node (node (lf 31338296188949) (lf 9298023791147809767454) (lf 31338296188949) (lf 31338296188949)) (node (lf 12819226783) (lf 82469277925398) (lf 12819226783) (lf 12819226783)) (lf 7047274535) (lf 94568939094040)) (node (node (lf 1026919682631049378) (lf 7822284277342989189172) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 130305886871749) (lf 127550328864800) (lf 130305886871749) (lf 130305886871749)) (lf 13724904574675183108148) (lf 918828892922937388)) (node (node (lf 3288719405) (lf 738675560569667598) (lf 3288719405) (lf 3288719405)) (node (lf 65426781003847) (lf 9076861030542101807152) (lf 65426781003847) (lf 65426781003847)) (lf 3244303) (lf 1008918477656555596))) (node (node (node (lf 11745222795) (lf 810733699665920028) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558540946620442) (lf 8707691942095406694412) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 53332287299617) (lf 3375445)) (node (node (lf 18143888187405) (lf 7822230229749414133804) (lf 18143888187405) (lf 18143888187405)) (node (lf 581699) (lf 8781478923887937257494) (lf 581699) (lf 581699)) (lf 1925227) (lf 138549404860440)) (node (node (lf 1515685) (lf 8265006136212335362102) (lf 1515685) (lf 1515685)) (node (lf 7449665551) (lf 7674728330355460833316) (lf 7449665551) (lf 7449665551)) (lf 16577880247) (lf 1008913530592428078)) (node (node (lf 3691405331) (lf 107760394469408) (lf 3691405331) (lf 3691405331)) (node (lf 53332287348809) (lf 8707755023276515573828) (lf 53332287348809) (lf 53332287348809)) (lf 3490079) (lf 774704900767711256))) (node (node (node (lf 14161207443) (lf 1134992876326420508) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 8560081961807954444302) (lf 8389140541) (lf 8389140541)) (lf 1876163) (lf 3539291)) (node (node (lf 86441664369572614550798358) (lf 8265060173910305767468) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1630279) (lf 1071946878649925664) (lf 1630279) (lf 1630279)) (lf 139104127393965) (lf 954848888547205148)) (node (node (lf 26941055082509) (lf 8265060184905422045248) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223433) (lf 882796792335859750) (lf 6510223433) (lf 6510223433)) (lf 1024123) (lf 918834384642531382)) (node (node (lf 6936804533563976614036) (lf 882796796832153638) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 8781713137456840015942) (lf 1827037) (lf 1827037)) (lf 3391789) (lf 1135001672419213336)))) (node (node (node (node (lf 2617434119) (lf 123151745351704) (lf 2617434119) (lf 2617434119)) (node (lf 135801968320663) (lf 936857584546742342) (lf 135801968320663) (lf 135801968320663)) (lf 6241755165) (lf 3473719)) (node (node (lf 118209782210711) (lf 8264952079822667284510) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592303) (lf 792714904183635988) (lf 4362592303) (lf 4362592303)) (lf 15906709733) (lf 3219847)) (node (node (lf 319523) (lf 1008901980485648430) (lf 319523) (lf 319523)) (node (lf 15772246155) (lf 1044942872669356064) (lf 15772246155) (lf 15772246155)) (lf 892977) (lf 963877533244899358)) (node (node (lf 61026184060967) (lf 85221546655756) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400518164) (lf 8781541988576371720240) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1024065) (lf 1008911876090257472))) (node (node (node (lf 11610988683) (lf 6641602571436743295004) (lf 11610988683) (lf 11610988683)) (node (lf 12953526455) (lf 792710503452639244) (lf 12953526455) (lf 12953526455)) (lf 778327) (lf 3162439)) (node (node (lf 10330428900450345598996) (lf 8265060166213724373022) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362592289) (lf 1107967979624333334) (lf 4362592289) (lf 4362592289)) (lf 6912794663) (lf 100060054863896)) (node (node (lf 10847144907794593103878) (lf 918833285130944564) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323533) (lf 1108013059601661984) (lf 130306155323533) (lf 130306155323533)) (lf 16980549845) (lf 1008900885470511148)) (node (node (lf 11879702701) (lf 891797947900542990) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151126) (lf 8707746009480191049784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424537) (lf 963886874261880899))) (node (node (node (lf 11879440525) (lf 819740898920677404) (lf 11879440525) (lf 11879440525)) (node (lf 1548443) (lf 1071933684510818316) (lf 1548443) (lf 1548443)) (lf 123709958095056) (lf 3539285)) (node (node (lf 85837127663781805736280076) (lf 819749695013699628) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 936831191771381782) (lf 1630403) (lf 1630403)) (lf 16040943787) (lf 774708756574732316)) (node (node (lf 1908921) (lf 1135007169977581622) (lf 1908921) (lf 1908921)) (node (lf 12322920488879407054862) (lf 936838888352776228) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16577781975) (lf 878307492533633076)) (node (node (lf 16308936883) (lf 5905842203) (lf 16308936883) (lf 16308936883)) (node (lf 48933972287513) (lf 1071964470836396100) (lf 48933972287513) (lf 48933972287513)) (lf 3195173) (lf 918820090991050776))) (node (node (node (lf 46732801155093) (lf 8265096193911231774748) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009373) (lf 891790797451083790) (lf 4094009373) (lf 4094009373)) (lf 1892547) (lf 3440993)) (node (node (lf 999886538786652302) (lf 9298122878036193493036) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98531217821732469624815622) (lf 1107976775717404704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1135037413930401964) (lf 1134996726765027356)) (node (node (lf 90673421238059478307651620) (lf 9298113881832055013440) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839167571) (lf 1062940778773020710) (lf 5839167571) (lf 5839167571)) (lf 8389566573) (lf 1135007172595253302)) (node (node (lf 9002857884217955877012) (lf 828759098861748272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827027) (lf 9076861048134287851600) (lf 1827027) (lf 1827027)) (lf 3359023) (lf 1008901980485435416))))) (node (node (node (node (node (lf 1335443) (lf 1135006070465789976) (lf 1335443) (lf 1335443)) (node (lf 65424767508503) (lf 1044931880975925296) (lf 65424767508503) (lf 65424767508503)) (node (lf 1663131) (lf 1099008059235991640) (lf 1663131) (lf 1663131)) (lf 3522863)) (node (node (lf 98966516703378) (lf 7084324430306089467934) (lf 98966516703378) (lf 98966516703378)) (node (lf 12953559197) (lf 675621310113693716) (lf 12953559197) (lf 12953559197)) (lf 1990851) (lf 3260777)) (node (node (lf 53328528793629) (lf 8264952088618760306734) (lf 53328528793629) (lf 53328528793629)) (node (lf 57729259987013) (lf 1044931877552914464) (lf 57729259987013) (lf 57729259987013)) (lf 16040911023) (lf 810737553727979550)) (node (node (lf 130304007577741) (lf 1008918473160097864) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 8707691961886615994416) (lf 1744981) (lf 1744981)) (lf 139104597278908) (lf 918839888039215168))) (node (node (node (lf 11476770955) (lf 1008923970718318616) (lf 11476770955) (lf 11476770955)) (node (lf 9076653868811560468630) (lf 1071965573368102982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101304989) (lf 3391803)) (node (node (lf 963870386419851410) (lf 8264961087021922041886) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953575607) (lf 1062930883168370708) (lf 12953575607) (lf 12953575607)) (lf 15906676933) (lf 3383707)) (node (node (lf 1351717) (lf 9298122879135705120814) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 936857579513495584) (lf 59928551661581) (lf 59928551661581)) (lf 7986913395) (lf 783720904101576748)) (node (node (lf 91277957943850287122169870) (lf 891797947766325260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098995421161226388) (lf 1062946276331159600) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3449251) (lf 112163272884296))) (node (node (node (lf 13758734477) (lf 7895981168451274506268) (lf 13758734477) (lf 13758734477)) (node (lf 1581241) (lf 6789140486433576091660) (lf 1581241) (lf 1581241)) (lf 15101321375) (lf 3457357)) (node (node (lf 253979) (lf 9298122870339612098590) (lf 253979) (lf 253979)) (node (lf 96716463925156082222497824) (lf 7305703369191469744150) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 16040911015) (lf 13086818328)) (node (node (lf 1035927981531652258) (lf 8265096207105371308084) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8707854109071898132620) (lf 6789194542823244169252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664330421) (lf 864786790463569966)) (node (node (lf 12953460911) (lf 792718756500865044) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568553951382) (lf 8781541992974418231352) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3473693) (lf 1008923975214694486))) (node (node (node (lf 1712269) (lf 7822284264148849655836) (lf 1712269) (lf 1712269)) (node (lf 1466523) (lf 78071231414286) (lf 1466523) (lf 1466523)) (lf 15101296848) (lf 3490135)) (node (node (lf 990895282651873428) (lf 8265006130714777223212) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926681079912863791333380) (lf 8707908120375079010326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315497005) (lf 864780749122306076)) (node (node (lf 11611234443) (lf 918839882200711232) (lf 11611234443) (lf 11611234443)) (node (lf 6510223437) (lf 9076734923155465437220) (lf 6510223437) (lf 6510223437)) (lf 16577896681) (lf 1008905279020490804)) (node (node (lf 31339638464533) (lf 792723704772952100) (lf 31339638464533) (lf 31339638464533)) (node (lf 761939) (lf 9076861041537218084932) (lf 761939) (lf 761939)) (lf 3162407) (lf 918821190502694936)))) (node (node (node (node (lf 2483134469) (lf 105557948629016) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730988573316399126) (lf 882806692436803640) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321741) (lf 9076870070726705397868) (lf 6510321741) (lf 6510321741)) (lf 3391797)) (node (node (lf 116560313417877) (lf 7895981169550786134046) (lf 116560313417877) (lf 116560313417877)) (node (lf 16980091061) (lf 882786895388737556) (lf 16980091061) (lf 16980091061)) (lf 7315726437) (lf 3277173)) (node (node (lf 35736342732825) (lf 8264961095818015064110) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852101) (lf 891813885987192864) (lf 48933703852101) (lf 48933703852101)) (lf 7449976881) (lf 878307491057238046)) (node (node (lf 8707709976289488486540) (lf 8265096220299510841420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 8560172052492199690288) (lf 48933972254741) (lf 48933972254741)) (lf 16577847487) (lf 954868679756505152))) (node (node (node (lf 1155085) (lf 7084261378811794538524) (lf 1155085) (lf 1155085)) (node (lf 35737953558553) (lf 127553751547992) (lf 35737953558553) (lf 35737953558553)) (lf 16980353229) (lf 3375425)) (node (node (lf 31338296188951) (lf 7822284265248361283614) (lf 31338296188951) (lf 31338296188951)) (node (lf 12819292335) (lf 792716001010778134) (lf 12819292335) (lf 12819292335)) (lf 15369543845) (lf 89620801110040)) (node (node (lf 12148121765) (lf 8264961099116549947444) (lf 12148121765) (lf 12148121765)) (node (lf 100344827939109294114947084) (lf 1071965570347876384) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1108019665060905138) (lf 878307491996762156)) (node (node (lf 8781505959783715651726) (lf 1062934733606715404) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65426915254343) (lf 8707908134668730171440) (lf 65426915254343) (lf 65426915254343)) (lf 3178765) (lf 138551552344136))) (node (node (node (lf 3154370575) (lf 8264925057125391384604) (lf 3154370575) (lf 3154370575)) (node (lf 516123) (lf 6789194529629104635916) (lf 516123) (lf 516123)) (lf 1843297) (lf 3440975)) (node (node (lf 1269907) (lf 9297942734051098345516) (lf 1269907) (lf 1269907)) (node (lf 106115624272048) (lf 8707655918795945803798) (lf 106115624272048) (lf 106115624272048)) (lf 1621353597059760200) (lf 117653516083224)) (node (node (lf 1515687) (lf 864791188845625398) (lf 1515687) (lf 1515687)) (node (lf 5436399631) (lf 828752497295687716) (lf 5436399631) (lf 5436399631)) (lf 13798700558169410289718) (lf 918829986596020270)) (node (node (lf 1581233) (lf 96767425511456) (lf 1581233) (lf 1581233)) (node (lf 53332287348821) (lf 1071957873766629432) (lf 53332287348821) (lf 53332287348821)) (lf 3408159) (lf 1135030262339436640))) (node (node (node (lf 10134659219) (lf 954848888547246108) (lf 10134659219) (lf 10134659219)) (node (lf 4362575925) (lf 8781388847497343172622) (lf 4362575925) (lf 4362575925)) (lf 106994141370981130044981282) (lf 3391835)) (node (node (lf 18144022421519) (lf 1135001672419442732) (lf 18144022421519) (lf 18144022421519)) (node (lf 125358017388738) (lf 936838887815544864) (lf 125358017388738) (lf 125358017388738)) (lf 130307900154029) (lf 107212853280796)) (node (node (lf 8633859947400709554314) (lf 1135012667535720512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 794705) (lf 792724799788285990) (lf 794705) (lf 794705)) (lf 135256306679992) (lf 864791188510081078)) (node (node (lf 93091568025198314593337364) (lf 90170356072484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 680011) (lf 1071965570348023878) (lf 680011) (lf 680011)) (lf 3309863) (lf 94562832187416)))) (node (node (node (node (lf 4630814725) (lf 1008911876090232856) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669463) (lf 1044942876092203076) (lf 135802102669463) (lf 135802102669463)) (lf 8389369941) (lf 3359031)) (node (node (lf 47832447000599) (lf 7084333437505344225310) (lf 47832447000599) (lf 47832447000599)) (node (lf 9298023808193998979228) (lf 1098959680723746836) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7315693605) (lf 3342711)) (node (node (lf 10625756967207516225560) (lf 7896071250339426730030) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 630859) (lf 891820483057057824) (lf 630859) (lf 630859)) (lf 7449747505) (lf 918841536971112478)) (node (node (lf 26941189349415) (lf 9298167937122211463254) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400632852) (lf 891809489148756016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 15973728446) (lf 963877535526600768))) (node (node (node (lf 9887652997285959254020) (lf 8264852999531353325596) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12416639157) (lf 639588118806249484) (lf 12416639157) (lf 12416639157)) (lf 6510338135) (lf 3195205)) (node (node (lf 48930482233365) (lf 918821190503039006) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564847) (lf 1044917583901622294) (lf 1564847) (lf 1564847)) (lf 7449927719) (lf 107213926793240)) (node (node (lf 1368103) (lf 7896071253637961613364) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 130849266401312) (lf 130306155323589) (lf 130306155323589)) (lf 16980549875) (lf 918841537910636588)) (node (node (lf 4362477615) (lf 747682759824424974) (lf 4362477615) (lf 4362477615)) (node (lf 65426780905495) (lf 7305793459875714990136) (lf 65426780905495) (lf 65426780905495)) (lf 3424531) (lf 1008918473160097859))) (node (node (node (lf 11745353871) (lf 8264952078723155656732) (lf 11745353871) (lf 11745353871)) (node (lf 1564861) (lf 891789697939456012) (lf 1564861) (lf 1564861)) (lf 6510288929) (lf 3391829)) (node (node (lf 85835946946058649289785356) (lf 8264952087519248678956) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 8560172038198548529174) (lf 614467) (lf 614467)) (lf 16040960235) (lf 138546787147800)) (node (node (lf 1908901) (lf 9298023804341949300790) (lf 1908901) (lf 1908901)) (node (lf 12322920488879407054918) (lf 882795692824231972) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 2023655) (lf 1135002771931029550)) (node (node (lf 7717969971) (lf 108862053597216) (lf 7717969971) (lf 7717969971)) (node (lf 53332287348761) (lf 936856480538820676) (lf 53332287348761) (lf 53332287348761)) (lf 3522847) (lf 810733698323546136))) (node (node (node (lf 1220629) (lf 7822338307344378200092) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 828740402667782158) (lf 4094074925) (lf 4094074925)) (lf 1876131) (lf 3318163)) (node (node (lf 86441664369572614550798350) (lf 8265096202707324796972) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5839069255) (lf 1107975676205760544) (lf 5839069255) (lf 5839069255)) (lf 1135037413930598604) (lf 963856087936163868)) (node (node (lf 59926672416805) (lf 9298077853035035983936) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206733) (lf 891803991590617126) (lf 15101206733) (lf 15101206733)) (lf 1007731) (lf 963877534855512118)) (node (node (lf 9002857885867424759972) (lf 1044926383417786406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 9076861042636729712710) (lf 1810643) (lf 1810643)) (lf 3440941) (lf 810743593928343576)))) (node (node (node (node (lf 4764917767) (lf 138546787188760) (lf 4764917767) (lf 4764917767)) (node (lf 9076653869361651925158) (lf 108857557303323) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389369885) (lf 3522871)) (node (node (lf 100066162565266) (lf 9297969747952281223198) (lf 100066162565266) (lf 100066162565266)) (node (lf 4362592287) (lf 8560081965106489327636) (lf 4362592287) (lf 4362592287)) (lf 16443580645) (lf 3391869)) (node (node (lf 1351843) (lf 1135002771931070510) (lf 1351843) (lf 1351843)) (node (lf 1053954476615417994) (lf 1062957271447273504) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 860241) (lf 1008895937332641822)) (node (node (lf 61026184060943) (lf 738675560435449868) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704470204565) (lf 936845485422542896) (lf 134704470204565) (lf 134704470204565)) (lf 8389402689) (lf 1008913531800387648))) (node (node (node (lf 13758472331) (lf 6715389547731715719196) (lf 13758472331) (lf 13758472331)) (node (lf 1515703) (lf 76971719786508) (lf 1515703) (lf 1515703)) (lf 6376054815) (lf 3293511)) (node (node (lf 10330573015638421454868) (lf 9298077834343338311710) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 35737953509409) (lf 7674584207470803320854) (lf 35737953509409) (lf 35737953509409)) (lf 16040927463) (lf 105564055535640)) (node (node (lf 10847144912192639614982) (lf 954862082686779444) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306960629957) (lf 1108015258624950304) (lf 130306960629957) (lf 130306960629957)) (lf 16980549813) (lf 1008900880973979692)) (node (node (lf 106114751783085) (lf 1044920335231418382) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215052822) (lf 8781532985775163473976) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3522841) (lf 1008922875703066708))) (node (node (node (lf 1450127) (lf 8264961085922410414108) (lf 1450127) (lf 1450127)) (node (lf 1564851) (lf 1107962482066653196) (lf 1564851) (lf 1564851)) (lf 123709958095056) (lf 3359063)) (node (node (lf 85837127663780156267462668) (lf 8264961094718503436332) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 8560226081394077073430) (lf 1663171) (lf 1663171)) (lf 1071986469458493610) (lf 878296495806578716)) (node (node (lf 1044936280432230564) (lf 8265060179407863906358) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12322920488879407022094) (lf 8560226089090658467876) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16577781943) (lf 107214463893556)) (node (node (lf 12282388627) (lf 8255111200) (lf 12282388627) (lf 12282388627)) (node (lf 53332287234073) (lf 1098986069003272260) (lf 53332287234073) (lf 53332287234073)) (lf 3227941) (lf 1008892084880637976))) (node (node (node (lf 46732801187861) (lf 8265105201110486532124) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107757) (lf 1044913185855569934) (lf 8389107757) (lf 8389107757)) (lf 1892515) (lf 3514795)) (node (node (lf 999903581552459926) (lf 9298167914032467279916) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15436669122) (lf 828759092217905184) (lf 15436669122) (lf 15436669122)) (lf 1135037413527748780) (lf 1134992876326379548)) (node (node (lf 90673421238059478307651596) (lf 8265105220901695832128) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 9076861025044543668262) (lf 14430150867) (lf 14430150867)) (lf 114852565098911132447113276) (lf 1135007169977540662)) (node (node (lf 9002857885867424645268) (lf 882802294390292528) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827019) (lf 1062977062656868440) (lf 1827019) (lf 1827019)) (lf 3408175) (lf 1135002771930857496))))))
set_option maxRecDepth 524288 in
private def p19587 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f7a080c0b9061a32ea035cb5916ba2d3454d80b9096617c45a18101157e0ec4035410196ba02e42598a9b061a2d342f88b43044a2d5465e8b67099a057c57781010d3619ac34184cf091a330c1c3845707c5040608e80b909660b542f3863d027e0bf410083ad014a040402f8a6a820327b4026835502022d8a316c4c309ae122a112c015190a312c1124621991e133a2f8c14d03d62d222a7c67b07971a8432b422585a6124c11241878172061c1a083cb09f514a661e82c687570b541d5446b8172133c2f6849116c22d9429483cb89ae0f2a174c2d305d1117608e84b508d50f2e2888b6287570ec417e42f1823a0f2a11ac3f30cc61a6433842038922328a0f5c521017302e42608b5e81732d7c0ae8b5916be056c5a483ab16ba0c145aa82db16be12841788b4d02a22d0c01084bd03d62d9c1d78205097617c42f3862d0d361a5c310854f0a4e2d941cf8a9b058202e411a41eb969a2d7c1d58b5d060a2d5425082db05de0bc45a481511686080c55f84290ace07ac0378b49058211741008559014511760108caf0bce1a6c3108cbf046907ae5a48b4d05822d945ae8a9b074a07ec0f583fd08ba2bbc16784571271080e01082030166331c2f3869b0c4232b2665c44508c51896353862504a9332624e8cb6890312042844cc7840632ba1d5cb5f02ba331a1d3c3a707ee0eaa663cb4d16ba056c65f8b49169a0b04167880e997b008465e43e187c20bf2662ca9b016e2bba2dcc0b115dd163e1d683af0b72028a080c58f0b1a0402661c2db05e133065ae8cbf81762bba348c69105f932a621680e48d1f11cc284440388060ffc1e2446d969a2d2457782bf101e0b2460a82870fb613fc06a8a9a88d7080c09f420785b632a2055c46d08d611a41db80ab040e18fc347854e997b12e434884ba997712e41d783e18c7a1a6c33583e08977047425d4cb988fa11fc00546918d2218fa654c34105dd1a562a8848a8d1f19dc34a43e199520f8225dc4bb0d1d32de26b84fa996b135c2844cad995a08d2659c5c30b9d32c60b6826a995f047425e813e995b0afc5774cab832a0162654c45715dd12e616a84b9075e0bf2611c2b9030b113407f4181830a060413546918cee17ba2f6c48f099d16e610b8b668797067409e43c987920ff41e545b586fe0f1a294c5290956122a112c38f05d1088e16d8c22815712e41db82fc8137088c12f82248027046c0094051823a066c09e80510bd61a442da406b823a01ac0558203027e026c2f6868b0b7107fe2ac855b014907ee0ff825903f5329e210844308bd32961fa8b118566165255ac55b18dd02b60568a93162202ac55a40ad815a2a340598a86815b02e40568ab089ff01bc04344fd89fe11cc27e45f98d1a17e22fdc6350bf5328e25984ce842b058c0d34213842a084c1354ca18912002a64fc06f0141327615582ca9937129c623412b8236003c0bd812a993301bc0454c39819a30e42044c97848e0b3a64ac59b1031119e12d826103930724166446588ce0fd4232461b8d32186a074c0cb01d1324e12382c887030e04297468f840a04fa2f0c5e10d161a3a648c121098e122a305c6910c15323e60f86828d471a8c32cc6990cb10b9e16982e6991b1a6c31e4c8b87f6101c1a14c89823604aa418c863106204243ed4c8785a6124c18882e68027079c24a8013025932162498313099d151e2a38586990701bc0444c81857203fa63fc44d0572165a2b2c4490aca165263ec0c70546024c07a4c7b818e0a9402780f681ff033407f4333888a31e2196c32d07d20cca63cc2ad0b2d31de2d385d098eb20ac2ce8816988710bc2c442d18b0e162429484a509150b3e1688257059d16f626d831e899315442ca83fd0a5d06fe0df8c4287871a642de430185ba0f0c264830098e70adc2cc4c71892a04aa637c2b30b2531b60ec821e98d71a6c3414c6980de028a633c2db18cb047c0054c6386fe102262ec4a7067e0bca34ec69d099d270e4e184088d3b177434244af895e0bba31cc6770c71177634e85dc8983130417f45e580e209aa2d2c5a50bc900b6068802c85ff0b7417f44cb899606b262cc2dd18b9173662c85cc98c30d6462fc5a90ba5317626582fe98b701bc04f45c9884e172262cc6a70cf1020e041800a98af0b741804c5585ba132c1804c5181963142629c287059916c634885b0989f0a24166464b8196313a2f9c5f30c2b1a9c32545ad8b5a185231bc69d0c6d19fe33c865f8d4e197a328c5c30cf516a62d486508beb1a842fa46678cfe199a2d3c5a70cc531260658c4898a310c4627c28701d1304e2188c12989b184434c85c4989310cc6244c4b8c6e1a743424c49852a03a2623c4d709f131160b281ac98870a141644c41824604941354c3f82ca063a2c5c29309ea162a612c29b184930f631885c38d42170a61dc12f0516062261cc07501fd183e350860e986f0b7c1708408986b0df41de4c3385ba131417f4c3189ca05fa617c1d9185b0594145826a9857031420f80da985301dc0604c2781d20394146808a984b074c1064c2389560bc2610c5db183f1a6c2f346078b5a181a301c68d0c0517f635385fc983b01bc0054c1b819a040234fc6a10d3d30663178c178d4e17322eac67f0ba9305612082830591304e06580490b930a4407445ab8b561722073c0cb01cd304626f82690811) (ReplayFast.packedGroup 6 0x2cfc0aa815717a2303405d82bf061a1fbc4078571036a12b43fd81350552305200dcc09003601845fe803700b60194093818d176a29840ba813f17ee0c2459f845505b6045c39888ed15d6034c05b8aab0326329c08082ea827f01946198bb517fa145c607401b80ca2ed400d8bf702331304338401b950a04645fe806714c2008c0328bb502ea003c01b8c09003604fc6068621064200e42d7858b183e178c64484690c4e19ba09fc49502360c342ee868519450466542834f17ee0d441d54117812230245fb83c907620c2447540d397fa04fc3f74037806e2bac604811717fa198c0694117806e2bac5f38127181201945da806714c2063459f81750162195c3f740d397ce3024187803715d60194069805b150a2cfc07784550c2d034e1b18be7024e2ed4530818d068a05d419287f0806f2f9c6048065176a00dc5308067167e2ff418784550cea2f4415f80bb0cee17643118119022e034c07684ff04662aaa27fc017093619cc0f3863b0b4a04b2119c4ff18b6078c10082328cef005c24d86370bba19cc174812d15560e1c0f18c988ceb2ff40328bb50a4605746064119857e02ec08c403780ca2ed400b849b181205d464485df0bc616c431c86570ce60ba41738aab070e0c946418bfd01a6018401b8023150919ce1c782e88ce3303428983aa8cdf05445bf466d857e2cfa335c52317f9198e0588b3e802712d400984950d390eae6198c0e827f0c54184866318190196604805f150a2cfc034806517fa29840ad814d02b2054c0e78c0d16fe2f445b68315003212d405d8495001e0eac407813f0d0a08ac2ee812c8caf195c6068c09060a198e2608bf68caf0c4c60443f98862039a1d5c15316da1254267434b802e0ba4096838701550d161a283f90695064e0378193193d007e00f83aa830714dc2454027830613640134497892e1a1a323c16d0915190e1cf821a8c7f11e427b4027804e05ba31ec2ab059918d625f8cb484230844051462b857218a62268c1a8bdb00442f64617903a185c3f24627833604f2310c4a10449187e14380e681fb113407e4617888e03f2111c39f044518464f584088baf175c00e45f18032066c25a813c8bdb0c9464345e7845e24ba01dc03b0015118e2238c1a869b0d3c1a68a6e87fb108c23143a587fa0e922ebc5d716b60c0c5ab45d7861e0c245a945cb902e1fa408287de80a3006402845c984fe30c205cc2db017116fe0108cc68237046c63840db818a036a078c0c701e103de06380f68aff15d42bf4129823604a2096c11b0259037606280dc81bf031406f40d7818a035a06cc0c501b116f61158c2481f3031c07c40f5818e03d2079c0c701e50bf616a82fc827b047409e45b98c6a187a2dbc6350bad16ce31a85ca8b4718d42df40018cee00022c7c6770c7d162e33b85b28acb1a34323406d8d3201b2263c6990c2111b6350846c88bb1a8422e44b98d42190a246c6a7091912be3538616892f1a2c349446f8d0211ba1f9c67507e5124633883f2891f19cc1f9448d8cda0fca236c66f07e50956315825488d718a412a445d8c4e0952036c5b700d900062d1800087c7131462b4339804232ba095c49702550c7e16f85bc85e7110463d41bf855206fa177c0cb0b9105be091816e85db0b7c18f40e38196038a072c0cb01c903ae06580ea826b047c09a42eb85b60bb20f0c12503c103f606680fc81f7033407d422585b60bba10dc2db05d5080e159856483d70b6c2574147885e162a05cc33905dd01ae1328261043d00760f58b5900d600845a18121003629ac00e805b0172080c10d806f18b6014c02b800b08fa051a10dca4915de07ac5ac806b00422d0c0a78b4d029a00744f68a9b016a035423687db04ae038a101c1eb16b201ac0108b43029e02e40a68b4d003629ac577805b1492007410d846d01762d7205cc1eb16b2080c05c419380a6002a09fc4b5023a188409f401d8be200720c6c18d04b6064a00ecabf1686007403581eb83d630cc5b141eb8a2202e20c3c4d709ed01ae0358b5d198a089455f80b913da01bc0c3848d0922123c2498b6516c22d541cf82db01120bcc62e8341184d061e1128abf00de02e45ac8b5d061a07ac0c343e18ab20f120f5c4b303d631ac651422596ba16e40354207894e081a10ec2af185d080e1868b5c830f2d0c0a7806b19822d32055c1e3011501ae05c8b5916ba0c3425982d500d62afc1d883e080d702ac05c8b5916ba0c3403584b305aa01bc2c783e0815702ac05c8b5916ba0c3425982d5169a061c55f83b10d2211720c3cb5916ba02e418680ab00d612cc4f6806f043a2d240f5869b0d06321465182030bda2d542468b6516c20b6c0c3839f18ba309c64141eb823a0b542f3863d03d604fa10ec0b9015604dc26681b102bd07ae17e8201075a028a055cb43029e2d645ae806b169a07ac55f8225017212cc16a830d07620bf431f86770d12048410e8513190a328c0048b6316aa02ac263846b16cd07ae5ae8b5900de07ac31f86770d120874112c14d1691087605c830d0966321465182030bda144c5aa848d16ca2d845b182db073e135c0458539192107ae05c830d09660b5417e84b9075a2d9c10e80a2820301bc641800b008a10c418d834680d72d645ae806b153627b40808b670ad22d941c881eb1692019457784651492115c06a88251952)) (q (ReplayFast.packedGroup 6 0x34465c4349819a091c4e742e9804600e20cec9d7060e278209ec5dd0c11030e06780d1018604f408f8c670bde002c174819d02f2143a0cec3fb080e0d2413480cb04c626bc51a835d035a27e40ce8751006a1b821aec14b0a2628c2174c25d04d2063c09e80d1019e047c0058475026a032c13180cd0e061b7c17489e3182a041439742e984ba09a40c783fb080e0344067813d18ce0d2408f800b0bde049c0618263189606b4174413d81860974134818f019e098c068813d0a4617c41ae8735035e06b4090800b0e6e1ca4287c50f13611ca619387288e6f0b6c4d78a19064a31aa39ac5f1019e034461e82e9146a06744fc812118a2002a174cc3d01a2033402c80cf01a2067c090800b05b60ba2394c2db0a1e286a2f8c5f1186226ba291c13d01860974134818f080e033c13183fb01a20d2416d800b024206b40d1819f187a17c429189ae8be305d40bc89f0833f17c40cf819b13f517c6203840107f610144db819d1385068e06880cd00b104f6061825d04d2063c20380cf04c60fec06880cd1412268c50589e70be205ec1a482db001604840d689f3187a068c02c89b881870974134818f080e033c1fd80d1019a030c50489a30bde279c0bd85f106920b6c005812108fe1c044f982ff025628042ed84bd0042307c09e819500b2013c4dc45f193ce05ec06780d106ba0c9c4ff82db001611dc11245ef9346282420380cf07f6034408f8c6700160d244ff82dd064e28043d3830702ae281a2c7c9f5033626ea291c9a11336267c0cd817718790d7606780d10e6a1cdc00542fd819e032c06880cd00c20d7400587370e061b7c399836505fa1ada1aec0cb019a1c0436e87350e620d9435a82fd8206276a174c0cd0e6e1c0c02789bb064e266a061c51d04ba09a40c780cf0802098c06889af0186002c08f847f13e205d417f8a250e620bdc39c85590b29030e12e8269031e31744fc89af0a02034406682db05ba28645128011097a008406189f102ea126c64482e90bb5030e061815714610ba660f8627027a32ac4e040c393f20b745128021097a0b6c50c8011133209a406180cb04c60c1c24985230c72163c17482e70bda0bf420a832306fa10f4236864d06ba01340cd81ab0dc200d439445238bde17c429189c118d701845164c5d819e0344090800b0a3a26bc62e814913e131760ba8c5198a205445184c5185ba289416d8a19060e1cca625c2db189605e439b832713d2052c28d8a169897267c0a5851b135930f606780d10e521c9c0054c3182ee267a079c09501e5151e215828f0a8d30be01a80dc8a570d9c207803501ba14ac1584c278c3618ca612c123024206aa225c4130cd50ac62078a48813b0ac4225809d01fd30361ac8bfd8b521992418c10d0d652076216853d17f91a8e41886448ce3105c299857f0d4629ba123c2470b4a303440e84450ce2303e213846094df0df41e9839689bb106c26e8a6e981b042c086880e903b25b4084881c94d710cc5354b6588662d92604c43317fb0a542c34bf7856e2f9e2ac84490b292f460a0809a976b11145bfc2b70b2d2db60228c4896cf10946654b65852a039a19ec29518920cf46214b63808a03925b0c5650ba51a2614484250d12161a5afc2890b111a5e213869696bb058c02781a696b30ddc2324b55809e15c60d3857106b91206296848096a70a0c1654b4d957e069a5a4c2a91687090c1654b3f84862bbe15682ca95d7156c2ca461988ba18641054abf8baa18123f8c4210c0d091e3f888ab048e1fc445582cf0fe2073c4554aab808a3142550c289055a091c1654a9b88560a2431d4a8582c606d40bf4a6f89d2106c2bf4a6b852a16224f6c5f50c1e27b23f8c7f10b4222e2530c0770729292618b832e93db05fc12981ee91db129465b48318cb20e5a3fdc00108dd1fc62228461084a1fbe2ce88ba8fcb0c5c24643fd86ee0ff2353c03d00151a862538cc28cbb07bc2d6c5ad0cb91a7643a869b884a1a5a34cc31706511a5e22284608d27138c19446918c361742345c2910d151a362d9865c8d17109c2674677888219da344c2ad088a0b2c2b485948d0f010c6244681862e0d72331c1cd050a198a33bc04f01f119d662f835c8ce320c4338810f020a1f92338c80f020622aa153c2a70ce119ce15382890ce308f4165466f8512188a2ecc2b50bb119b6220809905ee318407c466b80f2036a331c2ad0599195e22285ae810b021407346538a7e161a31dc53d0b0d188e0e382a90599185e213861e8c0f110c23045d980ae118a2d7c42108c116960e78c968ae3181c329452b8aca171a28bca7f166a03bc57142ed85da102226ec6a50aca0cba267c04301d112de58d80d5154112d60a081aa895b109c32544a18936019224ac4bd0279120603881e088d7069c301846a88f70ae4226859488ab11142ca43c78b52123a1d5c4b5099d0d2e23d8480868b126c1a542f18a560782119c661077104fe24a8064805300a418f411989ba05ba05cc4a10171045e1978565091d040625b82f081a707a424c812c816f0c6426f4065801e05d46444015802a079c096403787ea0f1a00dc065176a046400d8b6d00ca2ed45fb803702e202dc60684b3029205545bf8bd101a600840328bb50c4e066c2f5860b0cda06ea069ca8500c219aa05bc01b02ae2db201bcbf700362db46048065176a) (q (ReplayFast.packedGroup 6 0xa8c336452b84fa14aa0e4c2ab0391101e21b840685fb09ec17e42b186ce0ac2225c111089503ce21f80f2842309e433540c980e6084200cc0190c4d01b6064806c828706f40a145ed84fa13d21a2c28f06890cfe140833e892b008424a458f85122bba267c291099d0216216808483e30aac23140c383e2030a255c4ab0c85148e1568c790c5a16520a1c2b70a0e050c62244f5883a30ba277c41d0a5230ba265c44708c1081e0f582070311009607380e9004a020a25ac4451621121e13082570396062a22fc43f012a03d2203c3cf1869101615784b486bb0c5c20a83f2868b14fc2c2433f883e037219ac43101d10c3e27a8c42861311042ca85910532140433a80f685e3155c34a419d866a0cfc20440d1887a0df460683ba818701c4178405b8c6e17741a2405980b6030c068805906ba019c10382ff033a288450e830f142106760ce8a150612284a0cec305060628a2068c0cf08020fec06880cd00b2019c22f82471366276c202800b05ba06743d54405819a091c4e789b304c60484612874b033627321a8c01709363222192c113021a1f4a191c1070fb1005624d801485cf124c1734267866e07aa0d1c2390149016e02d805f00b1067e26185088187067c516806700d2030a0cfc1a3033e27020d1c1a300b626ba0d1c19f138200bc02f80c2833f0d441a78a35186628920cec0cd069e0dac12389d6827f131465a41358646123202cc0c3034615ac133826904ba032c13180cd080e01640c48131025e13bc08f814902ae05541ae848709160b741648135027e067209ac0cd048e1d7c3c289d104621b1a02cc4070186068c13380cf01a2016408f84a90292055c09a800b05ba0d742b5819f04d2098c03089b3035630540ce89cd0336132a0cfc2690196098c066813f80c20ddc0d58cb5033e1d5437081070e0901662038267019a01642918247027e0c940ba835d05fe101418289ee864b033c06580d1019a1ada09fc2670642030c0d1856b13d20c94030800f04d2098c4dd82e90b16178c09f8a1702a206ac4fa819b1879148e06181a30ad6274c13381a3080e01641908011139605d425085df0b620ba403089b280b326740d180cd048e0164030899b01860d7465a82ff13620d544d340598186068c2b5826904c6163c0d781ad00b2148a2c7c0c3034615ac134826300c230cc0d5852382a226944d68307134d0d36291834d060e0c4c51045239422285c1868a14869b0d345114407819e0344203847508ee002a203c0c304d2033c12e80d1080e002c241852302ae1d42291c0d1019e101c0058483018613ec06880cf080e002c16e835d0186068c2b5826704d209740c481490a4617b4508858f14360184359452384d2098c29182dd144628cc0308355137d17b616e826904c617b40d68061033e1d3418385f08bdb0d742c7c26904c6148e03081ab1969101e061826904ba047c2428750833b06744e9434d860a28ba0d1c40703460fec09086cb0686097413481490312030c06780d1001611d424184fa864b1b7c4d242fd80fa19c20d1c52303460d3412e8269064a062413382fd1866275c202858e85fb148c133832504ba09a40c4834d080e0fec1a182fd18661016203840107f610144d381750c21163e35a86ca8a470d3413483250dba099c061826303561824350819f0c6a1bcc00781750e0204fc2ef85e30b6218e429185ed0b1d148e253822506420ba429189bc8e0326fc0cd89f68de727940cd89b48d43099c304826304d206ac1a6825d064a0624350847f0e4e05d417f89ea8d431a84365c0cf01a20b6c00546a18dba0d3420380cf07f603441a186cb001518261a689a70a470d7417f434d8dba1a8430482690d42148c12e832503121b74133826304d206ac06780d106ba002c2428509033e1c9c0ba834c8d43148c12e8269064a062436e82670de6068c35080cf01a2002c38080cd048e1cc40ba89ca8e030c2c1848a2e8d43030c26b825d04d20c940c483fb093a332464584f90c761a820d1c26904c6068a379c737061226aa291c25d04d20c940c480c3080e0fec16d84750906148a36fc17513d118261a7899a864b1b7406880cf18ce101c1fd8343023e002c3658267019a0c944d283030e690c9606880cf023e002c633832502aa274c12e80cb04c603341648a0f057e1c3c37581030c110c9619283030f4d1b2e16e80cb019a269c50883250de61c5c4eb81030d951b7606780d10dbe287416e8c650dba276a36fc0cf01a2276c36e8c671426033439c46dd9352099c13480cf04ba032c06880cd031200740ba86b78d6a002c38186df02061ada35ac0cb019a1c0436e81030d691d460c484fa8e73055c5158307048d1cde0668735848e2672397c5370b0d068e0d681a28e53239c4208107110d132e46581b912210406610810080b309a413180d1019a016426582fe8d670d544dd45f18a26289a1a4c4d71921099e1338a07140a030c2f883488c13032c06686ad0d66041436145f186260c544ff8a030ad7129c2b545ef88f213ea243c0cf01a2121c650456b866e0892133c0d1019e099c00582db13fe0b745008a05060a0d22291c34309f5099e061812113e6047c4f3825d04d20624242849d019e032c13183fb04ce13e42c3856b0ace14f429f89fd043e28340468205138e079c3ac450f8e3e04143cd435d819e) (ReplayFast.packedGroup 6 0xf8622483e096471e443f88796956705d45a645ef839604bc0c643e185ba0b841f044ab8aca0ca21d9cbad076e2b2a1d8c4710bdd0ebe0a9852117190e461a084ab01d50e3e1c78ab307662cc21c7c3b1075e2af21c6c38f151e0e3454b438f87220e3c5914c19869e29a233fc67f08b5172e19185cb181b3034084810310d53036459810f106d2d3625e801918420d42525c17714952d1e249830719452c4614f826f03a60b1c312862e95df01ec0d489989347013c4d14653851e10943294aeb855a1652528c447055603fa4d5c09318fa08b44d54a4f851630b40fb85088bd7003c0ba82e90b62162c23485e300c916c600c82e90b6217aa11ac235078128d628e8b9e9467019c5284a3180ce296a069c01701a528be63f85d90a1128b62118606874310841d04a2b8ca2116a514c54f08b514e629c8cb301e9289e1088cb308bd14b62fc852d08f5289615b8592816f13ac05b499f809e267a511c27901b51f4e11c87d2941b09cc5064a1b8212286a4e7c293139d272e15189ca850b108426541c9850a0722225c279089509a6134805909c209740c749ed84ee27b2277c27d09dd2886085870e943309f406e4a0d84fa286236cc6d9141928762f688da94370a7c22f43418682129a50cc28111d1285e207840d12e12856208840d12f9284e509881307ae25e2509c3db079e205243bc413081e103443b4a118abe1e4a507c59905720c0407f4a0d8e16041c37346d9821a044c36c4a0b92ae157c4c043258b8617b2191c32506460c943f18111105d0c9608a83248647042c19144a7894e086a504c5cd01e9281e60b8c7c940b0a3406586b598821ad41354335808a0cd2501ca5102f62d2a500c43707711376274827f09b927fe21684ce93fb271c659855e8c4b0a940638624939710fc04c80f8935f0ae44d745f9885617e227ac03509ce13d2476cc0911da29aa4dbc4a509f506060c0863c8c4b305c257862501e2068410546f3893a12942b746dd8de61b723a5c2a30e95101624e8c4680d708fc0a0806b08091bce4db86f28f9f16743e749b18572032c14a8c4113610bf615c875517ce028a10cc4e305f9078610c81e0842f0a6c4e5418188f60a1c64e82b9089a03fc10b862b18fe032c0f0826b005606040718be718d127ee03d8946844f049400380a1044d273e279853b0b0926be0668c41135d14b627589ce83c301cc29681e08443088404880f893f3074c348c2a30d2127de06280c7106d27d621583a080930a4402449f38a62160a4e1c5311385278603c89e0817b024c05e80f493e3074c4e149ef84de07ba0cbc197041527ae03e8a6e8e97174430d874a93d3058c13b845c8c7b0a1c31e474b83a608b43a545d384f615fa268c22d03dd07962688572834b17d422e81e502f904ee2e785d308ba180c0e8813b03491b2e365899509ce23fa365c4e30d951cbe149872e8ce308ac33849e781322aba4f2c319033d272e11589ca938709e44e189c68e4f0ae40668c410e4e16222dac5590b69278e116820c8e4f13b439342a7850a0a9a309c279018a183430986250b560fac10849e180fa21f24edc08f15190c3e149830e8c7710ac31d49c380fe270a4ebc5db183e12524e9c54b0b79274611f821e939f0bc44d4c42f135127361448586935313c429d8582830710bc621858709d613c40c145f98a7a160a0d3c629034d13d654285f909e906a64d485c4805706a401549cb8b7a309c16349c784f2106403f80da8abf0a8c2af4691813210fc106869101e9270e62681ee82330a3c08c82ca93830aa44dfc28f168518e62828638937b16cc33449bb814a2ac24dcc29b058d128e1ec897e893f128c24f81fa936f025c04988c4936b2e1c5a3817b149d26ce217873883e710a4631411983e63022015c02b023126c621980cb14d61c9c26b8c7e935f10bc62184eb0e4d26b61c28408935717444d4c3c30181269e1598aea934b14fc60449a382c6267a3fdc41b09c615fa05ec5d1078602f20bfc5f902fd04ee09b821e827304ec09c87fa934317141e180be933f140c359499d812203020f9c1f316c906f60b281bd0315266620c899893371064139899980f6036a393c47b18fe113426187269223002404445458516151427985848a730a0461543838706154c29c81dc919712bc2e047d383b2156c10f47a780ee07f22ddc4af0b751d562ad847a8ea30f4c61a474b812608322f0c4010b2914d62f085348e730a3c329473784e609c442447358ab632942c347318a022ad2393cc3705a11a3e34782c68d43049435a4541812208820fbc16904d504ce14581330a8207da024c0490d411c5e2a5847a8c530ae4026862883b7033c0ed8c2c8bf317e42e34705809a03f2381c44118f90d761be835c8e03135c0c5468f8c5e305c179464788e21a3a12dc26504b609a432346f3904e02643f446e184ca096c0fb46df81fe30e405146dd9016258404a88a683bb077429746cb89ca23d235bc1dd0a72132235ac1db00151ace17982a516991a8621880ea8c8f3104323826a8d2b0a7c14d88a68ceb0a7414d890e8ce33064163466d8006028a0b7c02b02dd19ae23d819f18fd190e2808599889a0ae42cc46398a0e122a012c42d004918b62ce894c8c4f18bc16346118a0231fa042c28d0109157e04c843f01e915562aa855f0915182614680e68be3)))) (q (q (ReplayFast.packedGroup 6 0xdbc1a6430b81de1694159855b17ce165421a83390b421b0c3cb875d07ae0dbc18586eb06a3104c16d430b80120a54185434d8b9e174460b85c3078619e422580c108b61bac03b840f052a0fe43c542e1847e2f42077c5a5071a00240778239013e0b741a683790b420ce44d285470dd624443c8807b150d03be2d2835104be0ce44d28547122203ba16ec2dd05c211242ac83cc871b0e3441886c2871b0454510437998421ddc04a870886a300245f380a10b4a0ce44d2854706462444056834d8b421b0a19cc59b06710cee63e833b053e1dc219dcc7d08be1dda19cc5a10f490c9e2d0870e843b100410e432585fa3202188c2f706ad0c2e31d808b16c90c0e192867a85b7044416d42e985722f9a167c2cf05e50b7e03e89aa85b7116c328844a859f173422d42c5854a289a15fc079018104f619a868702790996241847d00a109064e3868d072d08ee2998a96840b058c02786b284030da452441f9871a2a4a0f4c1c7192d079e02b862a83770a0c59f40d38506034a008c0110f5504f627d8a6a82530a54075410188622d8a077c53f051e07e2069c2ab168502f61218b5281570dbc514406585661f4a028c62b18fe015c2844021982613e200ac0150d3600443c2859d0f5d005600a82cf0042119200ac01508c9008600881b100c6071c0e681f10e9a1ccc38982471345005600886c7045201840338241047607c4256875f0ee61c4c12386ef088201e415180bc8023169400a80110d860f641ef83dd16461e7a00ac01105ba00540ac815d00420c141898b99058a2caa010c2dd05b600841868b89058a2c5a010cb8f058a2c7200ac01105ba0054010815b00a22e0c1628b0e80a300840ad82db060a2e041628b0c80430b6c0108305061a2eea010c2dd05b62f0c1898bb6802b0b04161801500420b7402883131655014616e82db162d008616d8305061a2c7200ac2db02b600541828b00802b0b74581401180ca0b6c008830b002a2f5c0ad8525173d005616d806500220c2c0ae802102ae175c0ad8b9f060601445fd815116f2005c24d848308ea00240698171036a13e424a89f50bd2177400a812d01562a8a069c00906a2176c60f83390b7e080456e83e101450146032801105b60c2c181815b146900865dc83031791004603282db00a200440ab815102ba04f40108bb916e22f345a780ef0409008609e801102ae0144132813d0a3a04f403281010042034c008805105b62f6c2b3801b097617a42ee84a11461040609e801102a2014408040d3827a00440a8805101a6040628e8b7c81a704f4008805101a617a40dd40d382ba055c16d85dd04ca079c069849902ee040409481e91771099628e8b6a81a72f6c0698bcc840b018453b41bb80ca12f409e801900a206ea0f3cbdf0202301a0ddc0610a3a2a0209ec01102ba05440ab815b00a201945c28b4b16de2e9c010813d0bb6307c25d8bad160a0b3c1618567175615f40f487a5068a1d7209ec01102b6055c5a58051174e04ac519410182ee0d42077c1771699004616d805100ca00441838bdb0a363092008c06100ca29fc0088355180100460288bff00c229fc16d8bd900ca120c23e8509032a019c59a8a5901de30940088179064e2dec25e85b081df053c0a6814917962e945b48bf906a2177c30582bf03750146033810105be04f419d82e109c2079c188840900ca0024030805118021634601844d089202845718517076e1c72028c13d00d2018408082df06760b8427081e708120c84032800905b6055c0a8815d04ca0de4077805114ba293452986350b1a01ac52f8449014608141a6877681df00245c28b6f175218d42c6806b175a1124051820507661dda028c02300120b6c1748b45097a014407680ef0892028456042e9801e05d4174858b0bc632241a884690b622dd21bccb05147e2be42f58af084cb29ec5398a83146e29b45388635094206544eb41018622019416d806100d209940ab815106aa29ec5398a3714da29c42508021020109961328064869b297c1db8a388623019416d84cd0a423092132c35514fd079e16e82db069a056c02c413d80ca0b6c09e81e716362bc418381571669079e16d806500d204f40f3848308ea13dc27d868700c20a4c132818914da2d5c0b2830716d2119c0a882c50e92066c5a2426580ca002416d815502ae04bc0438265060e0eba132cbcb14b22a9406a80b50d59079e5a58157184904f6241847509ee13ec34380690526019400482db024e06241328261027a3094582815d0c76324c5c2808905862a740fa81e70eb904f6241847509f601a427b8293024e06240b2813d04c213840348059090611d427b84fb00c205c403282df05b60b84233831106f2118c212840908860bdc368879702121c72188cb351636299c0a88b4d15f104f6032848308fa0b6c18385130a122f72032c2dd00ca2ddc0a68b9702a214845f5406585ba0b6c5e9806517d20c445f5815b0a4a2e5a032c2dd05b62f4c6138b5b093630ac5f5815b02ba2e5c5e0806100ce2ca453e8a57057e066c0ba8065027a06ea615c2dd0a4201a45cb4c2785ba055c5f581530a422e5a612c30b00d22e941838b8c973f2e7c1818b8c8baf0b7416d85d697f32da40bb8bfe94b705d452d430b86162f5c1838bf886170c2c1818bd89843024c04b871c93eb14f416d82e113e9) (ReplayFast.packedGroup 6 0x6458580b900322c2c1a7805f14d1004e0a8801315f900360068b3d042e003459e801382b6055c585801915ed00360068223099a15b2006cb3900722bdc09580231616003459e8a99029a056457e80131629052e62c8afc8257003459e830d062a2cc4599856b1866061400d40b980d22cca01cc02302a62c2a011c00d0a422cf2006c00d09822cc2006c15b161606945348a99044e2ccc05c8a45001a188411d8afd017229140118321066e006c01c858b0bc6052c0958af6847702e452284bd00322bdc13381eb00360c840bc85b0844f30640d2c1a502ae2bda0d2c1a5042f054457e41a58032017c585401980322cc42608c33167a144c5a040198a4a006459941a186fa0f1a00cc4bd00ce01845228a6902ea003c00c85b1169a17a41908b250bba188408d8b3c830b142c5a0401f803e2af209ec0cf07be09a209cc2b70b2904961e7849481b3106406c4123836a268a090c10f1335047e130825a823b09dc0d240dd823a04e2053c26f042d02362268a0e81130a4c39340878892158c2ca4065895a31e2028c2ad17cd00260c280090c55001e043844f00ca048402881230112095c1368293051e0a545f3872b0eb608ec3738413044e1e4c38580c7000e047c3b680a70d6a0a8c0e980990b9e272455685c308ba05cc06e408980ca021c227805102460974385843b000e049408f863b027a310411d8299056e0acc3a2876d01121b9c3c680c70242001c3ad808d04f21acc0e9807f0b8216ac4e28a8b182e09540d080f684bb1c2c1fd82630802032c12e873917ce269c11d86e70c761d6c3c9876d13fa1e32091c48508ee048c09282890b1e0ab428b826b0ad21782043c065010e16943cd4051890a11fc0284065890a11fc2d0808700a20aec090871f00ca1ab45f386f904761f1c139835f05260a3c39e8765037217ac3bc82278ab6089a2f5c29f0ce2157a1afcbe70f8e121423b8c410a2e100429f89a70b2a1d943bc854b0d01019638f82bb024a047c12b82b30c761de43df813d0df208ec139841900ca1f1c2af89fd0b9e1d942e1853f0f4e036a032c44900c904f62428477027907e611581d313dd051e29f8146811314fc04481fc832308ac27740878ca607e2002c005088601962ac86ba800b1674361848508fe00140828a2f0e45001615d80870f961b0c090800505160d7c39185eb0322170460b855f00ca1df20c8c7b9083a09cc24284770246047c06e802f032117ae002828b0246047c02381cb031115262818570809708dc2f540058e8206e43e584450d860014250877d07fa1ee402585ed006a170460b855f0e4618ac51e806308c9143e3538a4109131a8451d8177147906ce0d982c686bf033415c8c40825310cc094432596a22e1c0ba8a5484771b6428786f883f31694043419189ee0642043c69b064a021c32b86bf0f421d6c23b800709121524045823b0f19021e2ce86970cae0c9400380870d361da436a86fd00f21f0c0fc835f0d7107e634d87690daa11dc244854904361f0c03e81f8864b1a5c354869b0d5e0c942ce86e6864b043c08183250e151abe3d0810f0df91aa635f86970d52041419286ae847701f411d46bb890a11fc35d4325800e111c19246bb8b2a1aec2c846c780d2119235dc2b70a111ae635c869b000e021c35d86e70d87167437e46bb8d761d6c383899b0b82305c25087030eb11aee34d89c70b82305c35d853309421c8c381877c8d7711dc244869b070e152400384a1013e2a2435d80930c721c2a35dc69b0eda16743be46b98d361ae436a86a90d7e14cc31c84a10d751ad6508876c8d671b9c4e3878c8997109426545b5889216d2356c0cb052a3102353c6a115e605d458446a182f605e4576468d83a6278a340c22b13f119462048c6e8c7308ac4f8460b86d21a022f5c14118d90d260d783490355177e2ba841708d90d7e22383fc82db0bdc1af40b782da02da2edc5570a0e28922ebc37d0fc90aa615481c383863052256c4ad0b29002602980088ba7009460d45638ac615841db45cd834a174a2dfca6f0a36117a2c6c44515d515f617283288aab11242c8452d888e002407f452b886629ac60484bb136d148e22284250b2a12b42cb4241883201fc120451b8cb2174228bc58707ea0fec2ca8c4105e100e60bc803889eb306c12b80e889770a4c39789cf0b1213b41db44ad8986162426b82d08943156c25a449b89ae13141db449586fa10dc1dd43a5874a16ba245c43b1412116a004c0091839120e004852c88fb0024350447580121ad2234c0091409060e004818288cf002431c425b8012096a012c00900490bc600482f0869300241a44409801215521f0c0090a45020e004808287bf002435341938012064a168c00905a10ede004848a8017002400543b3889215642c8405b80de016a1d7c9e90c61036603d80d8802b00543948849020a224201dc00900750e5e509897b12fe0f4c40b4015802a041c0868840802b20b4089888680231964322400980120054008438d888a16421bcc44d18f10d3613e899881930324135433b855a164a19cc1111331008601084f6864f022c075430b97422e2c1838b9485b710e416d42dd80ee00bc06c42c984fa13d2132c4e70a5503be14382c880130994004830b013e0b7407785a5064e0ce421c838d0b421b0c3b887970eba0de419d822d07ae)) (q (ReplayFast.packedGroup 6 0x39c004859b0e41039e63f850108f6152c16c82d505ae10f41dc86650b5218a41b040d18e4a00243e8840d05a60b6416a847b0a96280433083cb072a01f43b580d30b421e8a055c2d305b210cc14a80d1086e103405583e081a300244d88720811b002416c82d7018e010421f809504d20d3c33086690b4e0f2c2db808d01ea0944248840d082a1bec3ce8aab0f6d023600482d302161bec3e88b6500ee3024298825c80130024073401185a60b6416b801080130344133808d00110346068831501ce0f4434b86ec81cf034417786970ded034618a838705de03443d4813901a207c418a841905a60b641ce80e683e30c54177807b0d9d039e07380d105de0024199850104ce193416a82d706b61104026862b0e35039e06882ef00121a243e683330a020314133831505b20b5416b85df0c9a0d5a068c0d101ce10fc18a8419018a00241c382d905aa1a242c6854b07720394330857505a21b5a073c31507a207c2068c31501ce1c4406881f187a61b12073c31504ce00241e8808c81a3099c004831505aa0b5c0f880d114a1023619983590b19002600483ab0e1a02343d18b6706c60c5417787950f060f44073804f0e8e0adc5da845506b314042a583b681cf0bbc004879507561c3421f808d0f462d9c1b183150f060f4416c82d505ae0d642f8864f0ede169c07384b48757002404687a316ce0d8c18a82ef0f2a1e0c1e882d505ae308c31580d181220134068408d80120c5417787950f060f4416a83ab018e1c340468a1e87570c5420b857500120bbc3ca878307a20f1c3868c2301220eaa1e3c315082e15d417780090f2a1e0c1e8843f047602641e342e785ce1e8a18ac3150012195c3c743c789421dba18ac65706290ede16c82d505ae10f41ab8bfd0771039616c82d501c90c5634487c50aea1a5c37a8445018a0bbc3de846506c6118421187b1087a0c521d5c43d04750cb620d823a80231054195801107290c7e15280f685e319242d985ec85df110c6078443145a0bc400482d305b20b5c02886e90f061e2406283710d361e8c2ba84e30652190424682e908821c3211dc2d905aa0eaa046cc330119016e029805b020108ce5fe836080130024222869b07fa0f1a0c1c0990abe31dc1dd413982720f741ec87bc82731b341e886ce81cf152c1dc40e5847608ca031cc230dbe19b418f40098d2e00241908138808310fc1348c771435002634d859d076e018c16986ff0f5a109c1b8804107f610543e280e70e86139c196802f01ca0ae400440e7888e0a4415c814a8083018c2ce86ff084e0edc22387ad06e219242fd864100821d0c273827101ce13d4026861505aa0b5c308835a81cf1d0c0178a850bb21d5a020c42705220bbc02080e70572060a1fdc7ad06e20b4c16b83290656139c01782ef0e850ede1db80630db60fec40e871887f7018c36d8295084e039c03b80e9005e1c441b882d305b20b5c20a832b0c8a19641cd85311811018e031810f0b3a1a6c36b406386d20fec15c806287f716741fd4063888a165c2ca84c305aa306c6198b270bb2018c65a8b030a3a2cb21fdc69b0e4904e62ce83fb0f761bc42128105088a194c25087610eea08ac0e981390f662f9c12b863b0b0e270c3d8413980321a040db854b02721d3a1fdc29f088a0fec082869b0f5a0dc4250877f05aa0b5c22080f70eae0adc5bf8be70a021f341ab8c5f0abd100613982310a52084207bc04f01ed0fee34d86fe87e70adc0a943e194c2039a1efc097014d0f1e2ce87ba876f167439242418a6209021d5c23b0cc20eea1cec3cb07290e6614a815281ef0b5416b844118c203da1a7c43f018e0b6416b83d30bbe0d3a1afc0c705b20b5c1f985b701e90d3e3308268862b0b4c16c82d708361234320869285e3102c23042e78f122db437442d1887e09a433485b714360f2c06382d305b208ec2ba82510f8a1e8c22f8395020601dc30b86fe84d30b6416a80950775099e1b1846484bb0e641f3839c84b70a3c29f873484ab0844465868c84770b5c16c846c844f0cdc2534065855a0a242178064842f31bc10b42238d0e2db41d88a6a842f16642aa80a4827b04f410b87db00fe206a10bc07900fa21ba09ec855100601ec49f412d8a6a04b2002c005027901960028064810f00140434009800a00220dec0050ca10696002849a8327001425d4185800a14aa0c1c0050a59054e0028522829700142e9403b800a00ea0a4c005090504c60028182825700142334025800a009208dc00505e102e60028408810700141f0405b800a020a01cc0050325005e00282d0801700141db4007801600160038017192e0012011c28d0669007e0848c7c802f001c00b401984de17aa00bc1cf000b121423f8477003e005c22286bb0ab2315c1fe85af09ee1a5c00280190f421e4c3c6878109c60bdc1e88bec803f005c3e7879a80331e1c00287b4802f16842cd87a0802704c40de400d80262cf40068b25002e0c4c59c401780262cf400c8b310966005c57e800d164a2ce40a4814f15ee2c5427f8b4715321a14341805b191a007a00cc14b002f004c59e801715ee054c2908b0a802f004c59e80170d0a008a00bc01916620034592801700262cf431b85dd05ce046c19081710072006c1d882fe8073004c59e800d164a005c2ee811b0c6e139c1734023801a2c9424983aa8033) (q (ReplayFast.packedGroup 6 0xb6416a82d70c2a197c1dd809101fa0ee4026854b0c860d820a5c10505e5039e2ac84490012165412b82ad056e1e743a980e7001211ec39080410fa2161c21787b7004a04141b4831e81cf002407387c1004a15642248595055a1e7423d8721020a080c3bd80410fa214c431c853f0ecd039e00485590892165412b80410c761f42022c0250012041461187208083002402282b9089a16542cb854b0ab2140402087c8808b00243908009008a1e7414f8025020a107c2ba80c505b20b5c220846d06be173c17980e58ea60adc048800917ce1f2404c877b0ab60b82022c025083e15ec2ba80c500120b6416a82d700a21f240228721087e1234247846d0b8216a42e780e5067e157c179802f0ef61d4c4d3855b047a2ad465281bf07fe140439f83570bda0d8c3db834319360d1a072c0250012040c369408d8a060a945ae4045801201443e48c7f08f614042a58041804a107c2ba80c505b20b5416b843d091e01042d480910e0a0d82020c025083e15d406282d905aa0b5c11a40258012039401287c1008a1f240708040808b002407280450fa20144073404581ca002437d8b6d0012039401287c1008204e4012808d01ca00243db80450e421f0437d814b0c2a2f9c1d982b70a021d4c220804f0c15052e53584e1181214c416982d905ae190432a8331073600bc03b812882731f24070c3d30da502a62d681f8808b039400486d30012039401287c100820f4c12e402581ca00240a587d1004a1bec216861f01cd0096072800902961f4437d8183004a18ac39080c7088200bc2ba800901ca1bec16982d905ae011402187b7015204e2012c0e10049060e00480e50df610b40c1864b0f39097617487c883070394004814b0b3a1f420a5c00901ca207437d40e58082060c0a586f7079e1bd412e80e48297060c028814a84bb060c54d814a847709741ed823a84bb1b341eb87bc830701042cd826704ba09a40c182cd876629ac26282d0830710e44d88183018e0b34086824f03010b366248a6b068213846048531005e2d9403b82d305b20b5c4ea845108a6123408b8b190caa0cf416687b085a30a541d9813109ae0612166c2d305b210341cd426994d60b4c16a8c490682115c58b425d8f8a0f3c12e42678b36010440e86d707ae09762d081f0849f093c1ed83d700a21ef2127c6cd00a208ee1e786ce83071c6c1e7871883031e541e7878e82eb0b4c16c840d072904e6246873f0c8205d207dc50101f5010609c8041001206040c181f10b361f24028879c83e31f3402887a28307167400485a10fa10606004818303e2302453582950c7606041a08c4883070a5431d81830012097411d840d011a1f24127879c84770a5431d825d181214c400482d305b20e4c32a861504760ecc02885010f3a10e407d425d8f621ef43c7824f8892019211dc79515561eca0c1c2950866002416982d905ae0c845358c090c7613842988391011a06043e481830f7907c62d087c883070e4c1b984ab0cb5060629b84a505a60b541d981a517a504e600486fb0296010402886f681f70b5416b836f06ad03962cd86fe81530024208841b0f6d0236004808d0f8210543db408d881a103c3d8405d85b20b540c140418012010436986ab00ba103420886cd103a1b5a02ec0090da610dc16c82d505ae01742a58a010cc2023436b857508da031c358859f01a21b02046c29500121b4c16a82d900ba152c500866107960b4c6048531072618ec366405d80ba1b5c00486d3086e0b6416a89b10d62023415682b30d821af40868182811b29ac270829508660b4c16a82d70b26140404683570c9a12e40748329008a1b22046c00906de1b4a02ec0090b361b4a020c041012a017436d8091184501760548041011a025402e85a10122308c386405d812202540c082ab0c7a03ec07f83f500ba192a020c0a9011a04e4072804101a2060638c8a9b0b361c9209cc08d0152039402082d505b210dc1dd86650b5204e4169818116ca1684604878f073e2c6a0c0c2d505b210dc1dd86690b7206042cf87c50e4a021422689a708f61dac4e9877e830310dc3d185750822277411d4139822a1c34308813882eb13a4198405b80b618aa072c0410dea03940a5c5a10dd1039636d814b089a0b5416c8437077619a42dc8a9b0eaa2bac37f86e50a9615d4072824f0d1a034c371414b8822052a077c44d00c9010616a82d9086e0eec33485a30b6e031c020810b01ea094411d840b081e104407786f50dd2052e54d86fe81df042c07a82a50532042c173861f00ee0304114858f01de071c3ab40a9811a002437d87c101521c840638041087e0254134879d0cc210b430f80770c9600bc14382ad001202143b389ff066a1cfc3db814b0fa2163c6048589059a08a429884e1036227b20a5c575065902a6004844d0572052c14a87d10152039e2ce879c815705d40f640a9850e0aac0a5408d811a002416982d70156039c39086db086e0454206870d15561c54054818106560ca40178c4909c61c920c0c00906ce1c82054c2d305b20b5432086450cbe196405441398c56013416a82d7086e0d82068c0d3030102a61dd80a9072902ae04680ab00121bec2068437011a1b6c16982d905aa11ec2a58a010cc2169c1e5867d072a116c03e86e301a21bfc14789af06ce1bc2068c0090b361bea055c0ab01a2) (ReplayFast.packedGroup 6 0x13b428b40d9818a0df44cc80d900f604d216ec8810422252a125c1cb048a09a209ac395049604d2134c12f04d20b740fd433398fa254a198c59b12c50cae1958356865b0444085883486570ed42464327846208bc4964183845a060a008cbf700210c7e14881650086099a043c055000d004e15b844916fe141404385950ac2141c149817500250b5e085843b05ad0c5610885ed11b10c2610885ed11090046028801086030c043f381070fb90c06088810b10650bc6430884b05df0dcc1508439062e140c0f542ed836a058c15283170a062d5216fc1070fc105fe2f6803502fd0b6e1b38a2a85af0f6c16f42d18bda20e200ec15500390b3627184e70fe90b1627184e7112509e614982d684bb043c200424f84f20972025c2af0095090e1158b10846f10841d2423582060b12014c103144d00461b785a1046a0ba401489130ff2225c16c840f0406242c151809309160f6c48a80110c7508d62d0823500520ba42248559040e093c11d4235846a0a9401482e9046e080c5f382570c76285c121895101ca25c2121c5590892093a11ac2e9115a00a411b84490ab22f9c12b824314d60b344d282d10762010c11a424397ce095c31d88af07b6103c417824305b6226a121cbe704ae18ec457807b07b60ecc2ac8449081e14fc1c183450e720fdc1648887139e10e431a81a508b615bc1e6867d0452090a11bc81108921f8c2ac824e82d3072c11b812f18da05140b442e78bda084446842e1943a216a16cc59b123508ee2cd8976821b01ec49a40298476043408a82e9005216743f5423b85d200a464a810b040f166c45a402988920ecc1748323086631245b280290476022a0f5c163036a15c2072c3db01c905a60b48508831707ac103818a82d305a43804235878a0dfc11a41fd996a07f4284418f831e099c27b42d78aa615742b481750b090b56238863e85a7033c2f24269825e1b8461d403798b600da133c18f0952062212ec1d300f21342127c317009e0c22121c3c313390906208841310d908f6209840d10cd08ee06789ac83fb05a40c7403787ee00da0fac1fd0ad207d211ac3f7070a0c9a001c003070a0bb2119cc1704de08c431341f1852618ea0dfc9cf023506f608d8a24832f273c63f819708f5064e4e781930e5e04ac2ab8a24832f1544095408b852a269431d808a830701f406041818a0608520bac4f309da002a0a5c5030c1503ee172832a8003000407d413989c6139447940dd89b61b7a004c00901b903ee004846e8003002400040f78546024c03d853881eb107c10840ef8b3616844c040e78b36231a072c093091503861568c4e8173173c2e8845d0c36065a044c44100b9020e149815280bb140c02782f318be182a022c74b18f9010603980a2804b130c65a83448023095c5f34009804a00240088111020e1ac400480250022044c08380b908b2115c23d82b918fe308c315854b0a02010402283b70f290116280854b01a601140f080cd051209ac0e4802a808b0edc3e640418b360022008c045002201445f380b905320adc07780f70e8d0046004859b008a009402e82ad011207c454d87bd01c2010439c8345048614fc35b83f5085e020c25487b3139e07ec1b9873b00ee00d400840e1808a00242cd805d011203840f84089808a00242cd805d01120f5c36b80e1953608ea044c00906de017407080250012104c073845b0a9619e407a833a80bb022407080250012104c3ca870d01de039402e845b0ede19e455a80f58c2a03ea072c79500120f5c360408981c20094004841305a60b5c23d854b01ca1e543d180ef01ce060421585f90292022427087890e5a0bc419440ef86de0022072c0e101ca113415c8c1b01fe013404881bc81cf0094004841305b20b5433f8a0081cb0094004841303e203bc54d86cf049e1ecc3de837300f6116c2a7817481c310e400440b980a20ba438640458b420022020c7bd0ec6002401289c700fe171432c8174801301140208009004a02e43e0841901ce1f2416982d90da6040c03d8721072a060c32a4045801202e43e080e70271010600480b90f82039c3e480e1001201043e880450f3a0ab44df800901ca1dec05c87c101ce1f240128767138e27f42e081830e41039600480410fa201143ce828901721f0401282d904b61cd41208766808b00240df8721053e039c3e4843f008a02e43e080410fa20094119877b04b61d9c4e385c1182e03d40a580e48467002407387c9037e1c8421f804501721f04070805c837f011400482330f6e31fc280847b06d206fa119c00900821f443aa877b18fe11ec02280b90f82009421789a90e72046c3b384d713e618e20dfc00901ce1f2421e802501721f0420c80c505b20b5416b83570c9a11b44ec83011845011600480e70f920094022810501221c8422682b9183601340dec43d05b20b5416b847b18fe152c2808233078102e600480410fa2009454d863b0bf21e7414980b9020a1c840a48c7f03ce06461d88cb48173002402087d115361e7431d82930e7e06e412b853d04b2132421587390ece17e407387c9004a0644390829f00321dec2ad8ab502461d4c05c812b0f6e1bcc11484ee8323002402087d115361e7431d82930e7e06e421587390ece00940a487550f6e1dec14d8190817310ac2c3858304b213c427580b9037a0e040954183887a))))) (q (q (q (ReplayFast.packedGroup 6 0x50c27e823b01da12844048bf7049620520a1c59d102208ec34587d90502031c250880909c6106c2ba8bf7102a0c5c1b484410abe173c25c869f08da1a643fd837b06fa0b8c29883a1102503fe63a8823103212840a187eb00c61f8407f87f5059217643ff40ff894211ec2ab854b18fe0ba415c80cd101a11142ec87ff01fe06dc04880a3014e01cc5278806828731d4411814309fa0b3425080ed101a02243ff8bf71052092e05280991571050e40c8c7509422034222824b036206dc28e82c100b21ffc15b8bf7176a050c2ca88290a961a04348880703a2293a125c823049603b4250880d03822fdc41480a513cd092e04487fe80c731fc174842700c508ee04487f883d715641c641c9817a036411d82ad0476039e0e78c5280c7113415c8062817b036400880bd02220c0415f81c905c102f606c8011017a0b9c177824b047607ac15c847b0a96168420983d712a2025c07389330a8e04d44b888e1080e26f41a641eb81b202f417785a101b2104c00882e707ae092c143895103d622b2177c5a110c9092e4d3843505ce0f5c11d825b0b42092c49942e78b4225ca11dc5a104750b6e1eb824a81cf08442e283c30352039c4a840bd954202f2153c1cf189d0876153821c859f21ec2728842817b0ab405e82ce835308b40d442cf8022036416782db05c3166c43d42db85b60b761eb843704950b6e2cd8944835306a410842cf8b36264a01cc2b90072308c315866d08d200ac63f42bf822a04444324287812e0254452400185f20bec00041eb8546077e1b7848a8387077c2e040d98b4203620d9c23104de0b1a094c271053a06ca073c231057d036607380d91362036409480e700220b4463f8755086e14041b7859b12ae18ac02680570072246c47482a1062e07aa06cc12901ce00440e1828701b2044442087550c56079c42d804d05de213206cc373081e11ec2a580d9108221a43aa84e7086e0f5c42d845b012e19e433d867d0cbe12e41e18751077a219c1f7837b0a8e10ac29e832910a60b8c1168c29075103661b9840f059e10dc1eb845b0cf219ec2e183cb05ce17b406c854711c50a1e0e180e7033f03341498197832e0ae463f847b184600940cf81e103ed092e1b78350838704a4207801105a210dc1eb82770222092c0e1833c84ef166c436424b81ce04a423d854b00220b441eb84370eaa103c1b9859b08b621b44ab86790cf60d4404b865f0b8624ec3a8897d0a86092a124c5c10cbe101a094c0110252072407341df8cbe1d420e4c1c9019104a607380d101ce04a4088859b0c561d540f381c903bd04a6073840f00220dcc2cd81c9025210dc1eb845b0cf6170c3aa840f03ce034c315831503bf01341788850825323f444081e70592249a073c40f0022039c124829514d6302429884a5023204a40858b6511621a1c03b888709f6135c4d2863b156a226c45788a104ee27ac11681d30cb904a60738249023230242988295081e004409488b106e610dc1eb845b134a18ec33d889b065622ba094c0e7049204645358c09094a138414a80cb081e004421d81df09f6136426b8373050e0f5c04a845b091619e433d82990cbe12e42c9826b0a960ef41f7832f005e04a455a80c2850f0a544d2863b156a24dc4bc82d712a5077e21d80e70492046460485310866103c008837303e226940c98a1303be116c04a867b09160f2c152891513d6240208cc2ad0232084a124c40f002216941688207086e0f5c04a810b06e6166c22d848b0cf20a8c30a8957156a140418b835705ee25ba10fc2870c45039e00880e715420c8c124821f05b620ba10fc40f08760dcc16e886907ae025422d848b0cf60a8c2e182e10ab62ad410f800c85bb0dcc21d840f059e0f5c04a845b091619ec15185c305c2096c17342cf84ca2392124c0e715420c8c2078011049220bc4588373086e0f5c22d81f10cf219ec16788ae8493103c00880c708760dcc124886907ae02540f8845b0916219c33c82510bad092621d82dd07ae025422d8351091619ec14c82490b86266409a81f112690b7621d81f11426116c1a88679126e305c12d833285b70dcc20782db086e0f5c22d86790cf6170c1e583090bda036419f42db84ca223a10ec289134e1cd455a83f50a7632dc5af41c385b617b2073c40f0022070c07382d107ae10dc103821d06e6166c22d886d060623a210ec0110386039c16883d7081e10ec04a83730b36122c43682a505460d4448d8957127608744d342d18b3626020e1c59b0681039e33184fd0022039c1eb8437081e070c16d859b05a1070e0738367012a0f5c21b82ad081e116c245867b054a0a8c2e1859b05ba17b418a81c3119d0b76425886109ce156c55a801b043f140410f40e7855a0cb4073859b1102099447e40e781ce0cb420781cd054e30541988cb305b90cc621d8c7d06610b762cd82dc86570f2c4f541a980f206a2167c5c30796036210fc0c7086e103c18b836708b6122c33c82510c2a0caa0efc439081e22c448b8367059d028604d821f03be0282168c2d111250d0e29989ea86830444085883880730a440218038867f151c4464041808203f219ec59b11d1084e14382ad019629ac5b28c490cde163c1118cb5004e0cec13582130901032615c8c230c56033414483790b1e00ac0644039984618ac01c80e2826b0a2c29f8345139e) (ReplayFast.packedGroup 6 0x6cc3178c1708be080c4c84063826205fc0dc8737015205cc03189b30cea0aec606887912be08bc16380b78c62170c0908547131d018e33a89f7057630340dc81ef016e20dc44c88a704ba0fac03140b78cea06e40d9862f182e02dc12e83e518fa092a0bdc11d0c6105ce12d8131057605fc60681ef0462080c09882bb02fe30340f781b902f601e42ad8ab5047e05cc4ed41ef846e22720b9c5f90a7a05ca0bdc2bb181a08cc41b416d86da05b2098c1310eaa0ba400982b9089a10bc0bac6df063226a408d847a826304c43f441738c6a15ba08ec60f0b86036c06b81ed03de0fac0bd8173023904c60ba813084ab013c28189cb157e08520bac17f057603b42e541318026002c0ba40b78246213a005c2b7135209540988259053604ac05b800a853714dc264425588f2141c0de417f81520a540bf833511e905fe14a833502fd092e091890e82ff26c41258695037209c40bf80a9117a257c084824d845e0b1c3178c170e05092e14a8335041908de0918906841b23b455a417f852a0cd4009417582461ff2054c321002602a40ba8849083a2124087873702fe1d54174847b11be23ec2a5829b045e025c12a88d70a8e23dc1e98aee82ff2124087873711220a7c0bf88df045e024c10681b70a2a148428e88cd17ee029455c8ab719922aea106c10f058e097431888d70b86151c09088f682ff096c10188d7005223ea0bac0a9052a0c8400989a5136218ec60488ed11ae224447b8531076601f4084829f082a16fc47d414386e215f2060c3ed003f305c00f40a9837209c41908013057e02a40a182e9057211ec63f85010182043c15e81e70c5621fc427804d02c6092a060c54b037209c40ba8345051e151c29f84d70a2e12a4053854b10fe217c43e8097053608bc1e982c70c5e18cc25783c3041a03040e8807703e905d60dc84e704e208dc20e817f049a05d412e85e6846f215c43f83df10bd050e13881b905760c8400982bf01521a546068143106e229c1178174828709c40dc82bb0642004c15f80a9181a050c5fb81a1834208da0a1c2bb0642004c60681b9014a1b7455782ab038a0aec6068245156208bc0a1885e85571a540dc8271055502a61908013134a0a544d88c0911da18ec34a853107660aac46288a7113a230420a807d015227aa155c1090556305c31782c70366179a155c45f05550afe19082bb0eaa096c1018ab511da303415f8201106d0afe0dc80a704670a7c42b823310fd0aae3818960846708cc22f42a798be272a144c08b1231092e21e831706d215c211bc84f011621220c9c2b7032506fe65a8ab48327064c1fa8b7f0b2a14140df4201814e22420d0c0a7011223320c2c1b7109d05d60dc84ee8287237c164890e822f0fdc27681750b0206fc29740138b4a02040098117030a050c40882b9010616744114143828602040098117030a1a2c3ec841d018a17643fc84470c560ae4174804d010616bc40a8819102610f418b85750341050e08b80810026061404085d9019a308c15c84a105d2020c63f847b05fa155c0398a4f028616743ff414388f6152c61180910c56013410082370b7a18742ce85a9028620a211bc59d100d08062ce880c830b061434582010fb20a043f180c71022138c20d8575088a12842d78813062e0da4220824705ca1a6432086490aca12342d986a506fa1fec40a838b0712156430380df006e0bac25b42018b3a061611b868b0d361fac08287e0822f020408b85d9040220443f687f9039a17643fc81630c560ae4026831706d2140c22a855b0ab2202440a82a10309080604081170b3a092c10082378d362062100c5d909961fd43ff81b9053a058c2ec87ff05d218ac414804d087a0c5c1b48548822f0a2408b859d1021045e0408289083615ec2ba82cd054e1fb43f1827f018e1a5c3ec8035062e0da42208201022e137432485310b66037c03b838b046e204a153c59d0513004c144808081f7105418b836501f50a2634d88190fd6041434b87e084971a6c41141cd836e06d43f64153851e054a0cbc43d062e0d9418840e985ee2b1a070c1cd01c102062d2808081170da422082ec810302040098c750d0e0a4c2e580cd032d0206040801303ce172c0388c748103205c3fe829d0fe606e441080810fd2058c315804d062e0da428182e90ae210f44134081802603b42e587f3102e20842738c750ffa09c44d2829518922d945358c09100a00bc0458077004e14c454282d30bee0acc26381f9101500ee1468609010200ec0744185887a15c207fc6670c09018e14e822b03a60ebc094401380c6092c4108013051203fc31187fc81ff03fc15582a681ff02243f440a7883a139c07f4025838230fa009c24b102e018c00981e708f631fc3aa8c230ffa152c012880b012206dc05388048027092c41080630fd206143f986870fbe07c441280890ffa0adc0098193026a209c1fa8805134e27f4405418584961fa4410806309ce02243fe8071057e1f7a038c2b701960a545b28223030a022c0388cb0857f107407f428784561a3a03fc7d9102601fc400424b8d36018a11dc0890fc5050e21e814a80c7169403140ff8bda00d42e385650401018e63a80ff0b3a1284408841b0aea11140a187e305720ba403185d9102a1f643fc84630b5e03140268813062e10f40d0c1a10295050e2ce881109c6)) (q (ReplayFast.packedGroup 6 0x25c2a58249067101ce40080d91265014e2d08073051618ac02982b9019a11f40fb866a80e706ec0398c95037601cc22682b905d200e405e82d1013a10a43aa8c7f08f6279436f409d84ee28343aa8717086e09dc2cd895712fa025c0e1833881170d4c092408185ca03ec06a839480e70a3c29f858518fe26bc0c840398eaa00e2036c1f31866100a035c0c7012602e4078819b03321862032c6f3188d017e0a082af047e156c0358bd113a20154039800680bb0a9433b4033823e06b2006c1cf001900ae65a8471188d00360e58033001a002406682e918fe11ec15c844d18461d542ab81e10c56015c015826b052e10c409485088067072c019800d1272071447388b30362246402f833504b2095c5f3897f087e0a9402e804f04aa18144aa85d50ab608fc110405f91660a940b1800913061394063886b083e017c2ff805c80bf09ec2ba869f0b99017602781808067002431680090362072c0e28033184631fc23d8755012214042a586750b3a23fc494896502c616f430e8603034d00ce0e281cb001200340d8859d11fe2324494829f0066259411f82b3134e156c55a84350a02081402781050302220c30283350baa09641104033853e0024091810511060cd412b8be704aa265a006c00d00be18aa006c1cf02b6072c0348159001a00240a680330566156c10180a080671b2c01985590ae500ce36e80a515a62b8455c82c312ea0dc44b6400d839613f4004c009061e003200fc4a312d9003600f800d001214fc1a284ed0e720fd44e7811b0b2218d42b6400d80120384006801f83260022006c00d12ea24640368009033e022c459400d80ba0034040892f045e241c33a8009036e01b442b810f04e60b1c31885c3133207c44a3400d81020024036800d033e3032006c06d00ba19d40408009001a067c44c8837013a22f2006c06d010208c402e8009052603b431d808f13c200cc4e78065003e09e41d68be7076614c4006825f069616142c3821b0a4e045c0d28635151e12c45488a95168e125c2a6401f8146243c0fc8441003e1832051c23104de028c0e981f9012618340608624814702244af408b8b96022202ec05d01161d54459408b81020024149863b0eaa230445e889d113210540db829d04ba1a1c41b405d81020024149805d123224e44ba863b04061cd4152897b12fe11042988415012a013c4f5851b01f1017604080090526042414f863b0406017450d85cf182e170c317806d011609cc4cc8947124606dc0d9405d8882249402e8990813b10740db825c8067023c0198a8d13f6215a045c109030a08ca040c009061e004a036c6870011019636e80a5150d00ce04789e11519005615182548013169403280cd002a26c422682b903ce18ac611886b00a6002401982e9051e013448c88e712fe028c21e807508ea02040b7802b12ea136418c842f182100ce00a8065001218ac02681e7123226c443588e7136602744ba897f087a0202004c1e71232140c4738163036a26c4435827d018a308c048862b009a205c49c80790eaa2554150822d03a6085423585ff0c020fac1f885770af2170c307861b00da037c12781ed041600cc01884990011020613e84e7006a052c2f98a8480cb00540328817181a0a5419a8071002a239c0328817181a0a5419a8975051222ca032c08100ca005404588e68103019404080d3010226cc00a8081134a02a4435408180ca0204045c051019102060328015010202dc4d8808a8103005449c881700ca24640b1808112ea2db443580ab12aa074c1508613049e14c4217847b1352160c275811a81571d540324081859226c44354065802a019455088e680cb01944d98081055a019439c8345182a0fd41d881c7196a31e2040c065002a020448c80ab016f002c4ba40ab802a2694045c0a710d5020600a81231165019600a8081085e022c47388910fe6235c5558065139a212421a85310ce6237c0558c7c8117020400a8aa1011502ae2e7860f049d022e459812300162462040c0150102022c47388f51122235c10988490882107410885c1182e31f410e88de811702040458131016e05cc05380ab045a257a055c07904fa029c4af84410546074c63e85cf0b86183c08e80ab01ad05ce10088bc8263029c4a140b7802a0874054c0a712e9022e0408015016e04c4054808b10d621e442f82ad03421104022854b0676165428283f516be26dc4e6408b8102005405b80a9026204644ba895511da022c2208919008a152c51241319272084c42b40b79166084c41b40a9802a083410e886a80c70f9c1dd401580c60054054800b11e9005603180b711be23340db829d02fe212405488f50e6e00543f9810f045e0b1c31885c30242052447b401580c602dc46f88cd036e05fc05488f50e6e0aec44880151366235c14e8286816f018c46681b702fe233442487f3016e096c46b40b7821e0a740d9862f182e0bcc3aa889080c7018c0f380b6823b031408e40b7816e10bc03182b9089a05cc174817482530c6436f40b782e619d409881b902fe1cdc054887912be2484062810f045e05ec05b812882e71d54031c13102fe02a4031817303dd047603c81d3023907be0dc873700161a5415d8c0d117a09344af417b90f2250c193895f00f206cc0e9817a82e7018c098817f0152096c0dc800b0576303445e8943053e) (q (ReplayFast.packedGroup 6 0xbe19a85ca804f1fe448582d7122900560248015056e009c2cd8039038e079c60a803f153601cc42c889f005e0f5c04a841306de122c151805f126100fe01c8015056e071c60a81e7009219bc2cd8073113e022c4a440398b42012400a80270072014c01f800b0326151c05e811300a900e62d08049002a009c2278053007e002c0c980bd00aa200401c85ca807f035c04e8111007d012600a805b0cde005402f801503ce009c02b859b005e10dc031804905b62032024c41300920a8c04c836f09160f5440f4063819a0124454405b80ae0054013844f00b6002c0c9805503ce172a02dc43705b6035a02bc015004e16842cd80530cde079c3f0802f1072017c04a83d7075a218402b82a30ba2169c031887480a71f6403f800b01790126088841300b500be1a082df019100562d28027017e01242d080c300a6037400a8ab50a0202a4017830f017a08ec40840a9886e1fe416d80a8805f03943f681cd040a1f8a00ac053075a113c0738015061e07c405e8397005e1f8a073c4130ff202a402d890a802b0054072c2dd1136048c468401590121fb40e680150fc5037601380bf0092168406183ad033e032e23d855718fe1684029844f00aa039465a842f072e023c03885830ace2a9c28c8aa48187014c3ec884d10a60f5c05e830f1082048c417875508f6052442d854b10ce025c15081830b761a3202dc3d700b5012605f8027075a113c2e585a1018604443fc819f0eaa11ec63f862b184603943f681cd1012152c280804d0122204c150804881871f6405e8755089a31fc15c866b085e0372017c413086e0dbc017845a818307442a0805c817f009c03f805301ae16842cd811107ae104c48d809d00b608d44ab875501a5028e2d0811c80ff168413b407180fe043403c807d10cd016e04b81a88093101c07f8214805f19e433d8c170b860bcc079884c804f012408c804916da012440e80710d0e088c5b2807714d63124013802f09c230242988295019626c40df80c304d60a642d08a1700b6028c48988e101822542051c0bf009e0ac407c8641013217f405188da80b7285c456805b115d02fe48a805b85620f3c1be86a2809301c40738aab01ae0f5c078805b01a60254085859b0b42246c152845f0ba20f0c076804900ee02fa076c0ed11d103c60738aab01ae01c402983ad0202034c2cd80f08203308c64c810081cf035415680e6823b166c4ab4063886e0dac17b8063091501c608e8b6d00e104762d081e7043e081c06b83d7012a042c103836f0b3610dc1d6896f05ee04741f483e70776199433485a90b6e0d5c3988a0a823b10dc245845b054619e44ab86150cbe2ad41dd850107de0d5a089c7d70226200208dc2a7022903de08180f6822f10540a14115887a05b2083c0d718e9017e0e2805e8083042c0204105882e0d0a06cc1c1063d014e0f180528047078c01140cf86420362025c04b02d1000e067800281fb126409640fb81f6280c0bc8a4a81f72dac52d8ba681f30ac45b0805c81e702a44e3891481db048c48d40e598fe19ac26b85f8817306dc05c40db823e137a060c1b504a902de4c0809912ad021609c88fc80db0adc09a403f80da078c05b800703260722003c2b703b600fc003406d80da021407680d4810b01b406d81e3016e030407280ed010a2fdc2cd80d701e31684168808b12f903b6060828d03c62d2405b40e59556034a060c06d01b6078c05b80e50552035c5fb85a10b3609dc474824105a20dbc15b86b708760f5c04a808b12fa116c24585430cf60a8c2e18957018208e42ad8ab500ee15bc24f812a81cb06ec06940e18ab6012a036c1e3016e14fc4e089b31812015605e85a110221fb413287d8807f05ac02a831b007e00b202bc8810abe2182020c2a300d900e600882a900ae00e400882b5017a035c147834501fa31fc23d86b7025601042548c8303e9036e0f181e7016d03560e480d6818309f420980da80830764020405380a602dc0dd80c101ae269419140c183760454085844f0182036445640cd8b361faa05bc1bb004602a402980d5019a008c21b83ad00a603844d2830f0a8a151c1a287390a7e02dc12d887709da0fdc1fa836f0346046c0ee8591034a0e3c22d8679182e16843f1855f1011038606689a5028e02f2066c0230152014c06680d581ae03541eb80d3054a02542d080d30482122c2cd837512dd037e2cd897c81ab035406bc5a11929035606980850b4202541eb82a5142a077a069c5a1040d033605489a5136602f42d087d910220b243f640238376008a064c7eb022220e2036c40d01c9008e05480530b42008c16888b1134a26cc43482e7020e0222011c0110b3616844d985590892080c5f383b3040e255c131829900da25f450a802310da2064083836f01c902de29f8739026a0d144e783f504be13b408b811b0ade12fc2c840ab8a6209a2054c0a9016e02a405587f700a6225454d890300a22414045c37d012a0f6c206810b0876031c1b7845b091619e433d8251182e197c236808b01e502ae05485a1120102a60dd85a1015602a2060c0230b9502e60dc883a816f166c48440ab93660b62054c7f901b2244a051c1b5030102862d0809c80a7169402940738b36201a029c0530b4201ca04ec59b127501ce03988010b3624ec4d882e90eaa26bc0a48853126e24ac23d826d126a) (ReplayFast.packedGroup 6 0xc8415187fb0a62138c21f80990a7201dc25c85b7075a107c2ba80c506d21a6407982e3074e25a202bc00b0b4a259c5ac80b6807f002c2d2869b016d00d601f8aab006900fe00580b716b200d634b8057001602dc06880cb048e00d4044803e806b002c10f80b6801700d402d80b90016042c2ce891f117602244c4405b96b2016a01ac69b00b5002e02d869700a2167408282b700b604a414f808306ee002c01a89890372054c49e806d130a106412e801280db195c02d400b80b604141bb8051088a002c20e84190b5e2612005c05b020a0ddc028859d056e04a414f8083021628642e186310372029c4c48153127a06cc036800b002504a609482b700b6020c085859d1176002c1cc88b7014e0142041c1290216016c22282b70b2a152c09580830b3a23bc3298bf70942234c09688ea8107167402d82b7010611142ca854b021600144a08bf70942262c096c681005904ae02d888901061fba094c5d900b50416232805b8012167402d40f392ce0d744b540dd87a601ec4d08998810f0c1456c40739162040c434406d8b3a207a028c0730d3a01cc22287db00da215413d805110e212842d7802d10de04f40e9822d020a14cc32e406d8b3a06ec43140518b3a0144431402d805a253c036810b0172228c06e844507fa2564044890d07e60a54149885d014e2372016c08712b207a448680b9048e00b2043cb5901b901b62ce895c805b02244514007812e172a002c2b703b6021c0b281cb00da001c145802d000a03ca092c27504fe022a08ac187008e30ea019c2b7025600ca07dc0fb0a1e02ec08a411d8a2a2ba208cc4e7059d045e2128008822b014c4da41138212025c03141118b3a022a01ec009007a018a086cb3b09822cba080c1011066043c456410b8172091a059cabb166e02cc58940b1816202ec0578ae481632f3c0588ad482030424081886481db110c1e283f70c0d037e0768069054a032201ec0df01120392016c167007a00b418e818e80070dfc04f8c5b00060e8c239822481cf040404581b701cd0286004805f0179025e15c844d001202e42cb847b0a02152c3aa810d0142035c17480cd012e0bdc1ec810a821b0ba42ce847b0a96113415c85970a02002405c85a5020e033c00880db012e0bdc085c43d077e19942d48629022902f605e81b701c904060da81b900d103fe5ac801281730124232800900b616742d280b6813b002404e4081817220b404080ff0572040411482cb050620f4250883f045a1f52080c7d5010203fc344884b017220b417481bb050a1284423883d108a20fc13d853303a6041403e865c81ff210405c882d0102132c08540b981721f52022c441008902e605c884100a2040442340b9810211144d380ff107e211c5fb883b0172008c41e86530217167442540238126042401182430c5e0fb450341018102111407f884107fa1a242d781bb1086212c4228219107903fe0408445134e20fc151843f0212286c60b862f0b3a212c329883d008a06cc2a58055017100be01788f881f30b1444584e5117d03ce145847481e31674066401f85e601a2008c011003d0036008800c8013004400440138022004a077c0110db903b6008869481cf004446640e5802224a206fc01113290376008895a81b700444aa40d78022259206ac0111181034e008897a819f00444bf40cd8022265a065c0111171032600888b28187004440b40bf80221e6205ec011130502de008896c8153004449c40a380222532050c0111055027600888fe8117004447340818022212203fc01110d501ce008887280d3004448c40638022232202dc0111319015e0088986807f004448e40398022016c4c089830072195c01f4039802200e445a805b130210f44b782f7130611141fe897700c601a40cb864f0b4e015c1df40698022260c2808503176a246a031c011130611142a580630a02140c639891a80c700444c1805b1302018c1be865712f9018e008805b1302260c22283fd12ee25bc0cb864f0b4e00e445a843d05ee0eec02bc4a1016d00e60088983088e0ff44bb806312fa105402d898106fa00fc18b85d9123610f44b78503032e193425c8057022e21b4345803880c70044142898280b700444c1846500d200444c1844308c225bc1fe897700e625f4172881907ba018c02d8b8c80e700443f8898280e3047c0d740638022260c211842105d5016e290851d0a2a2f645ed8bdd093a061a02bc0c5062e12e41e5846d0102277a02ac2b708a9014e0d8832502ee05e4523404980c218aa020c4e7115900fe4b783d112f900e647484e712ed00be27284e311e1009e27284e311c100961488024804708ac13789b8802b176c06d81bc802316942d08011007200fc00a8bf700462f9c12b863b126a0ba444d820312560dbc02088008023078c01c803f089e2fdc10182e917ce095c31d8011005e10bc2c3853116da08f40248071144617042e28c17098e014c179802680a71f8c12788a080931f64417885b05ae219a01cc5a1002a00fc227803900160c3c48b88e50a06058c0da8815009221a408880cb040a22c2024c00b122e26c414a88b1005e267a01cc015007100fe00a80ef17ee00fc01180a0807f1684227801501de0ba4069843b17ce095c10180a301aa035c0178c7d05ae173c06f85c30b6a112c62d83f900fd00e640a80cf12e5)))) (q (q (ReplayFast.packedGroup 6 0x2e6c0068ba6808b2f6c5b58bed15022d345be404396e62f145de8b51170e29e40298b4c80832e745c9800d175100fe5c08b83001a2e1201ec38d00aa191a01dc0730212043c41a40338202139c040810f020600ca01ccc4909f900de213803a806b195c00040338082221a018c00b17c100ae08c8080804f009c01c402984e609c40404025806a0202010c02102060424433400b801600345f8401981fe000200ac019002a003c0058b9680471b1c00040218b4a22bc06a859d0d36230a00fc01f16562cd40068b1c803f007c008800b162d007e594800f163500765338a65001a298a00dc465000100665c78b99001a2e9200acb8d00222e22005c31300150046186800a801f0c1c005400d860a002a004c6530011001e00081eb0ab230cc076400587ba002a001c69b001100060008003048a0032001c003156a0ecc04b80a501de003c00285210239001656885111599000e00082290012169404b8245047e041c00280150006149428e800f002215a400c8bf717ce037c05e80e704ae15d42ce80c9015201a40e9827b00d6001c02184cf006e038a00cc009014a03bc00c8adf15c612940c3833715ae002c1f180868023003c00080090b4a08fc0028107012e006c05280ef0ada2b8c2a5801d0b3a004200ec0010012169411f8015020e091404b803900c6028c0898044803715642b64019814a03bc573400f82ba0002001c0010012169411f8015000a041c04b80190b3a0324049815d048a02a4006823f001e2b345f38449013e095c0378a9f00f201f403f80d307f210b40014019800200242d2823f002a041c12280970072018c05181130032008c0668bf701c900562d2800901b6167406b400f814a03bc56640058b4a0004122800d012e148428c8005001e00546198b9a802b091426b800d001204fc32380210b962c0a007c0050012003c0b8802b0002091400685210a32002c1868ba6801f006c28c851f0a420004122800d047e025c007801d17ce098412b800102aa005200dc2f50a32147c2908001048a003411f8097024e003c5f385590892095c13083c90002002411f8097048a003428c80590a3e1484266809f002a002c03a8ba30616326c0ce818a802b16940008245001a019c0c481110139003e05280ef159e2b242b5800b060e2b12002c5190a4200240008245001a08fc04b8bf7014a03bc5678005029e05942908001048a003428f823f012e2fdc07780a515920adc03081aa800b326c562800b07c60c1c56340018012169404b803d0b3a0324002808b09ca007c06d801b17ee07140678099000200540078521004a02945674025804a311a00ac01b001216940008097007a1674064801f01b62fdc0678099000a022c272840500160f8c17b80a515b5003e00583e305ee2fc456c81ff00c9000601e859d0b4a006c5fb80cf038a176c15b801f01b6025c0648a250aa2000429085150016315c17b811b17e601342698070800300242d2801b144a15442a58097007a1674064801f01b62fdc0678099000a022c27281c500b211042ed82b70546049405f8015004a047c27c83490066135402681371396173c2e885f50d3e186c2d3820f04a607440e981d503ae05f42e4826b0152003c146807f083e00c42bf80fd09320df400083c0804b134c254815f18aa0294074800a802b28942a88b7f07fe2ecc00a851109a62eba00dc5a5012e00f42ce80c9003e036c15180050116039c034801b07660954067401b8a02169401e859d000a022c034816301ce025c064801f01b60a8c2728125018e15d4004802b009e023412a846b0c0a033c2ea855900ba082400d401f8b4a00f400281250b3a022c04b80c9018e15d41598ab500be156c28080e700d20a940b1804f08d604ec06040058b4a00f42ce801f00d2025c0648bf7019e0014054805f01b60a8c012807f083e00a406140258b4a025c01e859d0192002400f806917ee033c06d8099000a02a40e5804301b200940618c13030e08b41d980a51586145456a401f8b4a00f42ce80970396065400f8043019200fc06d804f0a06011c1d980cf0236002a023c29103fa130c0f2403f8522080c55a855b194a07f40758145193e026a00fc5a5012e00f42ce80c9054a072c004807f083e030c2e5801f15fe00fc054804701b6024c55781ff014a085c0368be6808f0a2c1598ab50ab6012a01fc029045a033c10180da803f169404b85cb007a1674061807f019206540e5851d007e173c00f403f8502107c2e1869f01ea15fc05580a8807b015c04b800900c6169401c810700b603c404a803d038a0014070809d01ae02940dc8046807b00242d281070072025c0318113007e169400480bd020e00e4089803d00ad011e1178ac2807b072c00480e5012e018c01e899f008e058461d406d825e072c12f8261090e04cc08a405b8b4a002401c811317ee080c05e80d7045e016c0e58afe80b700242d28bf70072044c04b8063007f00fc04e40578012028c2d28039020e08c4089800d012e018c57f80a1017a035c5fb80931375014617b800a807f048c072403580f201ec46a402d85ca002e00585a5016e015c4b587f10016169405b805712d60ba445584a1005a25a401a8051007e25bc407844101ed015e00585a5016e1284085802d0b4a002c05c88ab0abe173c34f8057007e25bc01a80510502) (ReplayFast.packedGroup 4 0x326401b8c82801f2c0c05d8b968017002c011804f0002086c01e851d0a2a012a005c4c1000b008c0078017001630cc00f8005175d002e00b804f0002086c011800b0029007e00285151815005e007804f0002008c0268003002e2ec417f8b9900c20d5453a4017809e013417f80010006003c027821b0a2a2fcc00b8be2801f013c000821b0046007c270804d001e000e0278003030d007e00f85190025007e0118005004614842888bb2801f14842888bb3044e2e4c00782ff1739005e0068c00800b143428e851917610006239847100a60014000859704ae007c08b8016803f0014033802300a6165c130825704ce0084269804f09fa007a010c47105fd007e175800b0079001661980450c8e079c0278007006207a4269801f0032008401d8101000a00b45e94045809e0baa01dc051007500e60228038808f03e408480268083159c02a403d80821434023400b8a3a002a000c03d000100de01b800080ab03b40004053888a0002027c3770001013600182d4808b1a2c0004043816202ca018c69700010046008800d160e18845804013806200041bb815102ae30cc0338061004605740098043008e03ec02280bb009900c6619800b809e002c018801117a9013e5ed8bff001e2fb2026cb1f001a2cb2025cc0517ea00345f240479722)) (q (ReplayFast.packedGroup 3 0x2412280670002000c2f78c330b4a013c10d8023002601240ab8033004e00ac0fd84890052010404280dd005d003e005824500ce000400185ef0b4a013c10d8013009200cc056400d8016006461980050b4a0004001804f0436019c01180130092055c0c68033091200945478a91001a2a4a005c04f0016013417f80050002086c011801102ba003a008c005009e002c000821b009a0bfc0ae815102ae01840338039099a006428a8043002a320c0088017003a290c57a8afb15662c8200bc0bb016a2aa200acbef021a02ec5e34011979e00345df400f807e006400780150176004200ac023160a02bc05a8acb153a) (q (ReplayFast.packedGroup 1 0x24002800b0b4a0004001804f0436019c01180130092055c013802b008e03e4244802f0242170460b8a1b000e0212006c019001a003c04880050016) (ReplayFast.packedGroup 0 0xd80350062006400580010006019c006808f0bde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19587 : (runProg 6 (evenMask 217) (s19587,get4 s19587 0) p19587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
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
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h39 h56 h64 h68 h72 h80 h84 h103 h108 h120 h124 h127
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u72 (R u68 Z173 68) 72) 84)
  have u66 := (R u84 (R u72 (R u68 Z179 68) 72) 84)
  have u76 := (R u84 (R u72 (R u68 Z184 68) 72) 84)
  have u100 := (R u84 (R u72 (R u68 Z186 68) 72) 84)
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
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
  have good : Claims4 f s19587 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4980 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1360,Z6458,Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R Z7819 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3539⟩,⟨⟨Z491,Z5181,Z491,Z491⟩,⟨(R u29 Z1510 29),(R Z7153 u108 108),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2515 113),Z3773⟩,⟨⟨(R Z774 u80 80),Z5510,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z7424 u80 80),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z2787,Z4194⟩,⟨⟨Z1124,Z5741,Z1124,Z1124⟩,⟨(R u109 Z2115 109),Z7633,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3201,(R Z4514 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5024 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1409,(R Z6574 u108 108),Z1409,Z1409⟩,(R u109 Z2356 109),Z3581⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z5247,(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,⟨(R u29 Z1564 29),(R Z7250 u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2551 113),Z3875⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5554,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1924,(R Z7449 u80 80),Z1924,Z1924⟩,(R u64 (R u56 Z2858 56) 64),Z4235⟩,⟨⟨Z1160,Z6050,Z1160,Z1160⟩,⟨(R Z2183 u108 108),Z7661,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u64 (R u56 Z3284 56) 64),Z4546⟩⟩,⟨⟨⟨Z281,Z5091,Z281,Z281⟩,⟨(R u84 Z1450 84),(R Z6941 u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u45 (R u39 Z2397 39) 45),Z3671⟩,⟨⟨Z588,Z5293,Z588,Z588⟩,⟨(R u64 Z1624 64),(R Z7313 u108 108),(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u113 Z2604 113),(R Z4079 u76 76)⟩,⟨⟨(R u84 Z967 84),(R Z5615 u100 100),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1969,(R Z7484 u80 80),Z1969,Z1969⟩,(R u124 Z2987 124),Z4362⟩,⟨⟨(R u72 Z1230 72),Z6150,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2215,(R Z7698 u108 108),Z2215,Z2215⟩,Z3451,Z4655⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),Z5136,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨(R u93 Z1490 93),Z7029,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3718⟩,⟨⟨Z714,Z5455,Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7372,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2734,Z4136⟩,⟨⟨Z1042,Z5693,Z1042,Z1042⟩,⟨(R u39 Z2003 39),Z7541,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u127 Z3037 127),Z4435⟩,⟨⟨Z1304,(R Z6326 u80 80),Z1304,Z1304⟩,⟨(R Z2267 u60 60),Z7754,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3493,(R Z4919 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4991 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1376,Z6474,Z1376,Z1376⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7825 u108 108),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3546⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R Z5212 u100 100),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R u93 Z1530 93),Z7185,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2519 113),Z3799⟩,⟨⟨Z783,Z5519,Z783,Z783⟩,⟨Z1823,(R Z7429 u80 80),Z1823,Z1823⟩,(R (R Z2836 u103 103) u120 120),Z4208⟩,⟨⟨Z1142,(R Z5759 u100 100),Z1142,Z1142⟩,⟨Z2139,Z7643,Z2139,Z2139⟩,(R (R Z3208 u125 125) u128 128),Z4519⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5045 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1413,(R Z6602 u108 108),Z1413,Z1413⟩,(R u109 Z2360 109),Z3594⟩,⟨⟨Z566,Z5256,Z566,Z566⟩,⟨(R u93 Z1581 93),(R Z7274 u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2555 113),(R Z4050 u76 76)⟩,⟨⟨(R Z905 u20 20),Z5579,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1945,(R (R Z7454 u80 80) u108 108),Z1945,Z1945⟩,(R u113 Z2921 113),Z4316⟩,⟨⟨Z1190,Z6070,Z1190,Z1190⟩,⟨Z2187,(R Z7669 u108 108),Z2187,Z2187⟩,Z3335,(R Z4567 u100 100)⟩⟩,⟨⟨⟨Z293,Z5097,Z293,Z293⟩,⟨(R u29 Z1468 29),Z6951,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u127 (R u109 Z2420 109) 127),Z3679⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5305,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1653 u80 80),Z7335,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2615 113),(R Z4087 u76 76)⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),Z5636,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1975,Z7504,Z1975,Z1975⟩,Z2997,Z4380⟩,⟨⟨(R u84 Z1238 84),(R Z6235 u80 80),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2239 u108 108),(R Z7705 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3456,Z4675⟩⟩,⟨⟨⟨(R u72 (R u68 Z398 68) 72),Z5142,(R u72 (R u68 Z398 68) 72),(R u72 (R u68 Z398 68) 72)⟩,⟨(R u93 Z1496 93),(R Z7080 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2490 49),Z3724⟩,⟨⟨(R Z721 u80 80),Z5462,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1736,Z7384,Z1736,Z1736⟩,Z2754,Z4147⟩,⟨⟨(R u93 Z1077 93),(R Z5710 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z7546 u108 108),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u124 Z3082 124),Z4462⟩,⟨⟨Z1322,Z6362,Z1322,Z1322⟩,⟨(R u45 Z2299 45),(R Z7769 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3500,(R Z4932 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5003 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1389,Z6534,Z1389,Z1389⟩,(R u45 Z2332 45),Z3566⟩,⟨⟨Z512,Z5217,Z512,Z512⟩,⟨(R u93 Z1534 93),(R Z7193 u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2524 49),Z3854⟩,⟨⟨Z790,(R Z5532 u100 100),Z790,Z790⟩,⟨Z1830,(R (R Z7437 u80 80) u108 108),Z1830,Z1830⟩,(R u64 (R u56 Z2845 56) 64),(R Z4215 u100 100)⟩,⟨⟨Z1146,Z5802,Z1146,Z1146⟩,⟨Z2152,Z7647,Z2152,Z2152⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z4528⟩⟩,⟨⟨⟨Z255,(R Z5063 u100 100),Z255,Z255⟩,⟨Z1425,Z6654,Z1425,Z1425⟩,(R u109 Z2364 109),Z3615⟩,⟨⟨Z572,Z5262,Z572,Z572⟩,⟨(R u93 Z1591 93),(R Z7296 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2575,(R Z4055 u76 76)⟩,⟨⟨(R u84 Z922 84),Z5596,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1949,(R Z7459 u80 80),Z1949,Z1949⟩,Z2946,(R Z4330 u100 100)⟩,⟨⟨Z1201,Z6086,Z1201,Z1201⟩,⟨Z2198,Z7674,Z2198,Z2198⟩,Z3375,Z4595⟩⟩,⟨⟨⟨(R Z321 u8 8),Z5113,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1476 29),(R Z6975 u108 108),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u64 Z2447 64),Z3684⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5432,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1658 u80 80) u128 128),Z7339,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u124 (R u84 Z2663 84) 124),(R Z4100 u76 76)⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z5654,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u39 Z1987 39),Z7517,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u127 (R u124 Z3026 124) 127),Z4388⟩,⟨⟨Z1254,(R Z6306 u80 80),Z1254,Z1254⟩,⟨Z2244,Z7725,Z2244,Z2244⟩,Z3463,Z4703⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5151 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1502 29),(R Z7100 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2506 113),Z3737⟩,⟨⟨Z745,Z5474,Z745,Z745⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z7404 u80 80) u108 108),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,Z2777,Z4155⟩,⟨⟨Z1095,Z5718,Z1095,Z1095⟩,⟨(R u56 Z2042 56),(R Z7581 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u124 (R Z3102 u108 108) 124),Z4472⟩,⟨⟨Z1343,Z6382,Z1343,Z1343⟩,⟨(R u45 Z2307 45),Z7782,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3506,(R Z4957 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z5010 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1402,Z6550,Z1402,Z1402⟩,(R u45 Z2336 45),Z3574⟩,⟨⟨Z531,Z5230,Z531,Z531⟩,⟨Z1553,(R Z7200 u80 80),Z1553,Z1553⟩,(R u49 Z2531 49),Z3861⟩,⟨⟨(R Z803 u8 8),Z5537,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u109 Z1905 109),(R Z7445 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u64 (R u56 Z2851 56) 64),Z4227⟩,⟨⟨Z1151,Z5935,Z1151,Z1151⟩,⟨Z2160,Z7654,Z2160,Z2160⟩,(R u127 (R Z3263 u125 125) 127),Z4533⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5071,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u124 Z1443 124),(R Z6925 u108 108),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u45 (R u39 Z2384 39) 45),Z3639⟩,⟨⟨Z581,(R Z5272 u100 100),Z581,Z581⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z7302 u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2589 49),(R Z4070 u76 76)⟩,⟨⟨Z953,Z5603,Z953,Z953⟩,⟨Z1963,(R (R Z7472 u80 80) u108 108),Z1963,Z1963⟩,(R u124 Z2976 124),Z4346⟩,⟨⟨(R u56 Z1216 56),Z6122,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2210,(R Z7690 u108 108),Z2210,Z2210⟩,Z3427,Z4614⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u103 103),Z5125,(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨(R u93 Z1485 93),(R Z7016 u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u64 Z2455 64),Z3710⟩,⟨⟨Z693,Z5441,Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7364,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2714 113),Z4122⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),(R Z5663 u100 100),(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨(R u39 Z1999 39),Z7531,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u127 (R u124 Z3031 124) 127),Z4422⟩,⟨⟨(R u93 Z1281 93),(R Z6315 u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2251,(R Z7748 u108 108),Z2251,Z2251⟩,Z3470,(R Z4910 u76 76)⟩⟩,⟨⟨⟨Z471,Z5160,Z471,Z471⟩,⟨(R u29 Z1506 29),Z7123,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2511 113),Z3758⟩,⟨⟨Z750,Z5492,Z750,Z750⟩,⟨(R u39 Z1782 39),(R (R Z7416 u80 80) u108 108),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R Z2782 u120 120),Z4170⟩,⟨⟨Z1111,Z5732,Z1111,Z1111⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z7605 u108 108),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,(R u45 (R u29 Z3125 29) 45),Z4494⟩,⟨⟨Z1356,Z6430,Z1356,Z1356⟩,⟨(R u109 Z2315 109),(R Z7797 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3531,(R Z4968 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4981 u76 76) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1368,Z6462,Z1368,Z1368⟩,⟨(R u109 Z2322 109),(R Z7821 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3540⟩,⟨⟨Z492,Z5185,Z492,Z492⟩,⟨(R u93 Z1527 93),(R Z7154 u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2516 113),Z3793⟩,⟨⟨Z778,Z5514,Z778,Z778⟩,⟨Z1819,(R Z7425 u80 80),Z1819,Z1819⟩,(R u56 (R u39 Z2797 39) 56),Z4196⟩,⟨⟨Z1131,Z5745,Z1131,Z1131⟩,⟨(R u109 Z2121 109),Z7634,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3205 u125 125) u128 128),(R Z4515 u100 100)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5027 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1410,Z6578,Z1410,Z1410⟩,(R u109 Z2357 109),Z3582⟩,⟨⟨(R (R Z562 u67 67) u76 76),(R Z5248 u100 100),(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R u29 Z1565 29),(R Z7265 u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2552 113),Z3876⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5567,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1931,(R Z7450 u80 80),Z1931,Z1931⟩,(R u56 Z2859 56),Z4246⟩,⟨⟨Z1167,Z6054,Z1167,Z1167⟩,⟨(R Z2184 u108 108),Z7662,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3325,Z4547⟩⟩,⟨⟨⟨(R u72 Z287 72),Z5093,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u124 Z1452 124),(R Z6942 u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2409 109),Z3672⟩,⟨⟨Z618,Z5296,Z618,Z618⟩,⟨(R u64 Z1625 64),Z7332,(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R u113 Z2612 113),(R Z4080 u76 76)⟩,⟨⟨(R u84 Z969 84),Z5620,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1972,Z7493,Z1972,Z1972⟩,(R u124 Z2988 124),Z4363⟩,⟨⟨(R u84 Z1232 84),Z6154,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2235,Z7699,Z2235,Z2235⟩,Z3452,Z4666⟩⟩,⟨⟨⟨(R u72 Z389 72),(R Z5138 u100 100),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u93 Z1491 93),(R Z7072 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2485 u80 80) u128 128),Z3719⟩,⟨⟨(R Z718 u80 80),Z5457,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1712,(R Z7377 u108 108),Z1712,Z1712⟩,(R u56 Z2748 56),Z4139⟩,⟨⟨(R u29 Z1044 29),Z5696,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2030,Z7542,Z2030,Z2030⟩,(R u127 Z3042 127),Z4447⟩,⟨⟨Z1307,(R Z6330 u80 80),Z1307,Z1307⟩,⟨(R Z2268 u60 60),Z7755,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3495,(R Z4926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4997 u76 76),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1381,Z6478,Z1381,Z1381⟩,⟨Z2329,Z7833,Z2329,Z2329⟩,Z3547⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z5213,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨(R u93 Z1531 93),(R Z7189 u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2521 113),Z3823⟩,⟨⟨Z784,Z5521,Z784,Z784⟩,⟨Z1824,(R Z7432 u80 80),Z1824,Z1824⟩,(R u56 Z2841 56),Z4210⟩,⟨⟨Z1143,(R Z5777 u100 100),Z1143,Z1143⟩,⟨Z2146,Z7644,Z2146,Z2146⟩,(R Z3209 u125 125),Z4520⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5049 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1414,Z6606,Z1414,Z1414⟩,(R u109 Z2361 109),Z3595⟩,⟨⟨Z568,(R Z5258 u100 100),Z568,Z568⟩,⟨(R u93 Z1582 93),Z7285,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2556 113),(R Z4051 u76 76)⟩,⟨⟨(R Z906 u20 20),Z5587,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1946,(R Z7455 u80 80),Z1946,Z1946⟩,(R u113 Z2928 113),Z4326⟩,⟨⟨Z1195,(R Z6074 u108 108),Z1195,Z1195⟩,⟨(R Z2188 u108 108),(R Z7670 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3337,(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5100,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u29 Z1472 29),(R Z6952 u108 108),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u109 Z2421 109),Z3680⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5421 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z7336 u108 108),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u113 Z2617 113),(R Z4088 u76 76)⟩,⟨⟨(R u84 Z1019 84),Z5641,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1976,(R Z7505 u108 108),Z1976,Z1976⟩,Z2999,(R Z4382 u100 100)⟩,⟨⟨(R u84 (R u72 Z1239 72) 84),(R Z6294 u80 80),(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R Z2240 u108 108),(R Z7712 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3458,Z4686⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5143,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7087,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2492 49),Z3725⟩,⟨⟨Z722,(R Z5467 u100 100),Z722,Z722⟩,⟨(R Z1759 u100 100),Z7390,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2768,Z4148⟩,⟨⟨(R u93 Z1082 93),(R Z5711 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2035 39),(R Z7547 u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z3093 124),Z4463⟩,⟨⟨Z1323,Z6366,Z1323,Z1323⟩,⟨(R u45 Z2300 45),(R Z7776 u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3501,(R Z4935 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5005 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1390,Z6538,Z1390,Z1390⟩,(R u45 Z2333 45),Z3569⟩,⟨⟨Z518,Z5220,Z518,Z518⟩,⟨(R u93 Z1535 93),(R (R Z7195 u80 80) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2525 49),Z3855⟩,⟨⟨Z793,Z5533,Z793,Z793⟩,⟨Z1832,(R Z7440 u80 80),Z1832,Z1832⟩,(R u56 Z2847 56),(R Z4216 u100 100)⟩,⟨⟨Z1147,Z5805,Z1147,Z1147⟩,⟨Z2157,Z7648,Z2157,Z2157⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4530⟩⟩,⟨⟨⟨Z264,Z5064,Z264,Z264⟩,⟨(R Z1434 u20 20),Z6658,(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u109 Z2365 109),Z3616⟩,⟨⟨Z575,Z5263,Z575,Z575⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z7298 u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2578 49),(R Z4056 u76 76)⟩,⟨⟨Z927,Z5599,Z927,Z927⟩,⟨Z1950,(R Z7466 u80 80),Z1950,Z1950⟩,Z2965,(R Z4332 u100 100)⟩,⟨⟨Z1203,(R Z6110 u80 80),Z1203,Z1203⟩,⟨Z2199,Z7678,Z2199,Z2199⟩,Z3378,Z4599⟩⟩,⟨⟨⟨(R u72 Z328 72),Z5116,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1477 29),(R Z6985 u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u64 Z2452 64),Z3688⟩,⟨⟨Z671,(R Z5433 u100 100),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7348,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u124 (R u84 Z2669 84) 124),(R Z4103 u76 76)⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),Z5657,(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R u39 Z1990 39),Z7522,(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u124 Z3028 124),Z4403⟩,⟨⟨(R u29 Z1255 29),(R Z6310 u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2246,(R Z7734 u108 108),Z2246,Z2246⟩,Z3464,(R Z4904 u76 76)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z5152 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1503 29),(R Z7111 u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2507 113),Z3738⟩,⟨⟨Z746,Z5475,Z746,Z746⟩,⟨(R Z1763 u66 66),(R Z7406 u80 80),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2778,Z4156⟩,⟨⟨Z1101,Z5719,Z1101,Z1101⟩,⟨(R u56 Z2044 56),Z7583,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z4476 u100 100)⟩,⟨⟨Z1349,Z6402,Z1349,Z1349⟩,⟨(R u45 Z2312 45),Z7783,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3527,(R Z4961 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z5014 u76 76) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1403,Z6554,Z1403,Z1403⟩,(R u45 Z2337 45),Z3575⟩,⟨⟨Z536,Z5236,Z536,Z536⟩,⟨(R u29 Z1554 29),Z7207,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2532 49),Z3866⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5540,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1906 109),(R (R Z7446 u80 80) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2853 56),Z4231⟩,⟨⟨Z1154,Z6030,Z1154,Z1154⟩,⟨Z2161,Z7655,Z2161,Z2161⟩,(R u64 (R u56 Z3278 56) 64),Z4534⟩⟩,⟨⟨⟨(R u72 Z275 72),Z5088,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u84 Z1444 84),(R Z6932 u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u45 Z2386 45),Z3641⟩,⟨⟨Z584,(R Z5275 u100 100),Z584,Z584⟩,⟨Z1606,(R Z7303 u80 80),Z1606,Z1606⟩,(R u49 Z2590 49),(R Z4074 u76 76)⟩,⟨⟨Z954,Z5606,Z954,Z954⟩,⟨Z1964,(R Z7475 u80 80),Z1964,Z1964⟩,(R u124 Z2983 124),Z4347⟩,⟨⟨(R (R Z1222 u8 8) u20 20),Z6130,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2211,Z7691,Z2211,Z2211⟩,Z3432,Z4615⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z5127,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u93 Z1486 93),(R Z7017 u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2457,Z3712⟩,⟨⟨Z694,Z5443,Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7365,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2719 113),Z4123⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),(R Z5667 u100 100),(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R u39 Z2000 39),(R Z7532 u108 108),(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u127 (R u124 Z3032 124) 127),Z4426⟩,⟨⟨(R u93 Z1286 93),(R Z6318 u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2255,(R Z7749 u108 108),Z2255,Z2255⟩,Z3488,(R (R Z4911 u76 76) u100 100)⟩⟩,⟨⟨⟨Z472,Z5163,Z472,Z472⟩,⟨(R u29 Z1507 29),(R Z7130 u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2512 113),Z3759⟩,⟨⟨(R Z771 u80 80),Z5494,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u39 Z1783 39),(R Z7419 u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R Z2783 u120 120),Z4171⟩,⟨⟨Z1114,Z5733,Z1114,Z1114⟩,⟨Z2083,(R Z7612 u108 108),Z2083,Z2083⟩,Z3158,Z4495⟩,⟨⟨Z1357,Z6434,Z1357,Z1357⟩,⟨(R u109 Z2317 109),(R Z7798 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3534,(R (R Z4969 u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z4986 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1369,(R Z6466 u108 108),Z1369,Z1369⟩,⟨(R u109 Z2324 109),(R Z7823 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3542⟩,⟨⟨Z504,Z5209,Z504,Z504⟩,⟨(R u93 Z1528 93),Z7165,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2517 113),Z3794⟩,⟨⟨Z780,Z5515,Z780,Z780⟩,⟨Z1820,(R (R Z7427 u80 80) u108 108),Z1820,Z1820⟩,(R u127 Z2828 127),Z4200⟩,⟨⟨Z1135,(R Z5754 u100 100),Z1135,Z1135⟩,⟨(R u109 Z2122 109),(R Z7636 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3206 u125 125) u128 128),(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5037 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1411,Z6582,Z1411,Z1411⟩,(R u109 Z2358 109),Z3589⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z5249,(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨(R u29 Z1567 29),(R Z7272 u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2553 113),Z3877⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5572,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1937,(R Z7451 u80 80),Z1937,Z1937⟩,(R u64 (R u56 Z2860 56) 64),Z4247⟩,⟨⟨Z1169,Z6062,Z1169,Z1169⟩,⟨(R Z2185 u108 108),(R Z7667 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3328,Z4548⟩⟩,⟨⟨⟨(R u72 Z288 72),Z5095,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z6944 u80 80),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u127 (R u109 Z2411 109) 127),Z3674⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5298,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u64 Z1626 64),Z7333,(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u113 Z2613 113),(R (R Z4083 u76 76) u100 100)⟩,⟨⟨(R u84 Z971 84),Z5623,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1973,(R Z7494 u108 108),Z1973,Z1973⟩,Z2990,Z4378⟩,⟨⟨(R u84 (R u72 Z1233 72) 84),(R Z6175 u80 80),(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R Z2236 u108 108),Z7700,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3454,Z4667⟩⟩,⟨⟨⟨(R u72 (R u68 Z391 68) 72),Z5139,(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨(R u93 Z1493 93),(R Z7073 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R (R Z2486 u80 80) u108 108) u128 128),Z3721⟩,⟨⟨(R Z719 u80 80),Z5458,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1723,(R Z7379 u108 108),Z1723,Z1723⟩,(R u56 Z2749 56),Z4143⟩,⟨⟨(R u93 Z1070 93),Z5700,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2031 39),Z7543,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u127 Z3044 127),Z4450⟩,⟨⟨Z1316,Z6350,Z1316,Z1316⟩,⟨(R u45 Z2297 45),Z7759,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3496,(R (R Z4927 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5000 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1383,Z6486,Z1383,Z1383⟩,⟨(R u45 Z2330 45),Z7835,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3563⟩,⟨⟨(R Z510 u66 66),Z5215,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u93 Z1532 93),(R Z7191 u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2522,Z3830⟩,⟨⟨Z787,(R Z5522 u100 100),Z787,Z787⟩,⟨Z1826,(R Z7434 u80 80),Z1826,Z1826⟩,(R u64 (R u56 Z2842 56) 64),Z4211⟩,⟨⟨Z1144,(R Z5781 u100 100),Z1144,Z1144⟩,⟨Z2150,(R Z7645 u108 108),Z2150,Z2150⟩,(R u127 Z3254 127),Z4526⟩⟩,⟨⟨⟨Z244,Z5058,Z244,Z244⟩,⟨Z1416,Z6610,Z1416,Z1416⟩,(R u109 Z2362 109),Z3613⟩,⟨⟨Z569,Z5259,Z569,Z569⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z7293 u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2557 113),(R Z4052 u76 76)⟩,⟨⟨(R Z907 u20 20),Z5589,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1947,(R Z7456 u80 80),Z1947,Z1947⟩,(R u113 Z2934 113),Z4327⟩,⟨⟨Z1196,Z6078,Z1196,Z1196⟩,⟨Z2189,(R Z7671 u108 108),Z2189,Z2189⟩,Z3339,(R Z4583 u100 100)⟩⟩,⟨⟨⟨Z300,Z5104,Z300,Z300⟩,⟨(R u29 Z1474 29),(R Z6964 u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u127 (R u109 Z2424 109) 127),Z3682⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5426,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1656 u80 80) u128 128),Z7337,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2628,(R Z4095 u76 76)⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),Z5645,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R u39 Z1983 39),Z7514,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R (R Z3020 u60 60) u63 63),(R Z4384 u100 100)⟩,⟨⟨(R u72 Z1241 72),(R Z6298 u80 80),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2241,(R Z7713 u108 108),Z2241,Z2241⟩,Z3460,Z4687⟩⟩,⟨⟨⟨Z429,Z5146,Z429,Z429⟩,⟨Z1500,(R Z7088 u108 108),Z1500,Z1500⟩,(R u49 Z2493 49),Z3733⟩,⟨⟨Z724,(R Z5468 u100 100),Z724,Z724⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z7399 u80 80),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,Z2769,(R Z4151 u100 100)⟩,⟨⟨(R u93 Z1083 93),(R Z5712 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z7559,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128),Z4470⟩,⟨⟨Z1328,Z6370,Z1328,Z1328⟩,⟨(R u45 Z2304 45),(R Z7777 u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3503,(R Z4955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5006 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1393,(R Z6542 u108 108),Z1393,Z1393⟩,(R u45 Z2334 45),Z3570⟩,⟨⟨Z519,Z5222,Z519,Z519⟩,⟨(R u93 Z1536 93),(R Z7196 u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2526 49),Z3856⟩,⟨⟨Z796,Z5535,Z796,Z796⟩,⟨Z1835,(R Z7442 u80 80),Z1835,Z1835⟩,(R u64 (R u56 Z2849 56) 64),Z4219⟩,⟨⟨Z1148,Z5809,Z1148,Z1148⟩,⟨Z2158,Z7652,Z2158,Z2158⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4531⟩⟩,⟨⟨⟨Z267,Z5067,Z267,Z267⟩,⟨(R (R Z1438 u20 20) u60 60),Z6674,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,Z2382,Z3620⟩,⟨⟨Z577,Z5266,Z577,Z577⟩,⟨(R u93 Z1593 93),(R (R Z7300 u80 80) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2579 49),(R Z4062 u76 76)⟩,⟨⟨(R Z934 u66 66),Z5601,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1956,(R (R Z7468 u80 80) u108 108),Z1956,Z1956⟩,(R Z2970 u60 60),Z4334⟩,⟨⟨(R u56 Z1205 56),Z6114,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2203,Z7680,Z2203,Z2203⟩,Z3385,Z4602⟩⟩,⟨⟨⟨(R u72 Z329 72),(R Z5117 u100 100),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1483 29),Z6987,(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2453,Z3707⟩,⟨⟨Z682,Z5436,Z682,Z682⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7349,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2681,(R Z4114 u76 76)⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z5658,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u39 Z1996 39),Z7523,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3029 124),Z4404⟩,⟨⟨(R u29 Z1266 29),(R Z6311 u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2247,Z7736,Z2247,Z2247⟩,Z3465,(R Z4906 u76 76)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z5155 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),Z7112,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2509 113),Z3741⟩,⟨⟨Z747,Z5476,Z747,Z747⟩,⟨Z1765,(R Z7407 u80 80),Z1765,Z1765⟩,Z2780,Z4163⟩,⟨⟨Z1107,Z5720,Z1107,Z1107⟩,⟨(R u56 Z2047 56),(R Z7590 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u45 (R u29 Z3115 29) 45),Z4479⟩,⟨⟨Z1354,Z6410,Z1354,Z1354⟩,⟨(R u109 Z2313 109),Z7787,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3528,(R Z4964 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z5016 u76 76) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1406,Z6570,Z1406,Z1406⟩,(R u45 Z2338 45),Z3577⟩,⟨⟨Z557,Z5242,Z557,Z557⟩,⟨(R u29 Z1555 29),(R Z7231 u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2549 113),Z3868⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5546 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1917 109),(R Z7447 u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u64 (R u56 Z2855 56) 64),Z4232⟩,⟨⟨Z1155,(R Z6042 u80 80),Z1155,Z1155⟩,⟨Z2162,Z7656,Z2162,Z2162⟩,(R u64 (R u56 Z3279 56) 64),Z4535⟩⟩,⟨⟨⟨(R u72 Z276 72),Z5089,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u124 Z1446 124),(R Z6934 u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u45 (R u39 Z2393 39) 45),Z3642⟩,⟨⟨(R Z586 u4 4),Z5280,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u64 Z1616 64),(R Z7305 u80 80),(R u64 Z1616 64),(R u64 Z1616 64)⟩,(R u49 Z2591 49),(R Z4075 u76 76)⟩,⟨⟨(R Z959 u20 20),(R Z5608 u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1966,(R Z7477 u80 80),Z1966,Z1966⟩,(R u124 Z2984 124),Z4350⟩,⟨⟨(R u84 Z1228 84),Z6134,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2212,Z7692,Z2212,Z2212⟩,Z3434,Z4651⟩⟩,⟨⟨⟨(R u72 Z382 72),(R Z5128 u100 100),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1487 93),(R Z7018 u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2482 u108 108) u128 128),Z3715⟩,⟨⟨Z695,(R Z5444 u100 100),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7370 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2720 113),Z4130⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R Z5670 u100 100),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u39 Z2001 39),(R Z7539 u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3033 124),Z4428⟩,⟨⟨(R u93 Z1287 93),(R (R Z6321 u80 80) u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2257,(R Z7750 u108 108),Z2257,Z2257⟩,Z3489,(R Z4912 u76 76)⟩⟩,⟨⟨⟨Z475,Z5173,Z475,Z475⟩,⟨(R u29 Z1508 29),(R Z7138 u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2513 113),Z3760⟩,⟨⟨(R Z772 u80 80),Z5497,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1789,(R Z7421 u80 80),Z1789,Z1789⟩,(R Z2784 u120 120),Z4182⟩,⟨⟨Z1117,Z5736,Z1117,Z1117⟩,⟨(R u45 Z2084 45),(R Z7613 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u64 Z3169 64),Z4506⟩,⟨⟨Z1358,Z6450,Z1358,Z1358⟩,⟨(R u109 Z2318 109),Z7810,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3536,(R Z4974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z4989 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1370,Z6470,Z1370,Z1370⟩,⟨(R u109 Z2326 109),(R Z7824 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3543⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z5211,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R u93 Z1529 93),(R Z7173 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2518 113),Z3797⟩,⟨⟨Z781,Z5516,Z781,Z781⟩,⟨Z1821,(R Z7428 u80 80),Z1821,Z1821⟩,(R u127 Z2831 127),Z4202⟩,⟨⟨Z1137,(R Z5756 u100 100),Z1137,Z1137⟩,⟨Z2136,Z7638,Z2136,Z2136⟩,(R (R Z3207 u125 125) u128 128),Z4518⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5042 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1412,Z6586,Z1412,Z1412⟩,(R u109 Z2359 109),Z3591⟩,⟨⟨(R Z564 u67 67),Z5253,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u93 Z1580 93),(R Z7273 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2554 113),Z3881⟩,⟨⟨Z883,Z5575,Z883,Z883⟩,⟨Z1943,(R Z7453 u80 80),Z1943,Z1943⟩,(R u49 Z2895 49),Z4314⟩,⟨⟨Z1172,Z6066,Z1172,Z1172⟩,⟨(R Z2186 u108 108),(R Z7668 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3333,(R Z4556 u100 100)⟩⟩,⟨⟨⟨(R u72 Z289 72),Z5096,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6948,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u109 Z2412 109),Z3675⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5301,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1627,Z7334,Z1627,Z1627⟩,(R u113 Z2614 113),(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R Z988 u67 67),Z5633,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1974,Z7501,Z1974,Z1974⟩,Z2991,Z4379⟩,⟨⟨(R u72 Z1235 72),Z6186,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2238 u108 108),Z7701,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3455,Z4674⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),Z5141,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨(R u93 Z1494 93),(R (R Z7075 u80 80) u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3722⟩,⟨⟨(R Z720 u80 80),Z5459,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1735,Z7383,Z1735,Z1735⟩,(R u56 Z2750 56),Z4146⟩,⟨⟨(R u93 Z1076 93),(R Z5708 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2032 39),Z7544,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3080 124),Z4451⟩,⟨⟨Z1321,Z6354,Z1321,Z1321⟩,⟨(R u45 Z2298 45),Z7761,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3498,(R Z4928 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5002 u76 76) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1386,Z6494,Z1386,Z1386⟩,⟨(R u45 Z2331 45),Z7844,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3564⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z5216,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨(R u93 Z1533 93),(R Z7192 u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2523 49),Z3847⟩,⟨⟨Z789,Z5527,Z789,Z789⟩,⟨Z1829,(R Z7435 u80 80),Z1829,Z1829⟩,(R u56 Z2844 56),Z4212⟩,⟨⟨Z1145,Z5797,Z1145,Z1145⟩,⟨Z2151,Z7646,Z2151,Z2151⟩,(R u127 Z3255 127),Z4527⟩⟩,⟨⟨⟨Z247,Z5062,Z247,Z247⟩,⟨Z1419,(R Z6630 u108 108),Z1419,Z1419⟩,(R u109 Z2363 109),Z3614⟩,⟨⟨Z571,Z5261,Z571,Z571⟩,⟨(R u93 Z1590 93),(R Z7295 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2558 113),(R Z4054 u76 76)⟩,⟨⟨(R u84 Z920 84),Z5593,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1948,(R Z7457 u80 80),Z1948,Z1948⟩,(R Z2942 u125 125),Z4328⟩,⟨⟨Z1198,Z6082,Z1198,Z1198⟩,⟨Z2197,Z7673,Z2197,Z2197⟩,Z3372,(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u39 Z320 39),Z5110,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1475 29),Z6971,(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2435,Z3683⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5429,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1657 u80 80) u128 128),Z7338,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R (R Z2652 u20 20) u60 60),(R Z4099 u76 76)⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R Z5653 u100 100),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u39 Z1984 39),(R Z7515 u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z3023 u60 60),Z4387⟩,⟨⟨(R u84 (R u72 Z1244 72) 84),(R Z6302 u80 80),(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨Z2243,(R Z7714 u108 108),Z2243,Z2243⟩,Z3462,Z4702⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5150 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),Z7091,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2505 49),Z3735⟩,⟨⟨Z729,(R Z5471 u100 100),Z729,Z729⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z7403 u80 80),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,Z2770,(R Z4152 u100 100)⟩,⟨⟨Z1091,(R Z5715 u100 100),Z1091,Z1091⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z7571 u108 108),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R (R u124 Z3100 124) u128 128),Z4471⟩,⟨⟨Z1330,(R Z6374 u108 108),Z1330,Z1330⟩,⟨(R u45 Z2306 45),(R Z7778 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3505,(R (R Z4956 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5007 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1396,Z6546,Z1396,Z1396⟩,(R u45 Z2335 45),Z3572⟩,⟨⟨Z522,Z5224,Z522,Z522⟩,⟨Z1552,(R Z7199 u80 80),Z1552,Z1552⟩,(R u49 Z2529 49),Z3857⟩,⟨⟨(R Z802 u8 8),Z5536,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7444 u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u56 Z2850 56),Z4220⟩,⟨⟨Z1149,Z5855,Z1149,Z1149⟩,⟨Z2159,(R Z7653 u108 108),Z2159,Z2159⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4532⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5068,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1441 84),(R Z6894 u108 108),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2383 45),Z3633⟩,⟨⟨Z578,(R Z5268 u100 100),Z578,Z578⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z7301 u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2588 49),(R Z4064 u76 76)⟩,⟨⟨Z936,Z5602,Z936,Z936⟩,⟨Z1962,(R (R Z7470 u80 80) u108 108),Z1962,Z1962⟩,(R u124 Z2973 124),Z4336⟩,⟨⟨(R u56 Z1210 56),Z6118,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2209,Z7688,Z2209,Z2209⟩,Z3405,Z4603⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5122,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1484 93),(R Z7002 u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u64 Z2454 64),Z3708⟩,⟨⟨Z692,Z5438,Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7356,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2708 113),(R Z4115 u76 76)⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z5661,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R u39 Z1998 39),(R Z7524 u108 108),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u127 (R u124 Z3030 124) 127),Z4415⟩,⟨⟨(R u29 Z1267 29),(R Z6314 u80 80),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2249,(R Z7741 u108 108),Z2249,Z2249⟩,Z3467,(R Z4908 u76 76)⟩⟩,⟨⟨⟨Z459,Z5158,Z459,Z459⟩,⟨(R u29 Z1505 29),(R Z7121 u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2510 113),Z3756⟩,⟨⟨Z748,Z5489,Z748,Z748⟩,⟨(R u39 Z1770 39),(R Z7409 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R Z2781 u120 120),Z4167⟩,⟨⟨Z1108,Z5723,Z1108,Z1108⟩,⟨(R u72 Z2071 72),(R Z7598 u108 108),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u45 (R u29 Z3124 29) 45),Z4492⟩,⟨⟨Z1355,Z6426,Z1355,Z1355⟩,⟨(R u109 Z2314 109),Z7789,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3530,(R Z4966 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z5019 u76 76) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1408,(R Z6573 u108 108),Z1408,Z1408⟩,(R u45 Z2339 45),Z3579⟩,⟨⟨(R (R Z559 u67 67) u76 76),Z5245,(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨(R u29 Z1556 29),Z7232,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2550 113),Z3874⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5549 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1920 u103 103),(R Z7448 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u64 (R u56 Z2857 56) 64),Z4234⟩,⟨⟨Z1158,Z6046,Z1158,Z1158⟩,⟨Z2182,(R Z7660 u108 108),Z2182,Z2182⟩,(R u64 Z3280 64),Z4536⟩⟩,⟨⟨⟨(R u72 Z277 72),Z5090,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z6939 u80 80) u108 108),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u45 Z2395 45),Z3649⟩,⟨⟨(R Z587 u4 4),Z5283,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1623,Z7312,Z1623,Z1623⟩,(R u113 Z2602 113),(R Z4078 u76 76)⟩,⟨⟨(R Z960 u20 20),(R Z5610 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1967,(R Z7481 u80 80),Z1967,Z1967⟩,(R u124 Z2985 124),Z4351⟩,⟨⟨Z1229,Z6146,Z1229,Z1229⟩,⟨Z2214,Z7693,Z2214,Z2214⟩,Z3439,Z4654⟩⟩,⟨⟨⟨(R u72 (R u68 Z385 68) 72),Z5133,(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨(R u93 Z1489 93),(R Z7020 u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2483 u80 80) u108 108),Z3716⟩,⟨⟨Z696,Z5449,Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7371,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2731 u125 125),Z4132⟩,⟨⟨(R u84 Z1037 84),Z5675,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u39 Z2002 39),Z7540,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 Z3034 124),(R Z4432 u100 100)⟩,⟨⟨(R u93 Z1292 93),(R (R Z6323 u80 80) u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2260,(R Z7751 u108 108),Z2260,Z2260⟩,Z3491,(R Z4916 u76 76)⟩⟩,⟨⟨⟨Z478,Z5178,Z478,Z478⟩,⟨(R u29 Z1509 29),(R Z7152 u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2514 113),Z3763⟩,⟨⟨(R Z773 u80 80),Z5501,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z7423 u80 80),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R Z2786 u120 120),Z4183⟩,⟨⟨Z1119,Z5738,Z1119,Z1119⟩,⟨(R u109 Z2110 109),Z7625,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3183,Z4507⟩,⟨⟨Z1359,Z6454,Z1359,Z1359⟩,⟨(R u109 Z2319 109),(R Z7818 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3538,(R Z4977 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19587 ok19587)
