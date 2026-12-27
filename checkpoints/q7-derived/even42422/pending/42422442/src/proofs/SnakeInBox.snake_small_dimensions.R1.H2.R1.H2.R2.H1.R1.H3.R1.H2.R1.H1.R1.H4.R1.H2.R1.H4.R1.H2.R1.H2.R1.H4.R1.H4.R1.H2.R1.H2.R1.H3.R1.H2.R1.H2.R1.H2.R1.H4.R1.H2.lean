import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s32102 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 112155286831120) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 1135023662652194900) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 8560226090190170095654) (lf 16040943787) (lf 16040943787))) (node (node (lf 9740205138888510980100) (lf 13086752784) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864357) (lf 9298059825442386935848) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396644407632368042000) (lf 16846340214) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577880275) (lf 140749837107256) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645083369476) (lf 98960341893155) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416639145) (lf 7527082325669036064814) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 7231952413996934955016) (lf 5973385289) (lf 5973385289)) (lf 2056427)) (node (node (lf 99517413531813) (lf 1144030866671910996) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 1135006070466150452) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 114359142055956) (lf 1925315) (lf 1925315)) (lf 3440925))) (node (node (node (lf 1597579) (lf 3309923) (lf 1597579) (lf 1597579)) (node (lf 11068316684945203691532) (lf 1144026463994478608) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13758980235) (lf 1130537656016338952) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 17181376568) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 909820592747806859) (lf 6442999824) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025301) (lf 6715398563727063498796) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 1130534361507938372) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664461493) (lf 936857580050448454) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237139) (lf 963870381587324982) (lf 1237139) (lf 1237139)) (node (lf 2056381) (lf 963865983540789294) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 1153035862943596552) (lf 2056415) (lf 2056415)) (lf 9335178535360133824700)) (node (node (lf 30239724199943) (lf 783718697226534928) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747289221) (lf 963870382258569270) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 127553416003606) (lf 15638241477) (lf 15638241477)) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810471) (lf 7895981175048344272936) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 1130533258775068692) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438291503) (lf 17181573200) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828891447050372) (lf 963877533915988008) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855654) (lf 7527091331768779194412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098995421161226388) (lf 140754334384208) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310421687) (lf 9076843033735778336848) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1237129) (lf 6442999872) (lf 1237129) (lf 1237129)) (node (lf 499757) (lf 9371909855430677545006) (lf 499757) (lf 499757)) (node (lf 16980353237) (lf 114358605185036) (lf 16980353237) (lf 16980353237)) (lf 17249059068)) (node (node (lf 8486322024707295297670) (lf 963864884028997648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044231) (lf 963886874261880896) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 107763145932836) (lf 7449927719) (lf 7449927719)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 3691421747) (lf 810740298346299432) (lf 3691421747) (lf 3691421747)) (node (lf 7449747471) (lf 1130512369261789222) (lf 7449747471) (lf 7449747471)) (node (lf 16040927441) (lf 7674728341350577111096) (lf 16040927441) (lf 16040927441))) (node (node (lf 1225023080250851340) (lf 94568939520044) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076626847213796245654) (lf 7896125292435443646508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 78074452492296) (lf 135804116164807) (lf 135804116164807)) (lf 7986815033)) (node (node (lf 1827007) (lf 963882483530252364) (lf 1827007) (lf 1827007)) (node (lf 17114325175) (lf 1135006070465888308) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 140746884317196) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293449)) (node (node (lf 101716168335525) (lf 900818886352863248) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 9371900862525073948744) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258185) (lf 107763280150566) (lf 7047258185) (lf 7047258185)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 138546787123216) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035269) (lf 1144031961552781398) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478765) (lf 140748629147686) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13490004103) (lf 112161125400592) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593337380) (lf 918826689403387944) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 1130517868027969592) (lf 5839167571) (lf 5839167571)) (node (lf 8389566579) (lf 1153055657374416952) (lf 8389566579) (lf 8389566579))) (node (node (lf 12147925125) (lf 954870335466537012) (lf 12147925125) (lf 12147925125)) (node (lf 499763) (lf 9297969756748374245422) (lf 499763) (lf 499763)) (node (lf 761939) (lf 1153022668803866632) (lf 761939) (lf 761939)) (lf 14020088513050675216444)) (node (node (lf 125906229469349) (lf 1135024766928781398) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412161093) (lf 918834384642506806) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1153029266679037972) (lf 1876069) (lf 1876069)) (lf 3178789))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 1144030862041055248) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710733) (lf 9396248588) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484301) (lf 127556503011396) (lf 16980484301) (lf 16980484301))) (node (node (lf 5167489035) (lf 138551552344080) (lf 5167489035) (lf 5167489035)) (node (lf 9002857885867424759956) (lf 7895990184446622285868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 1130517868967493702) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980596) (lf 1044943972181147718) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1499287) (lf 107214598307894) (lf 1499287) (lf 1499287)) (node (lf 1466539) (lf 900815589428756526) (lf 1466539) (lf 1466539)) (node (lf 1126021967398977738) (lf 1153049057083326472) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 14093884496544902398014)) (node (node (lf 88859811120685952352403462) (lf 900812289282998288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 9372080996614564446262) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 828744800714293270) (lf 15906676901) (lf 15906676901)) (lf 3522863))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 6715398561528040243240) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510062301325) (lf 1130494776001740822) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718443) (lf 16375513176) (lf 17114718443) (lf 17114718443))) (node (node (lf 1140973575) (lf 1144021519011135528) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669491) (lf 9297978762848117375020) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587207) (lf 138005084799064) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310192311) (lf 1099005860212703320) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1515669) (lf 139646432968739) (lf 1515669) (lf 1515669)) (node (lf 16980091061) (lf 819754092523339828) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 130851279847436) (lf 6510338135) (lf 6510338135)) (lf 3293443)) (node (node (lf 57727112241189) (lf 810743593928343568) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 117654187327552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 127554355527716) (lf 16040927463) (lf 16040927463)) (lf 3506497))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 12282405043) (lf 819747497601056808) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879407022094) (lf 1130537658029604902) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 17248919761) (lf 8560181064089500958776) (lf 17248919761) (lf 17248919761))) (node (node (lf 1543675923) (lf 1135014320024813612) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 954857685445673004) (lf 35737953558581) (lf 35737953558581)) (node (lf 999917328870719638) (lf 1153011673687425032) (lf 999917328870719638) (lf 999917328870719638)) (lf 7852466233)) (node (node (lf 352291) (lf 1135019269370642508) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 9298059832039456702516) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876645) (lf 101164599672846) (lf 876645) (lf 876645)) (lf 3457297)) (node (node (lf 128105521160359) (lf 98962489376784) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745221) (lf 1144024264971386952) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257865) (lf 127554489745446) (lf 15638257865) (lf 15638257865)) (lf 3359055)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 963880277192015888) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249747652) (lf 1130504670667014152) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429720636300764741676) (lf 108863999754296) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 900812293645844612) (lf 116559171977232) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702591025331) (lf 954855486422417448) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309199059) (lf 1130537659237564472) (lf 16309199059) (lf 16309199059)) (node (lf 8389566517) (lf 1153030369411907652) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087049461892) (lf 98962489499700) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516139) (lf 7527091332868290822190) (lf 516139) (lf 516139)) (node (lf 680011) (lf 8560172030501967134728) (lf 680011) (lf 680011)) (lf 141304224719069)) (node (node (lf 125906229436549) (lf 138546787385411) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943859833552900) (lf 1144014369366474806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 90170020102166) (lf 7852630117) (lf 7852630117)) (lf 3309861))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 138546787385360) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1130537656284774412) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 135253218738246) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3020005381) (lf 774711505823563816) (lf 3020005381) (lf 3020005381)) (node (lf 1499191) (lf 6715425585324827770924) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1130538759688732742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041811574325428) (lf 1153056757825585222) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14429905047) (lf 1144021519950659638) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 918829987938271278) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 81373255860236) (lf 8389402717) (lf 8389402717)) (lf 141304358887647)) (node (node (lf 127005875314855) (lf 1134999473395925008) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 109957605818432) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 936831191771381782) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522869))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 9297942731852075089960) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 1130531059885998102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718383) (lf 135255500439656) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745222791) (lf 819749701120606252) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669463) (lf 954857684640202796) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 1130534363923857512) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050111280234678) (lf 1108019656671527000) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 156134677839884) (lf 954873085252239432) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362592311) (lf 7896026217641687826484) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 1153022669072302092) (lf 8523604055) (lf 8523604055)) (lf 3449251)) (node (node (lf 31338833158153) (lf 918829986595848208) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964805) (lf 139646433230912) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 135250937036836) (lf 16577847527) (lf 16577847527)) (lf 3195205))) (node (node (node (lf 13355901063) (lf 107213926793232) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 963862685005905960) (lf 16308953267) (lf 16308953267)) (node (lf 5436448785) (lf 16845930564) (lf 5436448785) (lf 5436448785)) (node (lf 130857723298000) (lf 936849883469054008) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 5570224147) (lf 95661806960675) (lf 5570224147) (lf 5570224147)) (node (lf 4362543159) (lf 9298122878036193493036) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 101164197019656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1693418338862694456)) (node (node (lf 1400995) (lf 116554675683363) (lf 1400995) (lf 1400995)) (node (lf 175926223028280) (lf 918833286473154612) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 127552879132686) (lf 1990885) (lf 1990885)) (lf 3277077)) (node (node (lf 128104447385737) (lf 900819985864507408) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852041) (lf 9371900864724097204300) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638012073) (lf 17181229094) (lf 15638012073) (lf 15638012073)) (lf 3244369)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 954875276826345488) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249731208) (lf 74775045799944) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726093) (lf 129754720993336) (lf 15906726093) (lf 15906726093))) (node (node (lf 11476770955) (lf 117653516083216) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 1134999473396383784) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 1130512371275055172) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576213) (lf 1044942872669519940) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1252047976952643590) (lf 1144013272338382900) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 11585104751533025017898) (lf 9371765740242601426990) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810635) (lf 8560181037701221892104) (lf 1810635) (lf 1810635)) (lf 9445872513900345131228)) (node (node (lf 8412526037914533249156) (lf 139651063988320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377215173) (lf 9371864823832450269238) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 107762206408726) (lf 7852564517) (lf 7852564517)) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674252) (lf 6715389554328785485864) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724082885) (lf 1130504671472320532) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735147) (lf 129756331606096) (lf 8523735147) (lf 8523735147))) (node (node (lf 112711552835717) (lf 92369916002344) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508503) (lf 810742497369554988) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 1130531063778312272) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 1098992666073038928) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 117658683621440) (lf 14429642887) (lf 14429642887)) (node (lf 8389140541) (lf 9298113871936450363438) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 9076536751577721241612) (lf 8389369933) (lf 8389369933)) (lf 9445881521099733975230)) (node (node (lf 6715398561535624495238) (lf 819749693805658128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821732469624815622) (lf 963882476215304256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 91270471270436) (lf 7047274567) (lf 7047274567)) (lf 3391803))) (node (node (node (lf 1543626759) (lf 3473789) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664260750) (lf 7379508369780556333096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898083468) (lf 140754334023716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960233) (lf 17181802604) (lf 16040960233) (lf 16040960233))) (node (node (lf 44531361898505) (lf 900814494413422636) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968320663) (lf 1144008871808335916) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 1130537662727225452) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913385) (lf 1153056760107286632) (lf 7986913385) (lf 7986913385))) (node (node (lf 1279072875734794252) (lf 1135017068199903304) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8523341879) (lf 918833285130879028) (lf 8523341879) (lf 8523341879)) (node (lf 2089183) (lf 936825694213242892) (lf 2089183) (lf 2089183)) (lf 3383707)) (node (node (lf 10920724715757726105608) (lf 1135002771930857488) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729796874311) (lf 9298077857433082495048) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 1044925280483475492) (lf 16577781927) (lf 16577781927)) (lf 3162439))) (node (node (node (lf 22541129293831) (lf 100066497314832) (lf 22541129293831) (lf 22541129293831)) (node (lf 31339638579237) (lf 7527172394363048755240) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 16846225512) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 1153035866164822072) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 107214061436974) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 9372080991117006307372) (lf 3825639465) (lf 3825639465)) (node (lf 6510288983) (lf 9127526408) (lf 6510288983) (lf 6510288983)) (lf 1040507)) (node (node (lf 88255274414894044227608610) (lf 1135023665269669972) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 9371900851529957670964) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 82473304375316) (lf 1990887) (lf 1990887)) (lf 3277079)) (node (node (lf 1044928033423917192) (lf 100062001020944) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135164195684672269221896) (lf 1144026463994642508) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315742763) (lf 7674728331454972461094) (lf 7315742763) (lf 7315742763)) (lf 3424597))))) (node (node (node (node (node (lf 155655) (lf 3277145) (lf 155655) (lf 155655)) (node (lf 3020251147) (lf 116553870213136) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035271) (lf 1144030862041153620) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 1153035864956862502) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79791760605864921497911300) (lf 109962102112272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325255864341) (lf 9371846801737359360040) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432137) (lf 2097403) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 9003056044246666379320) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925139) (lf 98966985769012) (lf 12147925139) (lf 12147925139)) (node (lf 12416622761) (lf 7822230230848925761582) (lf 12416622761) (lf 12416622761)) (node (lf 6510288969) (lf 7305739390291907379208) (lf 6510288969) (lf 6510288969)) (lf 2072701)) (node (node (lf 95119098552453) (lf 117658683703382) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 1144013269855109172) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 9932832788) (lf 1990851) (lf 1990851)) (lf 3473693))) (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (node (lf 11068532857727317475340) (lf 963886874261880848) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15772246155) (lf 1130538755527983112) (lf 15772246155) (lf 15772246155)) (node (lf 16980484325) (lf 108864805060676) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 13087014928) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 783720897457799212) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158293) (lf 1130537660042870852) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664330421) (lf 8560226107782356140102) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159251) (lf 963877534855512118) (lf 12282159251) (lf 12282159251)) (node (lf 1564851) (lf 95663954591790) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1044909887320686600) (lf 1728715) (lf 1728715)) (lf 2089087)) (node (node (lf 56628540203047) (lf 810740295393411088) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311429) (lf 9298122883533751631926) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241445) (lf 135249997512726) (lf 15638241445) (lf 15638241445)) (lf 3359023))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 11142112669538808283150) (lf 774711501327269928) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121510062301381) (lf 1130534358286712852) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 15570108504) (lf 7449927727) (lf 7449927727))) (node (node (lf 112161729912964) (lf 92369916264488) (lf 112161729912964) (lf 112161729912964)) (node (lf 93696104730989123407855638) (lf 7822239236948668891180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 138004279394392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805995245751) (lf 1153055658985029712) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1515671) (lf 13087014976) (lf 1515671) (lf 1515671)) (node (lf 8389107757) (lf 1135002771931267118) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 9395961868) (lf 16980353229) (lf 16980353229)) (lf 3162371)) (node (node (lf 1384489) (lf 94564442800144) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789314) (lf 116554675683392) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 108862657576996) (lf 7986798663) (lf 7986798663)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 3691405331) (lf 9297969753449839362088) (lf 3691405331) (lf 3691405331)) (node (lf 12322920488879407054918) (lf 137999850078246) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17248936145) (lf 882806687940509752) (lf 17248936145) (lf 17248936145))) (node (node (lf 1225023080250851336) (lf 94564442988588) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653869361651826838) (lf 918828888426643500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 90169080578056) (lf 135804653068487) (lf 135804653068487)) (lf 7986683961)) (node (node (lf 122058542596238) (lf 112161125564492) (lf 122058542596238) (lf 122058542596238)) (node (lf 1564847) (lf 1144013269854847028) (lf 1564847) (lf 1564847)) (node (lf 1585320401457348688) (lf 1153056753933271052) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326217)) (node (node (lf 92919941079177) (lf 918833285130780688) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852101) (lf 963880277863219272) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258153) (lf 108862791794726) (lf 7047258153) (lf 7047258153)) (lf 3391821)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 139646432968720) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 9372081014206750490710) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792429645) (lf 1153049059096592422) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11342520453) (lf 112155286855696) (lf 11342520453) (lf 11342520453)) (node (lf 93091568025198314593337364) (lf 9298077839840896450600) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7718232147) (lf 138001058037816) (lf 7718232147) (lf 7718232147)) (node (lf 68727329415221) (lf 1153056756886061112) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14295408773) (lf 963877534721294388) (lf 14295408773) (lf 14295408773)) (node (lf 499755) (lf 9371756733043346669614) (lf 499755) (lf 499755)) (node (lf 761931) (lf 7305793433487435923464) (lf 761931) (lf 761931)) (lf 14020088513050138345532)) (node (node (lf 125905424130181) (lf 1144031961552699459) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681115943860034904130) (lf 954863182198341686) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1153030366190682132) (lf 7315726437) (lf 7315726437)) (lf 3195173))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 117654187327504) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 16845471756) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484269) (lf 114362497499206) (lf 16980484269) (lf 16980484269))) (node (node (lf 3020038157) (lf 139648916504592) (lf 3020038157) (lf 3020038157)) (node (lf 9002839869819446395028) (lf 783720899605282860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 138001997561926) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 1107994367903858758) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1761431) (lf 1135007172595253302) (lf 1761431) (lf 1761431)) (node (lf 2056371) (lf 9371846805035894243374) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 1153055654153191432) (lf 1810525) (lf 1810525)) (lf 14093884496544365527102)) (node (node (lf 100617059377319) (lf 918826688060915728) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 918844280247222336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 9002839852772854530070) (lf 16443547845) (lf 16443547845)) (lf 3309875))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 783718698434543656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306960629957) (lf 1130504671606538262) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 16509747288) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 878297596391964716) (lf 3154255887) (lf 3154255887)) (node (lf 105015777091751) (lf 9371765739143089799212) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254355) (lf 138005219033176) (lf 65426915254355) (lf 65426915254355)) (node (lf 135805189939383) (lf 1108013059601662040) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12416360585) (lf 139648916504640) (lf 12416360585) (lf 12416360585)) (node (lf 16980091053) (lf 7379517383576880857140) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 134149814779916) (lf 794719) (lf 794719)) (lf 3318163)) (node (node (lf 31338833174537) (lf 819750793317302288) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 1135024762163740736) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 129753378816036) (lf 16577798375) (lf 16577798375)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 12148170899) (lf 900812289283194920) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879004368910) (lf 1130538757541249062) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 17248886993) (lf 8781541992974418231352) (lf 17248886993) (lf 17248886993))) (node (node (lf 3422724115) (lf 1144008874291871788) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 9298113870836938735660) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951382) (lf 91268592222216) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 7047159865)) (node (node (lf 417827) (lf 1144026463994478659) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 9371846808334429126708) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 108861181181966) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490065)) (node (node (lf 128104447402121) (lf 1135006070465789968) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166948361) (lf 9372081006510169096264) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257833) (lf 130853024677926) (lf 15638257833) (lf 15638257833)) (lf 3408207)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 15771984011) (lf 109957605818384) (lf 15771984011) (lf 15771984011)) (node (lf 936859236700815496) (lf 1130511267736879112) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13429788191944845393964) (lf 114361557975096) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1138699) (lf 116553870237712) (lf 1138699) (lf 1138699)) (node (lf 99517816152213) (lf 9298113868637915480104) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1107986671658254392) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 936856480538820676) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 107214464090164) (lf 1237015) (lf 1237015)) (node (lf 1007679) (lf 7896026214343152943150) (lf 1007679) (lf 1007679)) (node (lf 12765696389844770111562) (lf 1153029265873731592) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 141304224719037)) (node (node (lf 6641602578041397330052) (lf 138551552344160) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747322053) (lf 900819987475267638) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 91269531746326) (lf 7315693637) (lf 7315693637)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3260781) (lf 2483134469) (lf 2483134469)) (node (lf 846771849111306380) (lf 139646433230864) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 1130538755796418572) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 17181491270) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5167489029) (lf 783718705078321192) (lf 5167489029) (lf 5167489029)) (node (lf 31339772796967) (lf 810742495222071340) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726246480931749908) (lf 140754334302278) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 1044949469739286608) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 112163272884288) (lf 12282159251) (lf 12282159251)) (node (lf 4362575925) (lf 9371864819434403758126) (lf 4362575925) (lf 4362575925)) (node (lf 794717) (lf 82472767504396) (lf 794717) (lf 794717)) (lf 141304358887615)) (node (node (lf 100617059360903) (lf 1144006672784883728) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839069255) (lf 1135017065582231616) (lf 5839069255) (lf 5839069255)) (node (lf 1892455) (lf 1153035863883120662) (lf 1892455) (lf 1892455)) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (node (lf 855780147877691534) (lf 9371729708147047514152) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707800064226900869260) (lf 1130537656955863062) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485231) (lf 17181769832) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95667109314694) (lf 94562295316515) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418983) (lf 963864884029161516) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 1130537662458789992) (lf 65426781003847) (lf 65426781003847)) (node (lf 1112522164304265398) (lf 140753863868504) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 156136825323532) (lf 963880284506996808) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362592303) (lf 819754094670823476) (lf 4362592303) (lf 4362592303)) (node (lf 1040479) (lf 882782498684698636) (lf 1040479) (lf 1040479)) (lf 3482023)) (node (node (lf 57728185999397) (lf 954858784151683088) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 1144052852273938496) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 17181212708) (lf 16040911047) (lf 16040911047)) (lf 3227973))) (node (node (node (lf 13356032135) (lf 98959536447504) (lf 13356032135) (lf 13356032135)) (node (lf 16308920467) (lf 92365419708456) (lf 16308920467) (lf 16308920467)) (node (lf 6510223433) (lf 16845946950) (lf 6510223433) (lf 6510223433)) (node (lf 140753462198480) (lf 8560226100085774745656) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 12013723795) (lf 107214061174830) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 9371909854331165917228) (lf 3825655849) (lf 3825655849)) (node (lf 53332287348821) (lf 107761266884616) (lf 53332287348821) (lf 53332287348821)) (lf 1693418338057388088)) (node (node (lf 1466531) (lf 116559172075604) (lf 1466531) (lf 1466531)) (node (lf 175926223011896) (lf 9371864822732938641460) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876163) (lf 17181032462) (lf 1876163) (lf 1876163)) (lf 3293461)) (node (node (lf 128105521160329) (lf 918834384642424848) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 963882476886474828) (lf 57729796874249) (lf 57729796874249)) (node (lf 1049465172316979368) (lf 7674674288259443916838) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3162451)))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 963882476215304208) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 137997836812296) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 130854232637496) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624254603) (lf 117660831105040) (lf 13624254603) (lf 13624254603)) (node (lf 134702859493557) (lf 1144006672785342504) (lf 134702859493557) (lf 134702859493557)) (node (lf 8929188018558074372242) (lf 1130517868833275972) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576181) (lf 1062957271447437380) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1252047979033059346) (lf 1144013269854871604) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1564861) (lf 900815587818078254) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 1153030365385375752) (lf 2056413) (lf 2056413)) (lf 9445872513900345131196)) (node (node (lf 8412526040113556504708) (lf 1144052852273938499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 954863183003811894) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 108861718052886) (lf 6778560549) (lf 6778560549)) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 774711499179786280) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 1130517865612050452) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324271) (lf 130855843250256) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 94567463469188) (lf 918826693899681832) (lf 94567463469188) (lf 94567463469188)) (node (lf 30239992635415) (lf 9297969755648862617644) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364932) (lf 1130533262801600592) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975260727) (lf 1107999865461997648) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14429905047) (lf 117653516083264) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 9371900848231422787630) (lf 4094074925) (lf 4094074925)) (node (lf 761933) (lf 91268860657676) (lf 761933) (lf 761933)) (lf 9445881521099197104318)) (node (node (lf 8486322024707362447522) (lf 94562295316496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127008023060679) (lf 112156629106752) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 747687704002871332) (lf 7047274535) (lf 7047274535)) (lf 3506491))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664227982) (lf 7527082322370501181480) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449747531) (lf 16845684774) (lf 7449747531) (lf 7449747531)) (node (lf 17248936173) (lf 17181868148) (lf 17248936173) (lf 17248936173))) (node (node (lf 44531361882121) (lf 918828892922937388) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 7822320301741961707564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 1130537662861443182) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 7986913369)) (node (node (lf 1237135) (lf 1144024264971190339) (lf 1237135) (lf 1237135)) (node (lf 8523341871) (lf 954862082686713908) (lf 8523341871) (lf 8523341871)) (node (lf 53332690018385) (lf 1153035863212032012) (lf 53332690018385) (lf 53332690018385)) (lf 3178761)) (node (node (lf 10920940896786378440740) (lf 1144009971319816208) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535120453641) (lf 9371864833728054919240) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 140748494929956) (lf 15503777959) (lf 15503777959)) (lf 3211591))) (node (node (node (lf 40133315338247) (lf 4295254032) (lf 40133315338247) (lf 40133315338247)) (node (lf 29140480991253) (lf 7822320299542938452008) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535388905489) (lf 16846258284) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896691) (lf 1044936275599753272) (lf 16577896691) (lf 16577896691))) (node (node (lf 3556941843) (lf 1135014320159031342) (lf 3556941843) (lf 3556941843)) (node (lf 4362543145) (lf 6715425586424339398702) (lf 4362543145) (lf 4362543145)) (node (lf 5973401673) (lf 127552476479496) (lf 5973401673) (lf 5973401673)) (lf 2072827)) (node (node (lf 88255274378863047984037892) (lf 1135023667417153620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 963869282746941492) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 90169885884436) (lf 1892547) (lf 1892547)) (lf 3293463)) (node (node (lf 1044936279962468488) (lf 1135007169977434128) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 99135754527527676485877768) (lf 9372081008709192351820) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960235) (lf 1153029267886997542) (lf 16040960235) (lf 16040960235)) (lf 3539285))))) (node (node (node (node (node (lf 286727) (lf 3359067) (lf 286727) (lf 286727)) (node (lf 7181033515) (lf 117653516058640) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614601) (lf 9372081013107238862932) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 1044926379995103270) (lf 1941613) (lf 1941613))) (node (node (lf 9740205152082650513412) (lf 109955995164688) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987297813) (lf 7822338313941447966760) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027423944) (lf 1130511270958104632) (lf 14027423944) (lf 14027423944)) (node (lf 9224480056519836713138) (lf 9076843020541638803512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408787) (lf 900818892459933748) (lf 14295408787) (lf 14295408787)) (node (lf 101717040857256) (lf 7896017207143898185774) (lf 101717040857256) (lf 101717040857256)) (node (lf 12691792317210438565960) (lf 8560117987306438590472) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 14020088513050675347548)) (node (node (lf 125905692598437) (lf 117654187327555) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 9372080995515052818484) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 127553281785876) (lf 1990819) (lf 1990819)) (lf 3490077))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 116554675683344) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1053954476615417994) (lf 140754333794312) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676941) (lf 114362363281476) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140957195) (lf 138549404860432) (lf 1140957195) (lf 1140957195)) (node (lf 6936804533563976614036) (lf 7527055302971760164908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 1130538759554515012) (lf 64327403610181) (lf 64327403610181)) (node (lf 134705544077493) (lf 9002947965552190685254) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14429642899) (lf 100066497658934) (lf 14429642899) (lf 14429642899)) (node (lf 1564843) (lf 1135002771931004974) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 1062924286098604040) (lf 2056403) (lf 2056403)) (lf 14093884496544902529118)) (node (node (lf 88859811084653856798556166) (lf 819747494782369808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377182341) (lf 1135007169977778230) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 17181098006) (lf 16443613413) (lf 16443613413)) (lf 3408175))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594852390) (lf 9297933724652820332584) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306155323589) (lf 1130537656821645332) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 15838576728) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 1134999476013858856) (lf 1171471) (lf 1171471)) (node (lf 93696104703966975552176150) (lf 7896026213243641315372) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269653250196) (lf 138004547862616) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310323415) (lf 1153056758496673872) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12416376969) (lf 138549404860480) (lf 12416376969) (lf 12416376969)) (node (lf 1024061) (lf 1144009971320225838) (lf 1024061) (lf 1024061)) (node (lf 138553297895628) (lf 127552744914956) (lf 138553297895628) (lf 138553297895628)) (lf 3187075)) (node (node (lf 31338833174565) (lf 1135001672419213328) (lf 31338833174565) (lf 31338833174565)) (node (lf 963880284776317062) (lf 1135023662652096576) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 114360215797796) (lf 7986798631) (lf 7986798631)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 7717969971) (lf 819747495453573160) (lf 7717969971) (lf 7717969971)) (node (lf 12322848423588385046542) (lf 1130531060959739942) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17248919785) (lf 8560172056890246201400) (lf 17248919785) (lf 17248919785))) (node (node (lf 1225023080250834952) (lf 107213927219244) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076653868811560468630) (lf 9298077842039919706156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 7305649318299359805448) (lf 135804116066455) (lf 135804116066455)) (lf 7852597337)) (node (node (lf 303139) (lf 112156629106755) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 7822320306140008218676) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457315920) (lf 90169483231246) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408145)) (node (node (lf 128104447402149) (lf 954862082686615568) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 9298122893429356281928) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 114360350015526) (lf 7047028777) (lf 7047028777)) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 918844280247222288) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 1144052852273938528) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 1153056755678101542) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490004101) (lf 112163272884240) (lf 13490004101) (lf 13490004101)) (node (lf 93091568025198314593222676) (lf 9371864816135868874792) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102158438002440724053245970) (lf 1130531062167699512) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389566565) (lf 7674737355146901635140) (lf 8389566565) (lf 8389566565))) (node (node (lf 14295670933) (lf 98962489376803) (lf 14295670933) (lf 14295670933)) (node (lf 1007677) (lf 819750793988456494) (lf 1007677) (lf 1007677)) (node (lf 1007709) (lf 7674728314962298044424) (lf 1007709) (lf 1007709)) (lf 114852565098911132447113276)) (node (node (lf 99517413499013) (lf 1144031966183538774) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 100062001102902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 1153035863748902932) (lf 7852597349) (lf 7852597349)) (lf 3227941))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 1135024762163740688) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 1130504670935449612) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 13288276038) (lf 15906480301) (lf 15906480301))) (node (node (lf 5167521805) (lf 139646432993296) (lf 5167521805) (lf 5167521805)) (node (lf 9002857884217955877012) (lf 9297942734051098345516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632900) (lf 1130531063107223622) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1103514964915290292) (lf 140750776631366) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282159239) (lf 1135014320695902262) (lf 12282159239) (lf 12282159239)) (node (lf 2056363) (lf 7822338317239982850094) (lf 2056363) (lf 2056363)) (node (lf 6510321749) (lf 1153056753664835592) (lf 6510321749) (lf 6510321749)) (lf 115457101795695841518534718)) (node (node (lf 127005338443943) (lf 954855485616750608) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670170696942895236) (lf 954873077803057216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1153022669743390742) (lf 16443547813) (lf 16443547813)) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 96218744414351) (lf 7379481348182792060968) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 1130512368188047382) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 2097240) (lf 17114718439) (lf 17114718439))) (node (node (lf 3154239495) (lf 810742501865848876) (lf 3154239495) (lf 3154239495)) (node (lf 101717107859607) (lf 900814488306450476) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 17181925464) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050111280365782) (lf 140753058463832) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1515657) (lf 139646432993344) (lf 1515657) (lf 1515657)) (node (lf 138551150149804) (lf 7527091336166825705524) (lf 138551150149804) (lf 138551150149804)) (node (lf 8523620447) (lf 17181016076) (lf 8523620447) (lf 8523620447)) (lf 3326211)) (node (node (lf 57728185999399) (lf 95661806960656) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 1144031961552699456) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 130852890460196) (lf 15638257863) (lf 15638257863)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 92369915805712) (lf 13355835527) (lf 13355835527)) (node (lf 16308936883) (lf 918826688061112360) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 12349038648) (lf 1712209) (lf 1712209)) (node (lf 1153052362330144976) (lf 9002902921859335503928) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 5570207763) (lf 1144021519279570988) (lf 5570207763) (lf 5570207763)) (node (lf 3825655861) (lf 9371900847131911159852) (lf 3825655861) (lf 3825655861)) (node (lf 1108003719927611542) (lf 747672310840082440) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1693418338862825560)) (node (node (lf 1351843) (lf 1144026468625399884) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 7822338320538517733428) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 114358739402766) (lf 1892581) (lf 1892581)) (lf 3522833)) (node (node (lf 101716168319113) (lf 1144013269854748688) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 954875277631717452) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 134151559610406) (lf 15638241481) (lf 15638241481)) (lf 3457359)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 1135017065582231568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044945627757707400) (lf 1130512367248523272) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788191944442740780) (lf 12348751928) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1006739467) (lf 116561319460880) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 9371900844932887904296) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 1130538758749208632) (lf 16309215443) (lf 16309215443)) (node (lf 68727329300533) (lf 8560226106682844512324) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 47832446984199) (lf 1135006073083625524) (lf 47832446984199) (lf 47832446984199)) (node (lf 417835) (lf 819750796135940142) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 7674737322161552801800) (lf 1827037) (lf 1827037)) (lf 141304224653501)) (node (node (lf 8412526040113757855906) (lf 139648916504672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125907840344261) (lf 7822338321638029361206) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 6789149499130388987926) (lf 7315693605) (lf 7315693605)) (lf 3260711))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674276) (lf 1144052852273938448) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 16845488142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 13959364688) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5167751181) (lf 810740302842593320) (lf 5167751181) (lf 5167751181)) (node (lf 31339772698647) (lf 7379508371979579588652) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 114357464399952) (lf 134704470319301) (lf 134704470319301)) (node (lf 8523800663) (lf 1062963868517204048) (lf 8523800663) (lf 8523800663))) (node (node (lf 14429642899) (lf 116559171977280) (lf 14429642899) (lf 14429642899)) (node (lf 4362575917) (lf 7896161322331974303790) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 90169349013516) (lf 8389369941) (lf 8389369941)) (lf 9445881521099734106334)) (node (node (lf 127005875364007) (lf 783720896249823248) (lf 127005875364007) (lf 127005875364007)) (node (lf 6912925767) (lf 1144024264971190336) (lf 6912925767) (lf 6912925767)) (node (lf 7449944167) (lf 140747555405846) (lf 7449944167) (lf 7449944167)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260774) (lf 6715425583125804515368) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132620) (lf 1130538756467507222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452463) (lf 134156257230956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9346855575561) (lf 94568939257900) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418967) (lf 94564442964012) (lf 135801968418967) (lf 135801968418967)) (node (lf 47834326425623) (lf 1130538761970434152) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050110474928310) (lf 140753998102616) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 156136825651220) (lf 109962102308936) (lf 156136825651220) (lf 156136825651220)) (node (lf 8523358271) (lf 9297978767246163886132) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 9002893890470824935436) (lf 17114587351) (lf 17114587351)) (lf 3514795)) (node (node (lf 57727112224777) (lf 963865983540641808) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 7822338331533634011208) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 9002839860469435924516) (lf 16040911015) (lf 16040911015)) (lf 3260741))) (node (node (node (lf 7305658333200028598407) (lf 98966985670672) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 1134999473396121640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436416017) (lf 16846028880) (lf 5436416017) (lf 5436416017)) (node (lf 140753462165712) (lf 9002947957855609290808) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 14161436819) (lf 95668451147822) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542185) (lf 1135001672419639340) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973401685) (lf 108860778528776) (lf 5973401685) (lf 5973401685)) (lf 1693417238545760312)) (node (node (lf 1351717) (lf 116554675683395) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 954862083492184116) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 1153022669206519822) (lf 1876131) (lf 1876131)) (lf 3162391)) (node (node (lf 828755251310133384) (lf 954863182198259728) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745161) (lf 9371909871923351961676) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 828753596807315494) (lf 7449976939) (lf 7449976939)) (lf 3375445)))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 112156629106704) (lf 59926403964941) (lf 59926403964941)) (node (lf 630859) (lf 1130531058946473992) (lf 630859) (lf 630859)) (node (lf 139104127639757) (lf 134152767569976) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476787339) (lf 6442737680) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 9372080988917983051816) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 138001863344196) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 140750642413636) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10256777044238822162438) (lf 100066497396790) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548467) (lf 918829986595995694) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 936823495189987336) (lf 1827027) (lf 1827027)) (lf 9445872513900345000124)) (node (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 9298113876334496874550) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 114359276273686) (lf 15906709733) (lf 15906709733)) (lf 3375405))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763625100) (lf 7379472340983537303592) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 137998642118676) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960495) (lf 134154378182736) (lf 7449960495) (lf 7449960495))) (node (node (lf 112159649513604) (lf 918841537642201128) (lf 112159649513604) (lf 112159649513604)) (node (lf 65424633258007) (lf 9371756731943835041836) (lf 65424633258007) (lf 65424633258007)) (node (lf 990909030104334484) (lf 1130537660848177232) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975031351) (lf 140751447720016) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237141) (lf 117660831105088) (lf 1237141) (lf 1237141)) (node (lf 499765) (lf 963865984212058158) (lf 499765) (lf 499765)) (node (lf 1024093) (lf 101164465455116) (lf 1024093) (lf 1024093)) (lf 9408965512754617893054)) (node (node (lf 8486285992611741450374) (lf 918828887084204048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118210990497927) (lf 1135019264605519936) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986864231) (lf 1153012775078117412) (lf 7986864231) (lf 7986864231)) (lf 3522875))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 7822230227550390878248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747527) (lf 1130504672680280102) (lf 7449747527) (lf 7449747527)) (node (lf 16040960209) (lf 17181884534) (lf 16040960209) (lf 16040960209))) (node (node (lf 1224988445433233416) (lf 954857689941966892) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925158) (lf 900814489917128748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1130538762775740532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986913337)) (node (node (lf 1564815) (lf 1144024269602144328) (lf 1564815) (lf 1564815)) (node (lf 12819292335) (lf 963869282075672628) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 1062926485121859596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529)) (node (node (lf 10920940896786378440712) (lf 819754091852234768) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57730333745223) (lf 954873078608461896) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 1153049058962374692) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260743))) (node (node (node (lf 40134926016521) (lf 10939269136) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412501) (lf 7896107275837910876200) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395921) (lf 16846274670) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662547) (lf 1098979471933505592) (lf 16443662547) (lf 16443662547))) (node (node (lf 3556941829) (lf 1144021519413788718) (lf 3556941829) (lf 3556941829)) (node (lf 101717107974313) (lf 810743594733699118) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287332425) (lf 134149546344456) (lf 53332287332425) (lf 53332287332425)) (lf 2089211)) (node (node (lf 88255274414891845003001860) (lf 1144030864524427348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 9298122882434240004148) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 91269397528596) (lf 1892515) (lf 1892515)) (lf 3375389)) (node (node (lf 1044936279962452104) (lf 1144014369366392848) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912455614661) (lf 963886874932985940) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 1153030367398641702) (lf 15906726091) (lf 15906726091)) (lf 3359063))))) (node (node (node (node (node (lf 548871) (lf 3391835) (lf 548871) (lf 548871)) (node (lf 90068884478223274941366282) (lf 6442975248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 1135024762163822678) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478797) (lf 1062940778773020710) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11342520455) (lf 109964249595920) (lf 11342520455) (lf 11342520455)) (node (lf 93089501971846011145191444) (lf 7896125290236420390952) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 1130512370469748792) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 9076897063737167347768) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 954862087988478004) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 810743596881182766) (lf 516157) (lf 516157)) (node (lf 778333) (lf 9076626821371245559816) (lf 778333) (lf 778333)) (lf 14020088513050675347516)) (node (node (lf 99517145063557) (lf 117660831187030) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 900819985864589366) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 17181081620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522845))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856010252) (lf 1135023662652096528) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1679437) (lf 1130484879725854732) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 13154058308) (lf 15906676909) (lf 15906676909))) (node (node (lf 3020005387) (lf 138546787147792) (lf 3020005387) (lf 3020005387)) (node (lf 9002857885867424759972) (lf 7822203208151649861676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 140754334285892) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980628) (lf 1153035867104346182) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237127) (lf 100062001127478) (lf 1237127) (lf 1237127)) (node (lf 2056383) (lf 1144009971319963694) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 140746615881736) (lf 2056395) (lf 2056395)) (lf 14093884496544902529086)) (node (node (lf 88859811120682653817520134) (lf 92363272028176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 1144014369366736950) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 7231952421693516349462) (lf 15906676933) (lf 15906676933)) (lf 3457327))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 11142328842320922066958) (lf 9371720700947792756776) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912724033677) (lf 1130538756333289492) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584176538450182190) (lf 15972810840) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 25839664226311) (lf 1144006675268616232) (lf 25839664226311) (lf 25839664226311)) (node (lf 93696104730989123407757334) (lf 819749696624312364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 138004682096728) (lf 1761367) (lf 1761367)) (node (lf 140204310323383) (lf 1062977062656868440) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1220745) (lf 138551552344128) (lf 1220745) (lf 1220745)) (node (lf 12685058221) (lf 9372080992216517935150) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 129751768203276) (lf 1826911) (lf 1826911)) (lf 3260675)) (node (node (lf 22542605918217) (lf 1144008871808172048) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 1144030862041055296) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 11006574628) (lf 6912794663) (lf 6912794663)) (lf 3473729))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 92487031301390908245950482) (lf 7527091329569755938856) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12322920488879407054862) (lf 1130534359494672422) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 15906709713) (lf 1153029269094957112) (lf 15906709713) (lf 15906709713))) (node (node (lf 1204243) (lf 1135001675037114412) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 9371864818334892130348) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951430) (lf 738665111585325064) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 7852597305)) (node (node (lf 319523) (lf 112163273048140) (lf 319523) (lf 319523)) (node (lf 2089151) (lf 900818887963639860) (lf 2089151) (lf 2089151)) (node (lf 1585320401323098192) (lf 91268994875406) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3440913)) (node (node (lf 101716168335497) (lf 963869282075574288) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 1135017065582428232) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 11140792358) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539277)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 954873077803057168) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 16845438984) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429788191944845590604) (lf 107764488110136) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13490266249) (lf 116553869975568) (lf 13490266249) (lf 13490266249)) (node (lf 101716973740197) (lf 7896161319033439420456) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 1130533261190987832) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 891820484265033796) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136283269) (lf 98966986031156) (lf 117110136283269) (lf 117110136283269)) (node (lf 516147) (lf 7379517380278345973806) (lf 516147) (lf 516147)) (node (lf 778323) (lf 882780299661443080) (lf 778323) (lf 778323)) (lf 141304224719085)) (node (node (lf 125906229502117) (lf 138549404860512) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 1135007169977516086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 140747421188116) (lf 7047258181) (lf 7047258181)) (lf 3260709))) (node (node (node (lf 4630585349) (lf 3195245) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 1144031961552699408) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162573) (lf 1130531059214909452) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 127556637229126) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217707533) (lf 139651063988240) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424645268) (lf 9371729710346070769708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 1130534361642156102) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298262528114529304756) (lf 1153055658313941062) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429642887) (lf 1144014369366499382) (lf 14429642887) (lf 14429642887)) (node (lf 1126004373065187498) (lf 7896125293534955274286) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321741) (lf 78074720927756) (lf 6510321741) (lf 6510321741)) (lf 141304358953199)) (node (node (lf 100616656707719) (lf 92365419511824) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172895966150788) (lf 963880277192015936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1153029266813255702) (lf 15369543845) (lf 15369543845)) (lf 3424565))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384971407) (lf 783718700582027304) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 137998776336406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 134155988795496) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 878300894926897196) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 918828887084367916) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 1130533264412213352) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050111280365750) (lf 140753326932056) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 101165137297544) (lf 139651063988288) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564735) (lf 7822239241346715402292) (lf 1564735) (lf 1564735)) (node (lf 778327) (lf 9076626823570268815372) (lf 778327) (lf 778327)) (lf 3416479)) (node (node (lf 57727112241161) (lf 900815587817930768) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 138546787385408) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 134151425392676) (lf 15638257831) (lf 15638257831)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 94568939094032) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 954855485616947240) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 16845832248) (lf 6510223437) (lf 6510223437)) (node (lf 140753462198504) (lf 1153030368606601272) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 3422740499) (lf 819750800632234030) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558569) (lf 963864884700430380) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553853078) (lf 1153012773199069192) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1693418338862825528)) (node (node (lf 1368227) (lf 963886881576763476) (lf 1368227) (lf 1368227)) (node (lf 175926223028284) (lf 7896125296833490157620) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 9530179598) (lf 1925349) (lf 1925349)) (lf 3178773)) (node (node (lf 128105521160357) (lf 100059853537296) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333810761) (lf 9298113888429124780108) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241449) (lf 135251071254566) (lf 15638241449) (lf 15638241449)) (lf 3539279)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1144024264971190288) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747592) (lf 1130517864806744072) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16980484331) (lf 127555697705016) (lf 16980484331) (lf 16980484331))) (node (node (lf 9597722763) (lf 117658683621392) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 963862685677174824) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 140754334187576) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 1153035866970128452) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1252030384766599174) (lf 1135014320561684532) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1007659) (lf 9297978763947629002798) (lf 1007659) (lf 1007659)) (node (lf 1810643) (lf 891787498916200456) (lf 1810643) (lf 1810643)) (lf 139104664527037)) (node (node (lf 8412490009117514285188) (lf 139646433230915) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713432342661) (lf 918834385984782390) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 101165136543766) (lf 7852564549) (lf 7852564549)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (node (lf 1062944631225090188) (lf 6420241649148895789096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939107644646129676) (lf 1130494775867523092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 127557308317776) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 819747502097350696) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508519) (lf 7822230229749414133804) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319253) (lf 138002668650576) (lf 134704470319253) (lf 134704470319253)) (node (lf 8523800631) (lf 1071971067906162768) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159239) (lf 116561319460928) (lf 12282159239) (lf 12282159239)) (node (lf 532541) (lf 954858784957300782) (lf 532541) (lf 532541)) (node (lf 761941) (lf 7305649320498383061004) (lf 761941) (lf 761941)) (lf 9445881521099734106302)) (node (node (lf 127005338427527) (lf 810742494416699408) (lf 127005338427527) (lf 127005338427527)) (node (lf 5839052807) (lf 954875276826345536) (lf 5839052807) (lf 5839052807)) (node (lf 7986815079) (lf 1153056754604359702) (lf 7986815079) (lf 7986815079)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (node (lf 1071952929991475342) (lf 810740296198815784) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854107422429315212) (lf 16845668388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983726) (lf 135255768875116) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44531361898509) (lf 107213926957100) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 1135001672419377196) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 140754334580840) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 9076897090125446414440) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 156136825651212) (lf 109964249792584) (lf 156136825651212) (lf 156136825651212)) (node (lf 4228309039) (lf 900818886352961588) (lf 4228309039) (lf 4228309039)) (node (lf 1827031) (lf 7674737324360576057356) (lf 1827031) (lf 1827031)) (lf 3547567)) (node (node (lf 57728185999369) (lf 95663954444304) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852103) (lf 918844281589432392) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 9076626836764408348708) (lf 16577781959) (lf 16577781959)) (lf 3293509))) (node (node (node (lf 1122313) (lf 107214463729680) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 1144006672785080360) (lf 1482805) (lf 1482805)) (node (lf 6510223377) (lf 2056280) (lf 6510223377) (lf 6510223377)) (node (lf 140753327947984) (lf 9076734934150581715000) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 945853788350218387) (lf 95663954616366) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362543157) (lf 1144008871808598060) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348809) (lf 114358336749576) (lf 53332287348809) (lf 53332287348809)) (lf 1024123)) (node (node (lf 29140078370853) (lf 116561319559252) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 9298113875234985246772) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1153035863346249742) (lf 1925351) (lf 1925351)) (lf 3211543)) (node (node (lf 1044936279962468516) (lf 963870381587218448) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99135754527527676485877828) (lf 1135019264605683788) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742795) (lf 9076626837863919976486) (lf 7315742795) (lf 7315742795)) (lf 3391829)))) (node (node (node (node (lf 1335435) (lf 3228003) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 1135019264605519888) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 1130534357481406472) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 135252279214136) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624270987) (lf 10939531280) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 6641611587432091074604) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369429) (lf 1130531062973005892) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461525) (lf 1153049061109858372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1252047979033059334) (lf 107214598045750) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 1548459) (lf 954858784151830574) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 8560226073697495678984) (lf 1827019) (lf 1827019)) (lf 9445872513899808129212)) (node (node (lf 30239724216359) (lf 774711497837576208) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 9371900852629469298742) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 10067050518) (lf 16443580645) (lf 16443580645)) (lf 3391789))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 7822194198753371848744) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1130531059751780372) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 135253889826896) (lf 8523735143) (lf 8523735143))) (node (node (lf 112161729912970) (lf 954870334661230632) (lf 112161729912970) (lf 112161729912970)) (node (lf 65424633159703) (lf 819749694476828716) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364884) (lf 1130538760359821392) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310421719) (lf 9003056057440805912656) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10134659209) (lf 10939531328) (lf 10134659209) (lf 10134659209)) (node (lf 8389107765) (lf 9298122879135705120814) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 108861046964236) (lf 14832804045) (lf 14832804045)) (lf 17249067261)) (node (node (lf 8486322021408760414342) (lf 954857684640038928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127007083520135) (lf 1144026463994478656) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927751) (lf 101166076067876) (lf 7449927751) (lf 7449927751)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 7896017203845363302440) (lf 1466419) (lf 1466419)) (node (lf 5436399631) (lf 1130511269750145062) (lf 5436399631) (lf 5436399631)) (node (lf 17248936169) (lf 7305793459875714990136) (lf 17248936169) (lf 17248936169))) (node (node (lf 10035389073414974177288) (lf 954870334929666092) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925142) (lf 9298059827641410191404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 76974940848136) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7986815065)) (node (node (lf 1826959) (lf 954875284275494988) (lf 1826959) (lf 1826959)) (node (lf 1564855) (lf 98962489475124) (lf 1564855) (lf 1564855)) (node (lf 12986944728738600517712) (lf 1098955282677694476) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260681)) (node (node (lf 10920940896786378424328) (lf 98960341893136) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 48933166964745) (lf 9298113886230101524552) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 101166210285606) (lf 1908841) (lf 1908841)) (lf 3293511))) (node (node (node (lf 9740061023700435124228) (lf 4496818192) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339638464533) (lf 900812290893873192) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 16846323828) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 1107986671322464312) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704687637) (lf 819754099167117364) (lf 5704687637) (lf 5704687637)) (node (lf 12416639157) (lf 7379508373079091216430) (lf 12416639157) (lf 12416639157)) (node (lf 6510288981) (lf 17180983304) (lf 6510288981) (lf 6510288981)) (lf 2056435)) (node (node (lf 88255274414894044026257412) (lf 1144030862041055299) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 9371909858729212428340) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 101165002326036) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 1400875) (lf 109955995140112) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 9298122900026426048596) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 936839987864404006) (lf 16040943819) (lf 16040943819)) (lf 3178841))))))
set_option maxRecDepth 524288 in
private def p32102 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f9e24784ea9fcb19ec2d585869fc7129c1c74efd86fe3bf23b0c379077204647f087dc85c7202c3b042e185c20c8c17147958b3e17ca1e1c381078504760b380e9056a069c08e87951fc320ec3bc4fdf80da0f1a157c187021e0aae157831d05553d1e0398f469fbb04ac2ab84ea9fb73f6c5b0834315653f6e19c8333066a2aea7ecc51b0a2a0d8439c46b182da01140c946ab8d6215c43554fd78dee14e40578f8d0c1a089442c87a1907a1e827eac6910d262f127e9c20104913f462d7819a9f9f025c05d4fcd8cf61aa27e5c67b0b561aa275fc35d05b539d673a8fcb1d7e3aca7e5ce751ce53afe3748ebe9df3092437c8ef882f71efc415403382ca00cc10f817a9ceb39d475c86e71ce139d637586e51ce91b5637e86fb0e811b4636885790da93f260b781c18bb2070271ece3d1c6e1b9471a4fc781a6082c04b823a8f7b21ac18c87cd0f793f1643287b5908e1ed27e1c5d10e5e1b3a7e0c235047a082c05e4fbf8d9e1b3416c84e89f7b025c05e4fbb89221a127dcc17104160092768c2b7034d3a1e00c85869cff3a1c37386e51cfd3a1e74386eb1da13ede1bc805f07713ed6134832e9f671b7436d8e7a9f6305bc2ea85869f5f3ebc4f5868f13c93ebe3488693144d1e2e3c5884f0eb9217e3c988248fb31f64426875a8feb217c43087f49f5b31fc36c8c809f5712b442b87f9908e1fe27d4c04107593e9e2c386ff0d0214a2429c35306d51d3e429874f101e15827d2c33706d9211642b86f10ea31d4442247058a621c121c6c37707193e8e42687d89f4305940bd47078dee1c1a33ec6ff0cf93e7e1bb858f07ca0e3233ec67d0a513e76351871c9f37107429784329f3304ac7cbc55702c5030e2ac83670e7502fe05f800d01853e1e7c385609f2b14fc1c984509f271bf42aa86c90e713b061a98ec09f231a7c34c85869f1f1be435a87249f1b0d0c306870a9f170ce429885491f13158c7c3c36f1f0b205440b87c89f07158425481548e3f150c38f4f6d8df61c7438f867b0b4a161a71fc16d007e16b414f81ed0331366e24b8023002e13ac27485d7078d0f2e03883ca9b33158c3958d799dda20321e5c38109ca175c1e5477389ca3e123a5c3650e791cde2d083a680f705bc16681e9037d000671f80530002015c6cd407986c21cda000ce3f01b6014c0008d9c80a31d2c3b9400180aa000471f80531b2500062ed8e3f00a6015402b80511eda001c1fe8da11b3e366471f805302de01e403d80510dd61b7c6cb8da3059e06fc00081491af138fe06d80571c7e3e0c7154f8585b23de27c1ce3f00ae050c7088e2d0dd638bc3358e329f0314fc22a4f7784d20b7271fc1431c7e036c02a80511bca377c6f380070dd637a2760c33906dd39de7608e711ce61b7c73b4ec19eee3acc3718ec09eef1bac3708eba9c7f3ddc06d8e3e8e7b1bf439e4f7780a2176c1c083cb09ca014400381431eee3e0470a86e11c953e0636f86eb1c3d3dfe1bf816d009a00927bec48f0a5120e6412884d10713dee2d7804d07551f5e40587d69ef319ec3694007880600162e68f748003163c00380050002129c375838f1b2e1f5c0f0874b1b221e44055817a9c7f014c02a805700a238ac6ce8de50702050c2ed8e3f1c25200e41d88029eef385c72186e31ca10f161c083c49eeb0e041e34f6d9b360e047b64f738ba6176c12a4f6b87023daa7b8c183004938fe1e584e51c6a1b8c71f4ef78c6e0962382c6f70e091fb677b87ec9edf1bf40e085d50bb21cf27b6cd9b1b263dae2ed83c69ed317640df4f6782de07023f4c7e910c220327b2c105021600927b1c20904b13d8629f84bc8eb3152c29984650eb21fa27afc38107953d767a085629eb70e042ed83ca9eb305bc2ed81c09eaf1cfc5e74f558c523cfa7a9c73f17ed3d4643087e89e9f1f543b8c83b0ee120c641f88309e9b19ec35347b18c5218b457a47578eae1ec27a5c6fb0e3d3d2642787d09e8f176c0df47fd90c21ff27a2c63708d13d0e78d880e8ea71d4c3f6479f90aa1e7a3acc759101a158a7a0ceef101d3cfe2a184569e7b1f4442788009e771ebc42387808eff1d3c3bf81548e6f1bf439b4f398fa2213c4134ee98d1a1a24308856b1dd220b279bc691067e1c2279ac7af108e215a799c20904a93cc62b686ce9e5f1e1442d4f2d814618147924f2b821e0e842624f299dda2142790c33d1e413c9e0b88173065d3c9610482389e471bec1a586330e413bfe37b8efe9e431bdc29e86910e113c061a88f009e3f1d4c3b480e09e3b1f0c78dc8550efd3c66781836a8ed71f2407087558eaa1daa78bc181068e08ca78ac7c30f5b21543d64f1387060e142944f1189ea12242584f0f89121372786c0b9031a08ea785c0f90d0e12fa784c2691e0f08241a3832e9e0b14f40aa4f039dde1f0a587c35306a22c3a780c26105853bfe29e87089dfb16ac1d64793909a1e4a77dc86b10370dac3e5c7570f951ea63ab87a88e8b1d1440d856a9df33bcc3954ef7907a219a77ac2491de7219c3d3c83d0f4d1e8e43087a29de3123c25f4eef90aa214a776c86110bd3bae1a382349dd3213440d4ee790be21843e04ee586a63b8e19b836f01561f240ab87858eaa1e12770c0ab02ae3b7e0708edd8efe21543b243738a96158a1b8c373060e0dc276dc533066e05522b3c41f089d15962b385070ac9) (ReplayFast.packedGroup 6 0x1acc394509d8b5a065284dc4250a5142660248192a12f06ac12950958b4606523ecc05507be171c04287d90771424e2d19091807e065a847c5c70349403635686a704d24032820c06b208142363a387a50491422e036901ca04b12ac8124ee180d63b82844c7b70f3a0892843c045032d42163e0836ea1070fcc2f350758b5e41d2837c04920dd42060058198a0ff06f478481bea0fb01242d682a3033141ee2d7804d075d41e63e1836c8c03180410a50778afe15bc35642cd83c20b3283ac04d075920ae4158082a08b41140be50738b4210244115071809a415225cc04b0971208e0238822a0ab079482a50658b424192837c1ef0b4641b614e819885030a04836407f85c601fa836c59902f941ae08682a8a0d3107c301506784d20b7a822d04502011e562e683ff0f2941961ff83aaa0c7176c0de4f399e72179a830c5ad0331417e28a84eaa0bb0d1c7924ef1821a3bc282dc12501ed4166253838ea0af133c1eb83b8a0ab173c2d19053837e06f40cc8f09032d41462d78198a09f0c9411c504d8b5e065a1e3c067078d412e01f8192a09300e41bb80e910c24022823c067080e0242822c7710f1d3ffe020840d0121116602a81cf1ffd114e229851908b1410e3168670a08309442ea8f669dc30944770503f86be0b7a24cc4990d0603da7fac05d1fe940f63c38156a07715843cd880ea073133c0a08d90a06f09a415250358bb206f2819c2711f7540c610885868133026410a4f9f88563e7a817c4cf01d21d82816c361065d40ae2e98f5ea0531eac3be50278cf6402a083c10701ed40962cb838e9fcb371c2688dd09fc70c6c1724fd78b9617ca7dfc5cb200d3c067808dbe8fe312f429184508fa71fc43e944b989723bf27d9c06707893e7623989ae9f3711cc44f4f8f8da61b341af8f8d8ab2058a7c1c42101413dbe3a487969e6f3cdc2c78039104e3d241c74f378b1e179a795cfeb1fd93c066e481cd1b713b862ea81bc90c31dc400443c98bb60f2242ac5331f0521362ec8fbe8ec301743b0484786823b8241fc3431fad20f60b78f6e90470dfc812482186fe3f9240fc6d91f65205e37b8f8c902b1bec7ce480b8aa23e3a404c46f1f35201e29f8f2a8e1b1bdc386417982ca05e20bfc16502fd05f60b2817c87170ddc1c5439186ee0e42402c2e91e0106a60b381a887730de41dc41a582ce0692393c6f90e4d1cb637c872c8e531be439447258df21c923f9c6f71e6d1c2637b87088e171bdc385472b8df21caa3e6c3e91fc51e1e3e687868edb1f343b647bf902e2052103c7bf040d1d363df874c8e93202c3a447df90161f7a3bdc80b0ef51f9641e87e48fc320f43f04799907a1e623b4c83d0ed11ebe42387ae8f3721543cd474790aa1d1a3f1c8550fc51eae43087aa8f6721843d947f1907e1fc2246c84d09191d0e42687428ad7208c2b547bb904215aa3dcc81f0ad5144e40485128f572014289479b900e144a246c7f309190c663dd83188e8f1ee418c42678f56099a103c79b040d00263a380088e871d0c00447498e9200223a6c74d00113fb602f8fec9ff70f7c7fd4fdf87023f7a7e8c16d1fa13eee37f8fba80671654019471f8df61c7a39bc37f0e6d1a1637f8684842b05c410a47358dfa1cd239cc6fd0e711cee37e873a837b05bc0de41bb82de06ea212c3830849066e0b6819a833305b40cc419582da06520cbc16d032d06e60b781b887530dfc1d443af86fe0eba301c7010c051c7637d871c8e371bec38d47198df61c621e4c381079109d60b9827489370e1424d419382da064a390c6fb0e413bfe1a28efe87570dfc1d543a786fe0e9a7b4c06f1ed113962eb84e480f701bc03d4f9386c23e4a061c6fd01853d660398f589ef70dfc7bd4f238a863c8a812c4470755408e194832505b908f60908024846f08dc18f823ca04310047ba501f80ce3dd27f1c0391fc540762e98f749e130d74784500b8ba2402a42fc85f0bcd3da60b782d91ed1406e0b782cf0bb206ea6ccc16f1b3140662569017901e1fde42a87f69fc70ddc2c78fe2a02b00bc042501382f63ffa808cf1d06d13fd61bc8ff4a01f17641678f78871f0ddc1c741a782ce069a806c349065d402e39786cc838301bc0b782d903810b360b782cc9fff00ac0424ff5899e0ee27a3c16f059e3d1a166c2cd1e8d3d6e0368f5e854316ac1504d998bb23fd23b1c0731eb505ee0bd876289c7138c7ff44e5870201c427283c8823b016c08e484f8a7e12fa41dc54d1b3120be427882e8f6f21843db83188ef31de441d875ea01303a425380390201401e33d86cca00b0d2415243c78702173420383c6898b05bc7a344c18982145c26245c380be170a1d6c37f07593b462b886cc8eeb21343ba45c38b863fac0b38ed0a00717d43085001898e1b427f5cfeb0fbd1f463e8884f0eba0212226c053010910fe226843f0a513ffe27085289ffb025c0694ffb80ae170a16bc2d305ae0cba40ec84f103a15aa0dfc16f037d3fe62e683ff0b4217ca150c4b905421ab27fbc16700aa3b462e28ed09feb0b3c0df4ff386ee00bc1c74ff184220cba7d4c02f1f513fbe0b385c5057e069a7f6c1670b8e069a03dc5cf00f5170e1bc85c3099a0ee2415c7630f7e20ac2f34feb90161e5a7f4c51f089d3ea61bb8597094a0e3a277c38108023ea2276c4ed0a3a13ba7b5c0731ed5)) (q (ReplayFast.packedGroup 6 0xdc28decbd1067248148de920d86e23b0417d82f1168a2a6c5d3920b8356482613491a8a40f032c124520597a20ce41738371237b1f0c78d8eef2166300c77f844b0d0e2fe424183932379480e1a38181234e0ab2900c523089d47fe1c9810d098147f62258bf8a3f706b40fb51f986a247de1b791f58f863c6c8f851f395ee47c629e913ea3df472433751ed84d247ae09482dea3d30e4c26051e78a7a3cbc89f51e58f86478e777918ca3c30ca411d4293852608ea8efc0f91e0947760ba8222a3b709248ecc7a30f81475e134903ea3ab023c0c081fca3a7032c12151d1868e063c8e7c20904694726325864f0b0d20ee37c883aa323150c8e442c787a60b1a8b8c5bb2321457e19c91708f2301543c84f0f8a923c3a88dc3612235096e043825aa1a711bc8af4ef98aa63be282bc34721a511661fa845880bb017482b505980724162246c37d0919099e0b58266840f05a410351cd868245ea855c3592155472e1a291a2a11f017c84750f18a6a43c27d4c3eb1f51409601c90249cff39fc36c86e10dbe39f2826c04d2099424e0f89092879301cc1e44fd1809a3f428e4c6fb087214a28e3c3650caa06b4799510fa21e08828bdc53b22f5471629d836d1e3a45ea8e1c1af00c207e2867c3450a7a3c6c7778155219e3bfa8e0c349021a1a8c15451bf83563afa855c551215546f622784530a46028c26180f902a146ee19a8368a37314dc89f444b8a76112a8dbc54d0ac146d68d985870dfe09b478350cb84d6432a8d9c1ad0c9e3cca8d8c5490a661582430c2ef06e1025604a803110c146be2b091ad9af21ca2787c4f31e1d425e1ae9096a35715641b38738a35304a41af82daa34f0ca418e81810469432e12a8259012e432a85cc34721720a9a8d2c3392165468e29e8156a34318b411c4f8d8c661c7a225c0ad02ad0c661b38f8c85670d44100836906320acc121443d887a112c29442c7805e163c2dc80850eba1d6c7a48fa3071e13d48c242c5858e0c3c16246478bea191a2cdc5d9037d00ee01d859b071d217e1c98418834b217c0d24fa18076166c7d04e8780363a1a8cfc6c909e146761fe919a9ebb3d74385519b888a3dea118c0450b5208c40cb5199882202423b0c4cf0ec141162cc82852089465e01e8090a32b01b420b519389d63d7a3e9c7d3071946462c581cf0bcd463e29e83450e15418e0399062a31b14f438550e98a7a43a28c5c78710ba1c2a430c86102011f6626787d8823b171c08e5189860607d28c3c0b51369461602b83b8a30717ec7d8518186fe0e0420a517f83a202123c8c1cb010901fe03f8790a2fb10041ff81f8902b15041a48814a2f702d40ab517983560c040fd5177821a0c0c0a751758c3218942c35173870a0e0427451718a6243a28b7c1ad0bb945b61b687b58f6a1f128b5c7010bfe14a209cc483072e106209ac135027200928b4c4830c52150c2478393228212ec2b38f90a2cf153437c85330f35459624784bca2c7083c12c516186fe0e0c227515f8a5e10d28aec6230c2e161a8adc69b0d42161a8acc54d214e455e6bc85609df308040658ef8a2ab15e42b686aca2a7106420985cd1ebd3be61ad86451df14546299913ea14f0d64853514f8a6644fc8a6cf430ac1452e23b854b229314cc89f91479e86158a8a2c56501c21db63b68818a28701f407251418bd20eec20842278a46147c2754223844e0c2c111513f868202ac0ab513d9c1e38541f58cf0a27701b4278425b860206bc0fa425784b60c9412b48178a5e431440b51398c52113a89bc4890f5544d60d582e0a2631944898511b8d92446a5a5c2f705e22d2a899c1ab20460952898c3650e7544be77790aea25b1914124512b86d63b9c3944ef58d221a4c5ef472d8c8a3bd439651298f46090a893c5d90375449629887f2a247080441f5121892e03da88fc06b037144760cf8244a23704c416f5119867605dc17c828ca22f09243d48466a19f03e48675089840242223dec6f90d6e09843de872889371a0424d5115908a3bfa77bc0c51ded444e2d48194a223067c121510f862a0a22886c1ab04a9442e13082ed051144263d18248a20f14b427f855ca14f153485351058a72205a79ac6971e6910d620e8434a20713d434786f0a2031acc17241b383663afa87fc7490f7543f636086c721f7189c30d8586a1af154486b50f98d0e3bfa87bc3550e5143d617a8852a1e7217485750f1867e1a5c38447f5891213d435a84b10fea1ca2877c20906ca0962876c5a707591fee78c87088eaf0a2c3ab87faa1d706bc16d50e986d63c0c38550e7897e148c22a50e5833a0b0279ac33f1e6a1c22871c5d503754386328836504aa01ac12c50df9dda1caa85ac1752169437624980f6a1b7071c6f450d98f0e1fea425c7cb1095435e35a8728a1ab1c3c11a50d383020a9a868c48f09d13f163948fc50581433e34382a8a19b067c16050cb80d60092864c68f0d222d92863c62b1e95431642d87bf0ab9430e27c8564a183175c1e150bf8c8a1caa79acf35051542f677787f2a1771cac3f68466a1730ca411a50b7864a08d285ac0a3046d42ce29a868f0e1142c62a990a8a15f1a3c77f50ad9e521c22432c6f10ea2219226fc3b309bd42ae35e8728a1530d64853c6b70e51428e8518432a14b03fc0ac47a98f521fba851c7e50f0542862eb901ea13f) (ReplayFast.packedGroup 6 0x3ff68d191bd05a23ff48f252678a7e0e4c90084ba90b314e43068858a3170d0c29e918b23e12166057910510b21f9421a51e595aa0d0c8bd8bbb0a7a47c43c3885d0e1242cc34391ff178545ee1a185390c1a1c2c42d878522f53ff68f28ffca4cb027c04b8450a4c71a1c156521f8d8e487a930cf5f082d1d563aa87c8a4bf09549218258a4bb1bf43a585290bae1a0427086d2a207083c12e50319e4e40c41974ffda37a468c168910305ce0bfc0a1814d24ba1cc418c925f0826114c0368ffca4bf0ce48c083690f863c6c398839323e2494a92ec4830e61496e0658b14a3030d4c8c05103a3460c0c881525986722b1c571925786a2486a929c339158e2ba41a88f192349440e8de91a305a2440a925c06d0829491e0358d98a48701ac0df51038ca20d9417385590e96050c0b180d11b320954194831f02e2084417f814d02921cc424186710bda17a488186d3244f45cc2c351038cf61afc156904d22a5404e9138a428ecf3c741b8473186720dc43e18f1b242a47c45714661948620fc54442d1a0260b421ccc19f05fe2e32168c7310cc2494437e83672472082c2ac873d0186491c59180d300da01ac16886710bda17c49298a73171a067c6f58de308ba3792168c6fd06ce48e4105924701a601ac030846d090619ac92d8bbb0dfa0d9c91c820b01a601ac0058b2314e6495c359836705ce0b4436486c724961d9c5e4818f07321d448818bc28cc3494437e83672472082c92380d300c201b4330865f0cc6105a330c6fd06ce48e4105924701a601ac59191ab0cc219dc2f685f124a6490c5394661a48e0d9c37e92390416034c03580610906198492c925b830207e292ccbbb0dfa0d9c91c820b01a601ac0058b2314e60bfc92bcb8d017a067c0568d3a8e63404c398518186a22c52809d18124a2030c3328669068e1bf41b38f270ab2404c39e52559d0e161c01080d2a027053480985d7082d494e363924aa3034604928c143063146061a386fd06ce3c9c32d91ab0c9a197432c9013829a460420b90fb00da1afc7af4e3b84da0cba1ccc3990d4a16c26cec44b17d936162b8856d0da51e368f082ac8ec320c43c64731a48e1cc40618d850bda17c42f4866b0ec134fe1978f27041a161a3b0c5df05ce0dc43e287510f8e1e643b487c31dde3c6c3e087a306720d1c37e83cd0ab20d9c39e86b32036050c0b180c5249605240a68d9d247207fc10580d300da104c3b08393234a2cdc5cd901315211d861948347249e1bcc3778687055a05d411481df03b6036c6998d311a9234fc07485c10ec136760628de51c6a38ec6ce80e11b02170405180e90472082c069806d0ec238aa925c3470dfa09a4360832f0416083474380d29b0b491c1a382e70ce211b46c282fd030208d411b83250146492c76087c70ed2038407280c500ee0c640fc8559205f01bc41e4d858ce2120c236924706720b9c1e683710f861f1c78d8769068e15641b3873d2036050c0a48163018a038407180a3047208dc105829f01a601b49278d85039e49446f64d859c8638bc6f48da11b0a171c8175251839e1b946f3524f88962a22809c35322210b461b38559068e1bf413482d10d821b1c19781630416083406280d301c23a1c051818f046d1cce06588f88e63404c32f86630e661cc492383470dfa050c0a68163232a105c147806d065e493610580d2a027491c17386fd0ab20d9c80986611c820dc491c87c30286082c78d816301a6018467f80db2395404e8d59247079a0c0c80d8df11cb2394c0a18149029a36946c38cff00b6073c8099170a4970ce458a835106da49263e18f1b2395491e1a386fd06ca082411a828f1e0d46567e3919500c23f1a922c6810b0d490e6f8819f171949061818a72a47f018418c523d80ca06e28f2c60523c9091618a8244a4770e4c2274215813a085291cc347046a48d6147832ea46318dc912c55906ce1cf290ec6550b0d47d6147823aa34746f45c08b5f243a468c9128ab924622c1c8fa8ec0a4632d7c91c885d0f960dc417d923514c217c491852398c0a2d7c19c918ca44b181419c862d16e214e4385885d0f9648947608b06a44b0d943288f33246a0dc290fc6c10b0d468e5c091bd16be0ce48d18b071d821f0c77790b316ea3c6c9128b5f0672487c8d1d1a3157220fc5b884832442298491bc2fb244d468e328836506723ccc91a83710f863c6c77790b316ea112c5b884830726114c05191a2a46b0bec1788b5303562982919c1ab2463023c0fd522f815e10d62388434a45b0834834521d970246f490e860516be4796173833923ca0dc2915c3511e31487690e8b80a4533bfc07c8687098148765af82e7243a2ae4913d1f506e1488632885f10ce148765af8339243a2c1c76087c31e363bbc8598b75244248965b884830726114c911c0a3239548865af8339243a487e58392171d814876328820906ca0954870921d1b3215643a5521d85ce17c40d5867116a6120c1a88b7124370db490bc7c3242b3c6c225520d8ca641a28decbd1181a2e0c19c91bd242e48543e1920c907f0ce4882883f10ba0c4490cc7cb06dd485e5e88339240a1f0c90acf1b1dde47f429f90af1805484e1af832ea42306048d382a4a3c7083430151d3847607fc8e951bd981a2f448de91e30f864814906520f8be247528f1c60517a20ce48f1520585ce))) (q (q (ReplayFast.packedGroup 6 0x2a5c17791f6a4ab2e9c5f48a9b05de067c8fbc07d03b11c1e1a381810e0d3ba62fc920f0e061d0491b8e208e670ce495b836e8bf317e438182770e46198431b87331dd209a48d48129033a0c6406292bb210b0d4c12591d91d813ba68c0873306723ba406591f715553ba6399870304ee1c8c33092bb0bf246043998637040b0ce476087c10f861e8c78d8eef242a092c12492b302ce068c100820511c614f477f8ee90e151cce1a392af230217e43999085162a14f419c82f106da081e3e18207254d1cce1b386fd0bf21564062873302c63e64934926d02424a2c1a3832f054a06347dc508586ce1bf48c0864d0c9218dc19c90851f320dbc11dc3471e4e1f043e187a31e3609240ff832f04da4954911823aa10b460419c908506ce0d1c37e91810c6e1e8c12481ff065e4a2e136864d0da646ac32d928a8bf31c0c13b87230cc217e49528269244a46a409486c70d8206740b78319252603140c492bb95562ca495cc53d23ab11d4423418986720d4c8948ec10f821f0c29e87a31e363bbc867921504860554384870b063e2b8c07c86870c0a41a4155818923a94a9695285f8a56f433c3e152af84d24a6a2fcc70304ee1c8c33085f923020ce41b787c31e364abc06592b4a55f460419c836f0f863c6c95992af256b47c455552b3a3e22b1a957d22523020ce41b787c10d664a848c0833901860dbc3e387690f863c6c1b38559244a070417892af20254ac609090dca55f4aa423a80e300ee4ab6709866b03f54aae23a83b308c94aa68f88adc8e0f0a9415591a70d0e1c1a950c7b30f46067c17792a0a4e306040fb483780fa17940ef45f98dfa15641b392250382460419c836f0f863bbc8c6918106720dbc3029271040f1f0c7778f1b068e085c77f91cb08964aa434680a50bf2081c41b8610a4072e4c23a853d1dfe0554071868701f201f49018a68a4e30ce41b787c1068e1bdc95581ff065e49c48d39236a4e30c5493852ab86720dbc1a392a98f861f0437b90cf04be1eda120c31504820b02953ceef0e154a0e1358f06a3cb14f41a2883f02a9468e06892829ffb063408482aa907b198441e91e5234520f67fe91a3237a20f492592a4a52746a4094929303794a96134834725370d8437e91a902520cbc18c820b00d6034a41ec6611ffa468c41e91bc907f3cbc77f483d8ab20d9c41e865125361d2a41ec3670ab22e349078a7305e62c8c0cf883d2082377a41ec3670ab248940e08dde8cc33ff48d191bd0cc220fc41e52618f421e0a929c62d0cd935ce0628318907b20f48c0833906de1f0c78d91f124a520f641e8d7324c148de17d9236a547469454852a1a19a4a7e18a8242a523469477f8b370d0e47fa947c44b172d4a362258b30a4c34984332928ba3020ce41b787c31e360d1c948526186ce156491281c12302483c19c836f0f863c6c930844b2519498624190429ae7460419c836f0f863bbc78d87c10f46483c1a386370c9a1cbc32d865f0cc6498418c80c51ae64a2c12481ff251d4a760c68fbc9ae7385c6b98e1ea4c304ac093814124c135ce36c8efe907b030c1b3864d0c9218dc8d5920f0dfa0d1c79391811c424a2c065883d0bda35cc940c6d324aa3e626b9c33904da19ec19782a903fe03e412487a51e363c1241ec0c30c9a19248d583670dfa0d1c7938d73250219dc3168627107a4952940c0c30c9a19248d584830cba0d9c37e83471e4e20f492a818f1f82002c7e3483d868e0d9c37e826d0cf60cbc15482a70416043483d883d01a549ee0478416a4e3386c6ef82410f6d475693d8587040223e211dc3470c4e063c11d512986a63b0410091290f8120fe13491a906c204a416f86c7063201ac0de85f123aa1b040b780d30042027404f809725024a7441f929f090645d4229906924e14a7e29e8ee516614a7619c8aab1d821f0c7779215234a2b8c57484831f294a062f8864925023ec2938c395243d49660698318a3f3474493846618cc246f47fe91a30ca20d9419c92252536494c8fc883f172e120c8f8918b1e3618143e1922106e20bec534525386722b1c1a882f106de496492987c323fe3bbc87c529b84123ccc2ec920f24bd48de1788a689cd70f2c7354661a37a3ff433091a2a4673c741b751e78a7e48ea472c5f12465198647291e711ca492c13491a5235206ac33090f923fe48dc548529985f61d9a94bc7c306e1198639882fb0cc149261c9845291cb194491286c10d8e492c94b88e515c618941ca848308a648840518a4305f649241b8529786724a5c42d878508954a5e29c8269067246943848ae90d0e46a408681ab252b0aac82684c0a49709a41b286fd1e0d48be32880c28c1b14e4306922e8e0f181438348e586ca1bf447088e515c649ec8ba9285241920f6044924b24d907060e0883d252701ac18c5041a08220f40378162a40f08049035291a51e0ca4867528fa44608e2946cb9716624a1c544528b949e0bbc58a528983fe0cba943c19f05de377a942c329063e40c2941c0cf00494a060c4808f03f949fe08180248d0b09b4342527d86a20dba93dc8e111ca161a93cc0c501c549de3859275a4322172939c36f0f863c6c0a8527184120d1c799825920ba08d40b7809700d606040c690531e0e15ec937c26b004949b62ac812702c549a62ac9268a4d70d1c7838f2704da161a934c13d02c5) (ReplayFast.packedGroup 6 0xd1c8c08367018646ac79386370c92193435990cb0c561c6c34d86a12501432e1a38b43066e032c1b487c10f861e8c9508f1b04922a6422581ff03022fdc3168234897346040c484b9174a2e9c1a4873f066e20541b78b9b0f8614dc78d913f251e3e3456344b9a302062417884b906e21f043e18f1b0f3e1e3c71050bf866e112a419cb43240e2bd23c7c7a304ee0cdc22590850e7e2d0c57a82011dca46e405582210a1a054411285950f6e00dc13181010ee220cc3c7860f02fa17d488e5085981a2bdc5fc83490c5246e42a18c030d461c8225cc2f109723882809cc0d0c561c7c19b91fc8973062417883710f8e1da4809920f210a483c0c083470c561cfc8d390b917d20a9425c8147227942165a18be7019611d494c80e2a0270bc41b887c10f46460453f8c0d15362d140cf80cb048607fc19b862b0f863c6c1a3844b17f23c8c3518c030a6e055c05182389dd3089c22a4a7f8f461cfc54c8b43033e032c12592a10c6e1acc912473186aa0db43e08eed2161198658a81dd8aa642fa0c4c1dd03120b9c19c835506da1f0c38187230e82198453f82070e6129fe0c481dd0e061c8c3a0866105ce0ce41aa836d0f863c6c3e08eed05fe494c104862d19060d8c91c466185ce0bfc181866106720d541b687c70ed21f0c7778f1b0f823bb453f90852286404c9598ee90c5a4a3a842d0b124b53ba67768a7f0672450c809920294ff42c4534466186060b9c19c835506da1f0c78d8eef14fe0bfc87c86611dd24a3c94680cb20253ba618182e706720d541b687c31e363bbc53f87c105fe43e43308483252247a48e58ee901aa035c0a68d20a027067c32290849dd30d548d28b9b10c31adc95046618672493c8f492a283bb1c0c13b866103120bfc18181dd10c20b9c809926d251603149284a7f9e360ce48ef41dd83120bfc18181dd1dd208ee1b182090ca243849128d991e65077638182770cc2062417f8303067208ec8c08b4517d22e9c3a081dd153508ee11d80c3029229fa11dc3670dfa0ce417382ff23020c0c1b486370c9219340a18319018a08ec8a14a7f86ce1bf419c82e705fe460418183690f863c6c3e087a3068e432c19781ff0416050c18c80c501a601b48a182490c6e48943598a7f251e4a849275143a302293c58a91bd165129fe1a3833905ce46041b487c70f863c6c86587c10ed23bbc359872f14fe450c87c82aca2870a7c0c78fd7208611b4071807d228614fc9514a7fa30229fc5c9514380fa4a8c25f9143091e2a5a8a1c3b309f638b253fcb29254229fa865c34706520a3c9118232825f04bc1de84ec9b5b0c8c19490ca840b11d48a1418983120ce48f98355040a09a41b787c11dda0d740948daca55b41d4954c5170a46115a92ac3631f3108168f9820506aa0ce41b787c31e361f047769253a1624aca8dec475237947ce0c49253241647ca925c1ab235147ce102833924962e9c92a91f2a54f043413592b0a4970624929870304ee1984102833924961e0c78d87870f421f0c42e836f234a0c441a88b9b158e043477f80ab0d0e0884952c1750555492e917926d06724acc1a8836f0f8e1da4178847524964a6603b8e13255a19ac7b58e1707c23842936c33917264aa492ac3512465494e38182770cc20814929925517d22a6c8f98af700fa1e0c055876908ea039292ac1290632031492a926d251701f423a80e30ed21f1c93cc2fb06e149b694c92a8a4ab290c95c8a7ea4a7494c430ca9b174e47cc78e8860a4a748dc1b890130f861f1c78d8769255201f423a924b81c6031467891f782820c6284fc17324dd3ba619c8a9b174e0bbc774835120213ba68e5844b01462fe4316905c840b08140c48355047e3ba26d6c2df0aa6427a383c0a30bf31c2c79791ca840f3bbc78d853d23961c2c051860520b9081638182770cc206241028be9068e08fc774834f06a22e9c0948269235206ac78490cf1536148423a876500fa49e40b14205831219441b28f3302de1bf4941820921de0d1c11f8ee906a2492c494922523463c1c2ec818d04da43ec11a41898bf2081410383390e0e0d541b787c31e364ad419c835506de1f04776826906be46a4094819d02de0b7c35985d90e521c9c2a385510c6e058c062806b225206f457786c303111c1e5a28ec10f863c6c8f942078bf20ce43838b4506aa081a383c70704091cce380820d065d1c1e1a9834704d21cca102c70723020ce41b787c31e364ad406587070bf2460419c836f0f863c6c8f992b30f821ecc3d187030dee1d0417882050d6e35d4120815b0f6e090c15d8daca37b0bbc03e83690eab1d5407141dd81960bbc0cf807d06d21f043e187c70f463c6c3b487990496112c07181dd0c6e2fe423685df24a51c1e38391bc847b049c11e51bda3023ba619c82068e0f3b043e18f1b0672477c76087c31dde3ba406283470bf20ce438391bd21f20aa4155832302ea3e6492d8ec10f8e1e643e18f1b0f823bb48558a9723960bbc0cf80d503b146f676087c70f321f0c777870304ee46f492a8eff02ea1a1c1554ee9a3020ce4774820786de14f41034ee986723b043e18f1b23be3b043e387990ed21f0c7778f1b0f823bb41a385f906723ba438390f91ffa0aa4155832302ea495493691f7251e18b490151f7a1562a5c0cf91f6a4db3e64095814f24d3018404851f797c6)) (q (ReplayFast.packedGroup 6 0xcdc8658e6a858b031c19b84b906aa0dbc0c482c50a0209a43e18f1b0692432c15281292352078c0a74501869218a42a187210d461a1c19b835506de1f143a887c30f3e3c6c3e08eed219642149398f5321563b945748aef05e21adc09586f10a02386c0a742c5818e0cdc0c484b9058a09a41aa86f906de1f043e18f1b069218a42a187210d4224a486582a5032e413417d803f008a114c6788d3d090601f40558adc858b0d2431485430e421a8c1aa923724061f043e18eed1e361e7c19b91f3210a3d4c0cf81d99bbe1adc8938e1e818f184c0c483490df612e431592a3018e082411a828f01df0d8c78340c78c560bfc18182e706920d5430a83710f821f0c3e387c51dda1ecc78d87990ea20cdc947924f251a42ac35b819f10c2433439382c5018e097c0b580ef04ca18ec32081190eee076415686870dde178c40e844b12c90766173834902ea0a7c0ec872101aa150494d52a3831218ac30982ff09723c8c14f86a305ce0dc43e18f1b0f823bb41aa8337046e028c94dc15724e7141c29b87290d6e2e6a8f9d21714d119863bf87c28c270624315861301f212e41aa86610972062430991f304d218ac1a486fb025246a41af82df02de0cbc2ec820d20fe006c035915b02c6145439051f9814605428f9c62b01f20d5430a8661a4a6028c19b92728c2b48dc08680f906aa0dc43e087c31dda3c6c19b86150d6e1ca428381548c2b2e6c29b81548c27062437d86611e1206241a4866104d20a940c082a90d421a6c37d91f28ad318542b486128cc319848fc8188a5330cdc94751f984120d2437d862b23a208d482e816d031a0d8c783826d052a3c8c8fc80bd00424722330c189069219840c0928b05494a4678e8852a51718ac8d3528184821c9a90dc3372435198625c923706e21f0477683550cc249b61b887c11dda0d5490bc6b7242d21863e18f1b0f820d54430924e8c331864834525d821a0aaa92dc0a324a547861a391e10549342606a8d08a4a7060411b52238d663f720c4c4b903120cdc1aa836f0f823bb486b8c070256485c35986b7174a40fe13482ff207d485e2a98728a40f0cd493e46558caa1d2a902c20101560cdc1b78ee50f8614ac3cf87210c0a0892901c37106de0bc419a8ac6a3fb48cc8dc51dd86ba04a48d4832f049a0c628e9c33706a64716919844aa37b3c4c7b6513d830e0aaa871c3650caa0954820c5d9244939ae78d9041066e112c3cf8349237a2b8c35180ab1cd5432e07c810d02aa054429b80ab15d1421656391b9173541062a1854123793d4e1a48aab015646e40a88b3701f21a8c735c721055618148ee41c1838241049124e1b811e2b7253fc6a323d124a65278a43040246e43db8a9104be4702419c3670ab2438c0e092248f1f485c1b8459b8b9e385a25cc189202612e413482ff1c36166c784922f181a2bdc1a49143015602fc09491bf15360bec69e44b9831212e417383030f1e20cc4948ba715ee0d4419b91c523763c748424929860620cc91782e70e7e0dc419b8ba515ea2a643e187c706a202ac8e28f1b0ed23d4c0ab8151237214ac07c8c010ab2050c0a683191cd603145f3807d01b920ce1a3820904763034315905d046a028c14f87210a560cdc0ab8f1d24091e3e25c82e7031246044948fa50f821f0c78d879f106646043c78ba50e7e2e9a494c4b9060646041738189068e29fc89e818909720c0c53f82e72026474c1a3862b0e360d9c06190cb1e4e1924326892922b5474e8658ba494ff0d1c8c082e706e20cdc3e087c30f463c6c2258a7f181a2e9c5a28bf9153618ac791819f0d460a7c601853702ae028c8e94a7fa3021cfc53f8ba4a0271bf437d8c0c8b37386c25c82690b36404c37d83492382480c1b0812901860cbc18c86490429404e2cd8189097209a419b91fc8b37386c25c8269068e166c37d862b22861c6c8ec869b0d4247ca2cdc3470312166c25c4e1b897209a40c486d520263c2470d91c10e7e2bdc60191b91e361f0c1b882fb24962a6a70dcc0d15ea1944055911b025246a40d991bf063206d47af8a99018a0bec1b88e1b1c221f1c22e8f1ea027062419b8269202647f48e0873f24072d1457b8c030a6e3b928fecc0d16862bd41a9820106de1f043d1812923520c640ce80c50485404e0c4833704d20d1c80991c10e7e2d1460183530a6e0dbc3e18f1b089605545fc80f91e460a9434d86a1030247ce09491a906be0cbc16f85d9041a3a1c0de5013868e166e134929b181912e60c484b90b362e945d38dad8ca21cfc061459b897206241a8859b1b5a404c1a49143245e2bdc5fc91df85e2447619b91c4a02748bc6064dad86a20d1c917901305e244722cdc3510972062436a833705e20db43e187c71e361da4225859b210a1cfc7a98af5015646e489f8151180214ac07c873f0ca215646d680771cd62f9c03e847525322a62735c6510726120c7b084130a4649726d6d22501ca0374062846108be39ac18c459b868e0d8c7838f2704da166c39f862b13322fe48e88f25239202e46d6459b86c608246068bf70ca243843168255244a469c2cd51d9869206043158fc1234e04241524833906630341a48815228646f2419cfa5018618dc4198349102a450c3e18f1b237b0cdc6ce844b23722b8a8a1c6290e3d20ce57a883323b246ea89ed013223b0cdc80850cb8dfa) (q (ReplayFast.packedGroup 6 0x46f441e8bb1019647528decad516460804896c35b019644b28d3c53f089d43e62ab813b02c543ae2eb86cea1b70d5c1ad8ba6a19711c44234d9d868246e46ce50bb8bb21b3a842c78510d13d9e134911a907f20fc8f84f59a4c2088278bc1d31bd11c363c3870c9e0f0854197466d8b4a167c33646198c921862779c515097939ae292851b097937862ac8f1299df17246774cd788e21d820d9c605086901be0d9818100de0d1c66b8633239e01bc66b80c7128606cc319830303020d1c9459253054a08d478b80b902060c947354cd780de06cc18191d892531da43b0c0cb01c11c9e76e80e48367031c0d941bd837a372486d8cfa837b335c0e781d51b7106ce0de81b300de082431583631de5192e2a990ba837b29cc59181b305fe2e340cf835700de0d1c315864b037a3e32325ca7316460bfc5c6819f02920d1c32587210a822f0c3938de71afa12a46f6464b94e62c8c17f8b8d033e05241a386a3053e2f0c11b8fc1008e1c9c6f38d7d094e3782168c76102fd06f639f82d0836706f403786fb1e12192a096c12d0365192e063893f128606f403786fb12524a0c1048f071ffa468c32582589e0f031c5c68a73037a24a4179820900de1bec1a38f07052a08d43878e2092530d8c0de41d98df646ac06185590ba246f20dec1d9018e29cc59181bd241224a45c641d986be07627a9c0d519e107667a9806f018e29cc5c68b23033e1cfc5e882f303b13d4e192806f068e3e3431582350472063406380bd14e62c8c5c68015033e0bcc0dc8dde9e2f06041a391a7046a42e4152820d0d361a840a381f503fa173c7438f669de71bec91c4db799fe37c40e38dd299af338c0e48cea85970d1c35086310e35081e056815280df081c1b1806e84770d14225406f840e0d9c10380c70476335c16583031eb22e3480d81b900de2f44276874117921adc7588db7099e3b52419cbd10e8220ca66bc207064642141a38cd70302415c6b3c2a51a5f31643c3885d21f1335e0638b23047606745e88207210a0d7c5c6923d2195316607c86bd868a3c12168cef317a108ee063820706be05745c68d2f06062c8c539819f0196359a103c0c705a21af41038943127e3d4c11d42078d7a0bfc10348338d6e3972103c0c717a2031c1688553171a081c84246bda10a0b4487588331e2e1af2419c0c721d624fc4a182d123a209a40da81ab1e1220cc53986d5031e335c62c51d1818e2f44875893f12860b441049085171a3d4c32584c524be17648e84207840e218c85451d1a3a23bb48558bc923d704ac27650eb818e250c49f82d10c963cca7a9c209068e06047a98234a0ff1ad45d048339e121bfc38085868d7b082437e90e31e1241fc921806f0631081e1a28206873309a416d42d1818e1af4168830310650b460638b230d7a43ac16883991be10b4606386bd164643ac842874105a22ec403e8d6d829a0bfc6b68b8ca1d7031c92086bc9ae3018c91f4615868a18523d3c0a30f4d17e61a2853d0bf135b60cf8cea8e1b2174386470790a23bb485546bd818e34bc0de86bd03620d1c134873320ae0604063893f12861c1c09481fd23f20b7a35ec0c716462e341ab8d2f037a06040ce81c10e0e2f440fe85cf1ece01ac03781630aae1af20ded0eb1ada09a4591819d037a01ac037831905be2f4435990e6837b09a40de85d923d535b65918a730376447c2e780cb1ae134be0638d2f24122e32697cd2f030207d4383c181210a0d1c0a38707054934be0638b23018e24a45394ce199c234bc06d8d6c99af0d1c66b4d7199c235c46b45203981e31bc0eb8c78a1d748f4032826921d5035e6708cdf01ae33da6b8c1d71ae147e633d859f0b0d3c5e0c08347068a1c1c82b82a50d0e03e477f8f2f1e091c1e29e83450652469c78b86050e0d47ce2f58586a3a314f41a283470efa214478291cb21f21c2c07c80a305521814194823899df172c39e4929833e0bcc6ef483385fe1c9e5c6892917921ae45918b8d06ae0674419872717a121864308cee99af063c2cf82a698b3325c66b81d318b146d62ec806b037934266848d50a1e70d14782878721e5449e1ad90d6a1d706f42ec814105bd439e1ad87268d7b2f2435e8726a1970d141ab881d0e4e1e9435e8f1b17923c1409580f9029d1c9e32287269de7207477981dc8f4f1e148e547278e4e219c3d3881ca10b031c5e74fc980ca06fa325ce1b0c96193c8e486ff24d53e966a18cf901aa35ba7a9ce1b0c3646d2772c1fd03ee01947e44e6b9f7204dc8754e1b8c4e4742694c3630ca2438c92f481d8c8a2072674c36f0f823bb40ee45398a7210bc3854929a24e3d640dc806f09d9218667481c91a512076065824a8c2b3c1477f80f924c5184e07c91f88a0314fc87341c18ab20d9c0e044b98f863b02162c3390e110626364873c818f031c19b84b906aa0b1417382ff1f4a1f043e18eed1e36062494c86b70e52141c225913f15c506260c480c709720b1417382ff0a860d547d287c31e361f0477683490c521c843518612858b031c25c8189058a185419b835506de14043e14615866e0d241aa85430c521c84351836f0f821f0c7768f1b0c2609a41aa924b069209a41b787c31e36432c152835d0c52150c39086a10d361bec0cb8013206206d48d44613a42e4212162c0c7066e062425c835506de1f0c16285019e36) (ReplayFast.packedGroup 6 0x7e2969c01d001e02f2968c33325811dd619b836e823f18dc963411b905a1dd4001c11f0006046a967c1290a86155c2478fe70d9614a420f8f90a38b0cdc8e252cd866e33a26b6c26105d235b2965cf1b23793cbe8de8f2f21e1206e6ce881aa59305b40b781f6a58f107423884668ca703fc3294183830602e411b52c581a6058a961c03d017909f6428877d067a3c1413e8efe9eb31be435b8f58a5830d5495fc2f706d94af631487189edf0de47b752bb8aae3f9a95cc35106aa2e9a95bc76b06e135ce0948d72a56b08743db52b386fe0e0c9318f54a55f04a418c52a58cf61b3a21ac53b086906261b08188a54703fc349828aa53717342c3485f8be2217a125c68704954a6600580d2a1f30d7c87c508f8cf64554367427b84f608827b7c05f1ede423a8dfd097065246fa947c7a522594a362ab813b1fcd36761a28d9ca51709bc8df528986a646ea940c493092209d2300c3512375093e127860084f30c5413c8220a493144426c50e58d6643923a6c0fb01fa1d32188c1470831092e0ba8288848f092c18882469e533c8479490d6a43b120c924520ba46e148c7ca51ef8f0e2174790516da2da20128e8c2851dfd46f619e853701fe055279ac53d01fe3cd2828c3450a7a3c6c7779050a1b71a4441f507f8ada1aa2828d1cb1e5a1c2a7a9c04d20a13c563c087af050d367678d8eef1e0a0a0c77f4d6d86d23c541444d698b3e1aa2670c3390e1b46f41b442eb85d62d4c17a8b8c85d70bac1778b5e8ca73cec1454641814614f41a2870d2395183611c8235008a41822cdc38506fe12ea289c51320fe2e9a289c6b70d723022102cd3d1ea635a20d9c653243905f635b886480df05f4102806f018f0c0c905406f818e01bc56a860d06921c0c5c681b30b3647545dd85132399166e306806f15aa1c0c3518bc32372144e3be8eed0c8106ce0be820500de031c56a80ab0c1a0d2440a914317862eec6ce85370f061f9428981b30e35144e1a49143177620545e1894306c61bec793869b0d4210742388435086618141c491ef0be22ec2102c0c714e6166c17f8149171a0814063806f15aa05f41b1860d06921c0c3208815228648bc5e18bbb1b3a2f4429b841d08e21e1c37c8553108e144c06284891f322f22320cf5721622f42102c06f018e2b54055860d10c6219c78d876921b608122cdc06f018e2b54055894302fa0d8c30683490df63c9c2cd826925023fc48ad91d08b37031c539806f15aa02ac4a1860d069205f45c682f31a7a35b46708043008a1a6c350803d0c8236fc67883292392075412a859b24bd4a0613481b507320b740ad85d104ad49ce69d82b51a653a2e3688e8aa4c7008400980baa4c30d2435185410e41493e0a391f8a4970e840878f60a48314fc22b8523098547e68fc803f0549142628484dca47f039423080dca3b30d441b448598b46167c155460d8c1a031c5e780c7060629cc0378ad5015647c441f88590f061a1c3478bbb0ed2476291ec57f0aee1b4a91cc48f246f0e4c7b0521783220aaa909c8591775482677d872aa40b05c40b78254a3fb38646df821f1a7947e61528595032d20ce0d682568c1b05f403780c715aa2f3c05591f10f061e1c3b487e510ba20cc13491a9035629cc3068bbb107e42bc34391d9978647fc102c205176120ce03780c715aa2f3c8f8878710ba1e0c3d0853d01560d0c0be8363171a20fc88290af0d0e2eec5e1810d23fe0aac5d8817508ea088442381ff018a09647cc86510da220ca7f8c7011fe1458e1268ebe9efb123c29f8393097535b66b68ce0826f11b43384133826e04cc0124e3b8dfe38ea6b6c043008a0aaa41ec83d04b133867e780bb002a083c8b1883d84a617540df463b8a7e3df2300c09d0c01035e06b8ce101aa03646a0417d80de20f40be80c706060bfc0a1814916462b545c68a7304020d5c0cf863b03820c646b680c500fa090c5d887a51e36436a31dc06f018e18ea86dc06f018e2b548dc91cd178629fc5dd471f8a861c7c30e81d8a10f1a243a24aab8cf63cc43534963866a0dba33ec67d0d4d1cb64b18967004919062ca9087054918ee5918ad51df22f422cac2a50b5a0aa2159c269242508962a9872c82fb18ec0be82b3044a0d2439f8595068202ac10086411556097c13490db240a1edc37c8bd0a3ab150c8ea4225856618ec1a4817d102a1c6c38e86050a8608942ca51d58c521c828e8d289155508961a080ab040236749308224a27b042489e50cb82760e6231dc0c70c751e761aa836e8347068c0d090fe8c830d043be879d02a219041104aab86820a9c154817501f22aaa0eec35b03b93d661ab8eed0f664a043db4aab9eb20542320c0f9254918ee0be806f179e2c8c56a834323e202ac10087830f0e1e8442e822102ea0aac08690af178505f641e86a3069205f439f9143056616541a080ab040236743c187a1044a1814063873f06923d2c29591431776032c86542b3818e2c8a0bec83d0d4601bc159859501560d043518277018e2f445e191b9019605f22cac06f018e2b52159cb2315562d1459b833706aa47f20bec35b0df208043be87831e361e143d187b70ed21e843e18249048605ac06e82250442190431d8055038e1654016817d0f121e4c0d38265056625043a251bd9e063bfa41ec06f04ee031c5e78b2315aa14f48f8877d0f46))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4e38086ff02da0dfc2d7858687171644252842b071512062c7858d1945078e21585930fa61202032c065007e078c04841a58b760692756c3550a624ea268dc4ff0a5a46da689c35d268516663e187c91e363bbc3df88551dfd05fe01b859902fd1e2e68993bf1a350a063c582809a573b4c69583df1d5d3a9e9e38ea71d5a0f6c75e4ea787be0fc475353c79a4e34841eb8d1a906b20d47538e9107c63ab29dfce9107d63ab2689cd131a4e0f5474e4d1387a20f7c6894835906a3a741e78ebc906b0ec41eb93be87230e4441a53c5838a37c29e1c2b10f263fb27dbc5c71f6d4f0673783d11ccd4efe74b83d11d4d4ef69198edaa77713cc8d853b99e361af26fec54d267243da6fdcdfd07a237ea9dbc5230a3212ea3ebd38d232d0e463eb8390a76b0d648d6c54d23594ece29f84baa7633a046ed81d11a4d4ebe7a1855ea75b0d1c0c0878ca3eb0d1c19491f4a75714f42ae8f411dfd4ea619c91b7235e203c40c8eef0f960b1436e836ca74f09a417f906aa74b211416253a38c521cfc38c512b86aa44aa834c33305ee4c7a30ec61d20d14e869bf90c2a73f0ccc95f539d8a9213e42b0539b867a05529ccc35b235d4e2e9c583ed07c2388a840c1bb037215b4840419583260654005856d037d4dde3e58370840f14ec1034a7f821a29fa472c30111c90b1e02b82c6a5630cdc9bb528b86024a2a89ec3032279483608292b0a21f084490647f58676443a2a8c5510fe91ef61ac87bca72f0e6c0838024a0b70cdc82d50df8a9a437c2b0539586aa0d4c1a88b18a727343c1f28d228cfb151433e53918682055a9bbc34126ed2f969c88be509e62f7a9c8c4f709fa2ffa9c7d38f12a613cc4a8538f89ee13f44b7505ba022055a6f2c10320b533de67b81c71bc94e3600a800b0175340e2ed85869a0334041e98d02a71738a41ea8e2e9cd339941ea8e68a713390c67c81d71c29012e02583a8a6d315347c44cfb866e3e2267acd0f26d2348a679ccfb19e60f4c67a53878a46146425f538586921c8299cd33910d146b68d68562a1bf437c40653838a9a43da9c0c54d06aa3e229bfcf8506e14dae0b6936aa53b0d1c11a929d04714df60de902d18f2303c9bdc1cf18b54de61aa883aa6ef0d1456b41078926041a9a7c26d269d4dd61f68e92a6e738ec36753718c564982423c533108d4dbe051936d866e055a9b5c17104694da61e98d168f3b0ce43ce53678b5218d29b2ca2108f2285a82dc49720b51de63bc8118a65311fc23e84ff17a933b6676932913514d8e67b81cb1bc94d862969158a6bf2efc0568a0aa6bb0d5493a535b9e821c22025c04d00954d661a4915b0e4146be2a691aea6af371c6f381c719f14d562a1844ea69705b49a5426b84d20d8416d410784d6041a9a9c5a92121416e135905aa6a301041d5533b853a4cea9a7c69d1f754d3623e8baa9a7f0d1c69f527f808649fa9a5c16f03e94d267508eb307c234729a3c5a7074d4b6e1b086c125b54d16033803f01214d0e90f873ca46b00fc934502d853248d26ecc6fd04d240b26ddc15b029d33b623f84791355339e6ec8ce7039207546764ce799ce073c6dd4dd99bb2348c0e38e0480970d1c023804b0f194d06194831f055942e61a3818f0b3e08d485c832902920ab2675d3411bbe37a40eb8ceaa6834d0467d81cd19e14d060e781cb1c2d4cfe27c84ff17814cf609584e8a4e749cc69e406980d201ac1cc533b9ef60a7c260526f9e4e49bc19743fb8bca0fea938c30324e14ce63df85629e073c0c1b8533789fe140c50753358af215b4353533380d201840a75275867249d416253318bca1bd2997c07d01c546260c091889e33469419c8f18a65b379c15a8d9ea657140c27f8baca65311f453c50cd86ae43325f7c5310a5e14b45f753278f7e15923aac75506e14c962a484d8a647160c2bd86d2a643473478e8962a63f0d5477d90d6a5cb160c2b986ac8e3f0d9c38f45098a121fca175c2eb02c5444e82691130d62114a78ac0ff1e2a46f28c6c3451e363bbc8e5918d01464b9298ec69325e54c6e17d8e20a6270bd49895319836207ea981c5ad0d514b9e98192e717014c0e34893029aeb16a40cd42eb81e60cba16ac2eb14d229841748a7281e70b540794d099a1235d28b6c35122d94c5e83081990b521c6a94cc00d25314c560a681bca48b3c4c9228528a62705dc6df53119a76337c0e78d448e3f1bf4793871e81e703cc13ac68304e94be62a980cb25f14c3e2a08f4aa14b0cf4852530d82ee29ca852c537214909160cf82f3048a4332985c54109754c2613f8dd2a517048c945530786aa4712982c1cf1be1426684e91130d623f4484c9240a6071a3c5ba530184c24bca97fc333066a2ae297ec3390e150a2e07c828a9f4f175c7d352fb84020cec3a352f98c8a4b1a145c7ad05153e361a58f8c858309841a891d90f6a0b0297bc34b065d47460d5830123513c168e88f04a5eb061411b516d85d245b2752c3b31d4947ce2f791f2a5e70cf432991bca5e31ae427a86f0a5df027c21252eb86ce1bf479392eb1e954bb600e801701a54bae30f81d8a5d33f2c25f52e78d263002972c605046d4b8e2d28456a5c31b247f352df8c56183438d52dda5ba2d7c1788b52a5bb0bdc1768b8ca5b709c416e52d983560d74799520986aa482296bccff1a9a036c72052d5829a) (ReplayFast.packedGroup 6 0xe61638593029600e40a2806318f216e42f38f37104e129c7a48f9f196d0b1e0a5814500c60b1c65d8481197216e479b84a7196d0b1e491814b01f239ac0a283b100c6078416385df082229ec25384ab19910b1e0a580f91cd6051460a806303c20b1c2ca84ab14f622fc63d81e10e021bfc0b682310b5230bc31ec5e90b0d0b1e0f0842d150a12ac66c82c70cb2334a14ec6fd199e3efc72b414b83c2146c292814b20fa12ec14e459583c233641188c30853b051414e8c748aa3051463a438d94f6129465b4035806a0e32240c66519810a7614e842b085a078416ecc2b046231ea14ec14b028a30540f0829d15090b1e22e8cda853b07840a28c150df62a2c29a86fd151a22f40318a7907621c0437f8521064e0cac292816d0822168c83785870b9e172c16e84e714ce1a3c54383590aa1052e0a28c150762018c0f08c3b053a29e4735814b150a30f420984a51c7e311214ec1e1085610b46208231184d052e61e8c39028a0ec403181e106421bec195816d1cd6052c2d685a30b2a311420886968297052c3718c468297052c1d887010dfe1484292829d09d23da461b82c70dd630fa163c5cb16950a764608a7d0b0e172c208414b898e30ec37f86fd08ba310c2e886cc828b248c2408ff318ee149428d84bb09020a7436b83b100c60784163863d0fb629ec20a814b0dca16e462287cd0f9e3e8c7fa814518a51f6e25284a71842052c622463d9a06120614e8c770dae0ec403181e10a42146c2928c9f124612ec66984a514f610543ed8481027e13a462884cf151d12066468cd306420cac61f82a90506297214ec6d7109a327c63b83b109021054031851b0df6149449184bb19a63bd437484a50db62d946468cd5053a18f461f484d890231dc1d886ff0a421bf429286e50dbe248c6108cdd039e21346344a598b5a41f4357c29f1cd61aba240c481124716b4491448198ee1b5c28d85250976120464f8cd30fb61ba464647db894a165c1d880630a421bec292814b187e41643ea8771028a13a462884cf20121a445ff448198ee018c2dc8481194a328c3ed8ff518a6051468147db80c61f6c7a49059188a052c3758c908c7b327c2cb8c4918ca017c2e3816706f2146c37d86fd0a4a03e4255902509861f3c3c98fa314b23edc2e884c719a21b4415881a90c8a18f48438c0498931bfc37e85d9059e1b3a52cc6ff0dfa1b3436784c7059e3edc6324697950229ec34b8a5898470124836492383c21bfc37d907d1cd61a9a36bc66b1905018e1e686d700c6248c7bd9226982b0784293851b08a208c42274923982a308c49190731939248e60a81e1184608c403186d70a4e146c227866b1245308e0f085270a36308c82684510cce115a611c32d0642468260acc1500c61b5c60e8cad07be308a60ac0630dae30541f08c48982b313c60a4c9d993a31d41eb8c76993b1b5c6394063993a0c9c030852100c6058a64ec1e1007e317e1e680909827059c7b746d7879a1b5c60981e126891b5e36b8c4b83da31e236bc6d707ea327462586d92686317c6644c4b8a420e040b6851b0e02149c2d78c179f4e332a609c6d7182616bc0f083cd209a07b460e832d06423fac60b919d1047208c11c46d78dae0fa463b46d783c207b46258c1d079a4d120f6c16d0b464a6a0f2c663196507860f68c730dae07840f2816d0eba16b463c8d03a02a31ba612c02f1f3d1d7638086ff0702340a2c7c663184907b60f68c0f0dae079463c86d70b1e1f4c2ec875d189b1bac3708cca8ebb1b5c0f08c6e8b1f40046388c7f00ae070c37f86fb0b5a31343ae8f490d4e12742c7500198e2070c36b81e1058e40027fdc6ff0dfa3fea800c6e719153fee2ec86cc9fef1bfc37e90ea9fd70fbc60d4f2b9fd63caa7f9cca30dca32722c7c58f07da3fca7f5c58d18fd3cae8418c7498c3329463f4c5f8dfe1bec63046d798be1b5c658c6ff0df632946308c7e994b1b9463b4c9980da034a631c75b1f4640047db4c61853e4c0a62fc6d703de31e25a5c6ff0dfa1b3436784c70562317a36bc6d703da07ea36bc5eb0dad1f7e5a58b8705da2d5a36bc16d0b464a6c9d48c6f0dae07b438086ff0fa6161c3ef8c99005e489c0e186ff0dfa32946308cb11fee1e5c17187908fbf1f7c1ea8f2b19020cac19382dd03861bf47f586e318c53fae15b89310d6a317a795c6ff0dfa329636681310d9d317e7958fb68fbf070c37f86fd18be171c3ef8ca50d9a1b3c26382b1244e3fb47f591848fbf317c0e18ff70f2e1f7c7fd8c9ca75307b4607529b8e021bfc1c0929a8fa31f447f950158dd61b9c6644c85805200ac6134c6b8b9a07ea62ac6e519150e36218838c989f0f7460d4c4d87da4052625c3eb198531261fa8caa9847330c1f08c1a8daf07b40fd85eb0dad248e6598ca707aa309236bc16d06560c9c16d81ed03f6168c36b87010dfe1f4c2c3838106560c9c16d81c31246304462e8c4b1916321c9d48c8492471484292838109e2308c6248c6118c631ac26682b91245308e1c092270a4214942788c2318aa313c2e18c4c98470e0437e82b51262248c35a8c231962329466593a9805e1f62913d227183632ac1ea8c9ca44f489c60983df1931489e1e883eb18291b5e38086ff0a421bf42e592270dad325636f86eb19294d0e37086df191507b60f681f118f23abe63786eb18ed)) (q (ReplayFast.packedGroup 6 0x254214ec49d0a620a749c7880f0ac6151c095917285bb0e0c1bf916108a21814166c0a30bf10b1e1c1837f070a14fc25d91a708a21a1c3028640853b3bbc78d837f1dfe1af434380f9095213044a8423187020dfc1f883df1d1907b629191a683cb392c26b8d9e83c3014c016917e83af05bc2c38e870026414a0e6c48f1de643420a2d38b19e504de35193a6810716943878fcc80c738dc0e98e128073175c41040358072018c65b80350fa607847a9813719120a7c65e86e50db6020a09bc6e30dd6020e65f85cb1971018e0f080350b5e4134196832100c6466c4114063806a020c09b81e11ea60a7c83e87d300c6102c20483fd028a00d420481370dd631e20a5c06f135d051637e8c39191a30446438c950bb2317422c81cf071904de0f08035209a04dc0f0808320fa30f401a8f53053e322c3e985b300c63dec205840907fa306c6618cab0056075c02b808505c620a42f3858b198a19a46664137865a0c8422384450471020e0f080350b5e146c2928083184612fc09b4083806a020c09bd075090641ea041c1e1006a3d4c190832b20d500e601c8eaf010501ce1a290e8807304dc01c80350b5e078428d85251c7e01ca09bc0350b5e04dc380837f0dfe3ec463e80350b5e00e4277814a826f00d42d7803909de079463b80350b5e00e427787d30ba2020c03181371c7e31cc6378c5b039a320209bc6e518fd020e01c80350106103463c40839896051401a87d303c23d4c8268f7b20ea020c08683210a420cac29282a918f2172c273862d053a323c3718cc4810700d483a8f7b007207842d785251c7e04da01cc231059a08c4639816d006a16bc3ae8c5b006a1f4c0f08f53181e05b42d7875d0bbe00e422e852106fe146c38085271f4e0b1c14f814508da16cc031805503da020c17188291e550b1e11882c7059b312c63942c7846231cc01a85af06fe1c0429385210a3605b47d38c4d18dd08c61d8846d006a1f4c2d7837f0e021bfc11885cf1f62105c0f08035209a11b48218f7a846300d43e9823118f2172416342318462303c2ef83b1006a1f4c2ee814503c23d4c03186fd00ae00e4166838d08ba020c01482dc88bb05140f080db05b90e363ad93c318c50b3622e8c66846300d43e985d119021b846588c6e83db177c01a85af03c200ac0f682311cae31043708c23191d07b601a85af03c200a46428c23059905160f68c0f090231cc0f08035209a18141968321047205140f080351ea601341bf832b0a4a05b41c6448183c200d42009344871b018404b8f7f047a49fc07b438b89d21b420e6c1cd0b8507b630281ec859b30bc61986e1185907b623680350fa60b340f685d30ce10b3601a87d3059a078401a904d065a0c8411c80a300ee11b43e98f5300c61bec37e84170ce217543278039149a2a04541853d068a055c84281dc859b17240f2cc7d0297117463941379846213a039cc23097d00e603b832d064e4df490140358b4601cc0f6803500ee00e423684191ed501ce638803900e6018c01a85a303da31e46128f49104e18f2039cc7b00e600e40f08231029631c2039c03500ee168c0f6803908da106401c846d182a018c0f08a790b4607b401a816d18f231ec0e785a90eba316a01ac03500e607b463940738b4601cc63c8381007211b460a86ff02da248c09b86e50dbe336466e838d0bae43ea09bc3810e02149c290851b02da331466485a90db2305a039c3810072018c38086ff02da01cc09b81e5193e33442e985870b5a334c661838b0faa1dc40a08147029a314461f8c8d050640220f2c3810e021bfc0b68c7d0ba6161c2d68c60826f01cc1c087010dfe05b460e8c1f0ba6161c2d68c210dca306a039c0390c6e181409b40398b4607b463c80390aa201cc6508663194d01ce2a8803900e600d40f282cd0b1e307a039c551007201cc01a81e583ca32ba039c551007212042c585950d2e01cc66d86e5198d06960e781a480e71c0437e85d30cae08fc039937b00c6316c0d2c055034916561c0855100721c0437f816d0b2a16cc2c385ad1a0516562ef8077240612042c580631e720e0438086ff02da31f463b85d31f52161c2d68c7e8aa300e4240858b0bbe018c2da85510b4632c46388c0f18de480c01786af0bce3d2441482e318ee1b943e6879118fe07840b685ad20fa1652357c5b50b16018c0b688270bce45c40eb8c5d0eba16b462a8c908d2f078437f86fb14b118f68b88c5a8b4700d46394551806a31cc166c1e10aa101ce0f085210a4a176c2628073059a0b3c8c945958eba30da2a8c4052689120663d8669190500e601a8ca903da32e401c8035195207b465c838103c21c0429386ff0a42146c37d816d0b5a41f47d386af197e1b84644438d8e021bec9b34039997a1b9465b40358aa20b1c01a865f190500d663c82c7006a00e40a2c45f186900e60f08ee11856316c0228039028a0ec40f081cf181e01848cc4035858e31c401c8145071a19dc22f806303c21bfc63d8c79186a164c01a8ee10f9e316c7d181cf039a3edc6078c6f098e38fc8058fac871b0b1c32d8c82858f117463e414b885a30aa01ccc71028a305403181e10e021bfc0b682c70072168c0a5842b14f222f431e414b8072168c0a580f9028a018c0f0816d071a39ac37f86fb0d4d0e3607c87010dfe146c29284c3197a0e3425588bf0c79) (ReplayFast.packedGroup 6 0xbdc1b683531b5a232a3c4c34b03e618ac98792e48ee30594454475d8dfa15ec1a3826905fe3c24152818125251cb67c692b28e230bc41b846418e7e1902380c54b0dff11bc2b146e187020e144c4892d0aaa04c48cf4641a3561904095812926451b5e85e880e8d5f032c4234697838e37122eac05f0ba9199e78d91508c83006c010863d8ab20d9c6d692c48a8f05942a345dd86be47b22eac6fd1bc117261c0838505c5146e29b86931e2107ce1a5862b0e3500ce1a590c6804707cc011801b002600844a183370a36228c17b80330e5a112c78d87c3258226642e483531b5a23e2019c51b12860cdc0f9803307060dfc7aa92b301463e340a8873f1e3626643e192c083e3150c0f844b1a37a436425845c986d2250a0ebc1d71cd234122e1c7c3237516ce35990668b530bdc1b8459b8ca209622cac62b239d0fb642586f487c30d2415441d79a020f841f68e5e806700cc2ca81d71325165607c858112ee03fc28d458f86721fea2c0c37f070a150425e455188de205a2a3c4771151130e1aa91ae891b4b1c7a8877c88b3203c77790f087a30bd41b8432b88fa158a118cd790ab9017e4a1803300be251c2a0893709fe150c499801306fe008444080bd08fa02b42b28d611aa6203c3888f1b1abe12ac10341f187060dfc89c41e583ca38b208ec165128d00ce019823107ae07c408e837f1c490476019823107ba07c41bf8e290cd60472118c1f107020dfc71141f180660f441f1848d023a00cc1f483d1070219ac717411d84620f3400d8013012208c40a6803306561164019823107020dfc08e8e910282051c6c584a70a0607c208ec1c307020dfc1e883dd1d3e05040a381eb1b5e362408e8dfa88b30e041bf93c0865713ec01941f382ca264a0f8c38106fe25dc0e6898680670dfc261832b0a8e08c422c81f303d6130c0e18e151bce00cc3c487931fda0504996403386fe151c11884591c4e07c46e385511c8a070c7d08033042e498c6a1445989860dfc22c45518cce19a4766837f09860f4c74e45478026006c62f823088b3390c1e98e26865738d41e78e2684630dfc1c0832b271611641184527a64e216a257d017095d1166335878a865708c4293866b06561162293c37f07021e2a1bac5550a510cae1c0837f06ea0f441ee8d10846308c4195445987020dfc67a43d586fe0e1498543759a160fa468c432b87020dfc1958d0f1a2e0f3c68e432b87020dfc195838106fe3a4c1ea8ea082cb0dfc1c0816508b20dd40eb848d07c6388a246c3811c550dd60eb837f07ae0f44712423184620e041bf837488b311640eb848d079e130e1c08e2c891b059471a445986fe389a1bac3751a160f5c686437587c60f4468a432b87ce0f6c747423187d608c20b2c32b06ea25dc22c816512cd11661ba853d08b21fcc28d445986ea216c3c2823b114510a617f90ca86eb11b419583750852203c78d91cb01463bbc8c786050d7a03e41bf8eff0d0e490444a91f111be075c1e6857b0ae6006c0098459012222fc03e85f30a0617946914459a31e181429e92530fe62422214c1d70a0615921bac1d7079a1212195c46d03ae149c27e82c78aca44bc407429d89421eaa0ebc05f0aa105961bf83851ec234bc0b2405f858e14f402f837281db0e041c2933d12dd017e02f80ed053a0dfc4078f1b1dde472c8c780a30c0a120c229405f80be075c4078f1b1dde472c218918e83af0b1c29e837281db0b1c29e854700be0dfc407832b01d905fe05690a282cb14fc2cd405f858e14f42a8858f058e154426180a300be0dfc1a2853d0a96158c4078eef231e42cc302845301db11644af405f858e154429e8373058e154405480b5016602b405184c3068a14f437b880d101e3c6c77786bd1dfe463c85987f301f21a1c2c886890c0a10a4303887110ee4eb41c0837f1d1a326c2c0857b0ae60dd42c1854b0f5603b40b28dc503ae37e40b3805f0b8e43fa0b2c0ed02ca05fc3c48743076e1232261c4c3058e154429e858fa3963c6c2c745478ac6151c2ca44c3858e15441a2853d06fe130c2a58563101e3c6c77786bd1dfe42cc07c8687098222522d1c68f2755130e05185510b4602b426145a3858e14f4302918f10b61efc1b944c3853a120c163855109861454381837f0a8a165422c880e8b2b0e041c290c3267a2582261c38306fe115c26180f921e61af44af878710ba3bfc343859a89870dfc1c284c310b61efc2b284ff097a257a261c34506fe0e1477f90b30d0e130c4af458f901e0dca2a8c53d0e0615cc2c1837f1146146c0378f2f0fe61aa44bb885b09821e1462c42c7858e0a721c6c54b0ac10b761aa836c858f11b41bf82dd0e0615cc011801b0026160c010852712ee0b1c396838d1146146c05e80ad00de1a443548d548a4f3cbc28dc8a300de244a16ec46d06fe152c16e880f1e363bbc22c848123963bfc8c780a30c0a114c347895e85bb0b7429e856108da13fc27782c709f2258423e889a89df13e44b742dd88da0dfc1c0841308ba0b7428a814122e512061a28f1b1dde14e48e5445d88ee11bc44644599e363bbc91486bc85c7155c99e429d92ae221c23b89570a7a0e0417185650ac60a742a3854912a2254c222c12b21a10b8e1a2837f101e3c6c77786bd1dfe03e434384c105c50e36216842b0bf10cae78d8eef0d7a12ac77f42e3a166))) (q (q (ReplayFast.packedGroup 6 0x373c6f681c719f925b66df8cf1038e377a4b4c90f0d22263a4b3c2e906e123be1a8835311dd25661308f34920b2414348895892c3185c4b0873b0a2a147c7a5831f0c05258618d83251e9614643014079915e01e239ac6c50e69257e174930092bb194439e49578d463bc24a9ca330d6e27e22d1c4ff0b45228e12c88a304a525464a1883c8edb038c3b68562929f01bc509494784b248144644943802a002c05e493d84d20bfc1544937876613ec755493386a64c82246c48d089524c62a78475076611a230ec2110c3924b62cf8f4c92471db4071491f8146037a48bc6c50d7e161a489cee705b9242e19c92768cc30cdc33082dc921303e49dc47358aaa1cd247ecf1b1dde1af4785870889631a4417b93a4845f14dc07f84b0845708ac117832e8573172c3418586856b0ae415a8dee856f368c15b8d928ef3023404480248ecf1d9c89f45fb8ba23d2c2fd877891f701b41e240dd81ba3b740ab48f98a5a158204ac6bd012a472a479ce811daa0adc70445fd8da63764366409b8bfa026c21240138026344a476c013272d23a60098d3e91bf004c9ac48d78026427a467c01324dd04ce00981329197004c967423d802608f20d9c0130365232600991a29183004c93548bf802640c245ec013250922be009921e9153004c87e48a38026460a44dc01321f5225600991c8826b004c09a488d80263d92443c01322b92206009916890ef004c8ba48718026456a426c0131f7120a60098f908ef3004c7b645878026161a012c0130049113602980e90ef21132413c0672041208e298854d235e1584183935a88bb14c42a6845c8087010c7e74817a06a0b7c0dc444d805a11322c0c58110a11fee01e8fce8fa71f2c17491d88717148437e85251fee0e2a3bac6ab1f9612f23b8c013269647ca2eacbeb16d63cbc5f041eb8b9e07ac7e445c98daa320a2c0ceed03b913be29e905a885f00d462d8c57038e303a216ca5505e2295a1eac47706e50e369198156812f004c11c8235012e3dc21c1c329063e0a92111c177044505965dd8bf916e241a45f94023804605946ac842b1aa5059621784311d25008e75a8d5d085a3a6a00dc533066e3e1a009c0230026059419b853307061f4c1c6880d10323bb43e5801b133a1dc43ed938325820d7c09482e70d66419c48b401b80260e0c299801b071a203c78d8edb01f216021c1c01b0fa6004c19b816509f20e0c37d854107aa160478986a301f2155c4858edb0f0a1f24960898c870717244c4437f81f24ef20f8c3370a66058623b8f888037008c2e484ef0fa6172400d80230a66004c8db88190f9604761aa87748037008c299898d130213cc011801b1e8646c200dc02300260cdc00d815680bf0d7c09482ff20cd008635a90f680271f4c4a788810026047437d80230a6615340108563101a203c7768f1b22a2235c02f8f1302be05840ee8f6311e50086236847d03e224ca00dc0a307060dfc00d85d51eaa00823edc533236e3e1416e47d38036008a3c4c64521bd0b7619b82dc865715341954771933a429c496474f90c2071c0ea8e0a81833c0406081c51e2d1cb66bc910689df13fc27747018fe613e4862464b843e38e2320cd21038e380a2a3c35b0c8a032c325445d8e9e1c2a1c2ccf71b890e0601a82328183377c0e48e16804325b405688ae8027008c31b8013004214cc9bc86370a8e004c01080c10a6624cc2a6883b0ac60c1c32040c1911a1cb444040218a8e1172009c0130036151c4b680210cbe006c1c0837f018210444ae40c187020dfc23c8e371c4a0f4c71540218036151c4b6846f1c82004e2a5801b0a8e00844a780130cba14cc060880f10323c6c3e58385068e1dc41a9835111fa24c410487011e111dc64a7833702ae0db405182fb24a623221c2c96d239a23b2060c46d0ac500862a686f90a8e14cc236863726f220ec2b1893306b22034407891f1dda3d44392841d08ce118c3cd80c509a643e449e40138a6611b400d86370026253c2a68563101a3bb44058725127a1acc2ab8384802718dc00d854708da198c29993790baa25b400980210f12030447680b51a991cb629793788b3705dc69a45478a8e07c4331872c8a8f006c2a386370a6605942cd454788da07c42a3475d8a96157a380c03504691b868a391cc8c83485440745d582ca26722cdc94726f226722c1c035065a0c8411a438587020e14273457b8f7e0e322b9c3650b35006e320801a88a313e47c340ed9f0a0db200dc7010baa0cdc0b2853307060dfc4b480ed101e3c6c0ab80a30036115c31688a922a223a200dc1650baa0cdc380896901da20643e5927d125a203c78d8edb01f21bf42bd85730036004c2c1853f0d4e25ec22891bd06da245c1a9826905fe23ec8d482ab23a2414a228c1650baa0bdc48b83370e0225a407688190f9649f4496880f1e363b6c07c853f0eba25ec47491b9115103b62ea833702ca14cc1c1837f273a2624370855506a20bc493e905b0f86028c78d8edb01f203b423684510a7e152c4bd84ff0ac103b69ce837f070a159427f8f6101d91c062ea833702ca14cc3b886410dc249f43e487bf0e011e461a9836e8ee3175419b8533098e4e7440788191e361f2c0ab844b239a028c3b8873f0f220d24438862b1e96494c82e85150fa64c8c82787388fa715ec13482ff25251e4639f8789119e) (ReplayFast.packedGroup 6 0x220a463c8c710f930be1a88c1e985b452c4364c2b91b20dc2613c6fd06c23c9a612c4f919cd308e1a98c218a66307e46c836e983b01f41d98ce498371a4493a4c178a620f5260ac531218a43c2608c33906de1f0c77791a4981f071c1b887c30f923c6c3df91cd111218a444f8c0f0a9648744c78890981f21b42be857502de05b444185f30a06339a5ffc16f02da25b2024d04d00921302572c44b22a22b925a5c44b17f5235e2a187208503063446b41e183f600fc0fb41d183c207441404a8f87fa3f7a309c0e92089147e28f851d1f2a184c91b48458a621a4442287f28fa300bc3e84a8d846e3d4c229406380c63712545c2f701d904c62aa8130932b3e144b1464b8c963502160c333058125ee199897a83b324540ec498d86ae4a82357c4770d5d25e629f8978845700d411540218a9a008228dc0ff0a3504c609892e0931300d48384983806a41524b0c73f12c10ae60b982b892bb0d944ae4137869204da220c59f1f990cb6192832c8137110404d46218c4248b20d1c167034509161ab824491971bec46542c185d20b024bdc3511ad925ce19e8f0492ab1bf48ee404ba68e012a2cec59d217124fe199916c92730bc49364279861209e2492c54f255520761ad881c84830d5c120422586b60892487c035205922f61a592ea865b0cb445e48ff8aaa245c39c47ef8e7e450a233c3530a0e142c23391170fde0c2c90c40ed81da15822c0c5811e4123d637d92f691d714cc470c3372701236e19b80ff277922d60b78171131116561a5859491670cdc9de41c7838e18f61a5862b26d5071e008801f0176071a25ac16f02da36dc0a6897a838f236c45981c70a8615f400c863d00de238448786290e3202ac45a82f7243a25547ba847511d612d46a8814311ea46448688d570766260a47ac5570ab2260c834899491d74aa469e88cd829212f245ac5750b0a1ab231ec47711b6452c45983370a66006400f938111d624548d583490d66233431e8113025245b446848b3838e05bc0b986290e7e22d493088db127222cc470890f132a154c77c92c120d20bdc93688f50f82260c49283631dda04ec88090f691671cfc46d88b311bb15341aa81f0916b071c2a186290e7e1bec0b88173116a01bc1a4832f069e22cc2a681f1118d058619b8160916b15d42c286ad0e420cc445a88db927e231e8a588d4916b1984459835506de1f0c78d915111fe2372459d14b11d519864878973132a14dc07f82f70cc1199e19e844a838f199c0e38147029a22cc45a88db117705bc0b68d351a76071469e48b582da22c445d88b5015e34d4698827f1a7922ce0b9816d2009071e33386fb02de05c40b68a8b11b634c469a81c7118622e445888bb08fa211c06288c706360d2412988b5116609fc4c648c79e4e24541a788c695172a2c54648c7918622e445888bb118e0cd42979368951b199c0b78149027a2a3445b88b1117602bc9394a8d91b6071a545c16f02e605248d44a87a62a0302485c531121526261b28988950b05cc0b6834705492a0e36682e495030bbc1b64a7d89ee46c253dc2e72351242619b835123b224243864a7986be432a533c5370cc1296698e8f1b061e41e252ac16d0a7a0cdc1b7890924e9236e05580ad11b525de1a38976949b122411749098d0e1f0c48482aa8eff03e43bf42198f821f0c3db8f1b04324e424cec2e913330ce49158708930314d434784f52749225e7a0939c90f313cc7c3475da35221e21f6c53105890376333887d0eba1a1c06e82e702de05b4180814d10f207e42ef85f11106227c28183ed0e211d76333889f01ba0c0c4c0866701ba0b9c3ae814910de14cc43a887906a20984388911d263a1f2444488910f7e213c9ce848f112d264e2a193a2931f13fc47c498d86a644724c4c65104a9261e29885609303199c43e493986660cd446649358a9a1caa333c0dd0606199a495c0ab02a124762989274922b1bf41b38f268ccf1d7406e82e70286052433388d512062474130931d126a24fc8a885330efa3c6c3c38eed101e21748538f21129625142ac8915273a24e2333c16f02da03743ae814d03f205240a182e70386199c008801f0176177c49287110f861f1478d875111fe23840b7816d0156337c69a8d3b1a6234cc01682bf01d2411437748ffa37a46e4466466781ba1d7417388ff06e2199c3e149158a8215f40b7801902da43442478f7522fa12f247fc8d10e2214cc46cc7c90f7e0f523aec30101b90ad623b875c81bb05bc0b992c92696023c06e91a905690aee2838766856b05042ef816f056a21e4437888306a20bc419a889f0a0637d46d482bf056d0ad615a88d911a20bc4470850308fe39c43358e80856b0cd40a0814702de05b448a82b506a20bc46cb91bb18da36fc6ef8d3d05761f0410c87b6856b05cc0b680ab1a7a350c17b86e911fe352c41f8d4d054a1c4c49540dda696050403b88d51302247443e857d02de161415a86cf063224fc06280ab068214cc06e498182de05cc8d4497d8f82258a425d2250cbe46aa15bc36d10961bca15ac97d056a0adc6cb42b5857e0ad46ef497d9c3e0ad46d1497b82de05b46e993c51c41246648c869312f925e6241923a92ef05cc0b68d67054d102e20584c0922b004400f80ba838f05bc0b68d3b19be071c69a4907920e24543498978920f1a44347890692df)) (q (ReplayFast.packedGroup 6 0x98434982ed01fe1d5c259478d84c20bb498e461f91ce25d429b86c9124e23444c88941066e230c1a888ef0a32150c4b2871120b644743e180a311c63c6c8de8155122203e43c6820d0c3e180a3c6c34b0d8a161c0608631031e1e32477c8d11322250446188e712ea1b2449386c511fe161c1a887110f863c6c8de8911096a18bc31888ee91ff23444b0899091df238c88e896491db19244b048e791a226442aa89410d92249c1a888c30a82123c36286fd063214a4450921b12ca220420f806d1eea00ec7be48df891e156427548d58d922572468c8a1128201bc446891091971b6c38444b386ee0df407f84b29193022c9458087003d231e2ab813502c516163978584918b0c64440806d013e07d406944af86ee0df429684af11f1230e17382f105ee249c7b389108e6b193439a48bb8e7e3e4a2a8c54b0aa122e61b38f98916f152c23248af86fa0dec2b088af101a0c343d545b385ce16ca44bc531112e1fca45ac6871e4522be1be837b01da0c4c81d48a98ca24b62452c41f0049227e35e853d205112f60b7801f074212f2023c0471df9226e36c84d8912b175c7ef48918d661362446cf2105ee3c0a443c39b22c908be349822e8f4f09a417f911a859b0e4c3d3868724ce4edc30282cd1f2905fe1bb837b217e14ec0bf4883884205ba29ac37706fa1a3c29a8fab234922062ab90d0904f175c4134467830a17bc0fe430b81960d4c23b854b08ce3e241ea830b2212203243ed0f91f1d21de0fa816290eb01bc503487188de287a437c06f146121b66018c0d1e5e2e0a1f0c26907c1151e3ae850b0a8d218619588559e86199a414c357222120860c08ee48fe30d7489947cfa02205423d3c53f23ca3bfc07c885b0f4e1fc23bcc35506723ab4298836d0dc61ba485693828ebb0d6c23b864510751c561a98f88865714bc1954713866a4e02330ccff039637c231ec94f16cd17ee70482bf1b69171e0a184ec8023004447f4079802201e22e0c0110ef1161e00889168b0b00442fd40978022025a01cc0110071004e00880128aeb004447644b58022237a217c011248904ce0088132854f0044465423d802208f20d9c011036507d600888c883e3004445741c7802222a20b9c011113505c60088894826b004409a416f802222320b6c011110d04fe008888081bb004443b40c1802221c2040c011104100ee0088828804b00442c3401f8022009200cc05b1fdd00460b780dd02da020406081c3002200642c281f5038e007c6b4817117fe36fc6ef8e1d208e3ffc04888611c1e0f3470a85c7094a00ec3e78fa31fea365c09f84c1120d05c60f882fb01b9007e0fa81c702e207c404080dd02de00440b9816d003e0d1c05d88bb015646a447388d105de24220fac1f1010205bc0b981f5114a0a9c52a83510eb90a9e0fa88a503e205bc06e816d010203042c288751ad20bd43488e1c83eb05c425a81f101020374008816d003e1c541a4834b10ea02ec43782f523f905c60b881c7096a24543a0417182da05c40b780dd0102030425a8665046a07d40f88875262621ba0fac1f102da02042ba858502e60a9415380f9021a1a9c19b81c710da4ef444f41f190fa02040f881c7128a25dc0e38945010205bc06e816d018216144818d6911060be40fa8dd483e30374008801f11aa02ec43e80ab117502060a6808103e201bc44f41f1810205b40b884b5085e199477588c7096a0374217808102da05bc335838502e21994775865f05fe0b9c448855b03e20d3c12a88ee83e30dc43e487bf0f863bbc78d8011003e02ec06e81c303e221bc607911d10aa22922bec10d116110be06e816f02da2a1a040c5750b0a0204354842f01ba05bc0b68945110605344b74081829a05b40a480dd085e12d4481863d11aa05dc6bd816f1b72070c18282b10e7e252c0e3857d0aea06f4671865f0be601540158dcd079a02042e0875b0f2619140d4442f82920b9c25a83710f863c6c2ba80dd02da05bc0a681bd03860c143328585085e1aa43a0896f184e25a41a6853326de08da217c2e7096a0dc43e08eed029a22440a1816d02de03740e181bd060a199439f842f12de1c4c33089190db64e0a389c57d02de16140b98541097e1c84247831b150510be25a80dd038605bc0a68305085e1c4c1af8f26916325e42919236915705dc3fa486d922a21b2448c0dd02de05b49ab48898a864af225ac4b501b9218606e816f02da370c6f181c51c21184e2668e3283eb03740b78ded038a387206ec58502da2184455889103ea050c0a4830301ba35a472d8d871ba6369472684a9006e184a06ec8610c7a03720fac89110c203740b7816d03ea051c54288b1038e222443a48b190c203740b7816d03ea051c542808f112215d42c286a91cb639344b485031209224643080dd02de00640b6801f11220d2c3a088b5116207d406991f69163218406e889106961d0445a8019003e050c92c48ab90c205bc0b692d5259122460b6886101ba4dac0b78891029a19940fc489190c205bc0b6866503ed22260b68e212612361a441c691120521b643e83551155218645c886d118a05bc0b9816d110621848c683510f8622dc53d83709107230c61688b090db071c4364861867205b41b7918d0f851d3e3a788611b7a073c6ee485591120ce444f853d0d7a3bfc42a856301f21a1c4488f9b23d2) (q (ReplayFast.packedGroup 6 0xe6c260489386c618b41a382091c36417471d8583017205c4941894691173b7c8e54885a75a29c243fc62d24390b5e10483630dfa15644ae865121c60cbc799868305ae1b4a3f6d38116821c562a587148eaf0d4c5a045fd86a608048ed91ba8bbb203c40c8d9d26ed166613090cc8a734be43f681dc8a6b203c60b44b99c7617f2123cc17019620343d18246890311dc2a3409981320cba009c0130a9628aa009c013145511ae322920887c30d5419a8ce886f742cc7a0898e80270f84009873f145e004c2998a0506aa0dec2b0898f1446140c50886ff143618a453f921d13ce028c235437b86aa0cdc40688191dda1f2c85390f706da4b444fb86b305ce17744f3401386f627045168533140a004c50d86ff08de203c43f8f1b1dde27548e5918f1e42028c302905d13cd004e2408a05145a14cc009837b138218b45028a2d068a0d4c43f8473142212e43e1880f257e263c4f3857d144512e678d8eef239642bc051921d144512063a083e086f728b42408a0522f6286c29984b900272754328837b0ab2203c40c8f1b1dde1f2c35e91cb1dfe463c857871101f2028c3438605144627dc8879241073e004a25cd17b14360d142998598890328bc29c8a2c87c30f845168535090228bc45e85411446030c8d585d11f1a286c29981f30c92030437f89e709474b2c40744818a6a0f845168f8d069618ac0f9848113aa08241b185951e4a23d42d680451f7a19fc0b8825889030f8451685351f1a286c237835b0a6633ec50243e187c228bc3ab8a0510fe12042378a1a890314d4502887f08da14cc3168473142212e437b8f1b1dde120435e91cb1dfe106c051879b243a128c511487f86a60d142998f8889033c6c77791cb1dfe463c05186051f021a3c51143e1868a14cc5029381140a0f8450d84810f861de23fbc46f0c8a4de238fc34527010f8650283e11f0a1de229ac9c1140a14d4517871f143624cc3abd22f13a91c7e29a8a2f140a27043ab8a2d0e3e0d244f380c3235617446d686290c9227543f3835311b6288a29aca0513820d5429a9321143514d6502835513821d5c51683410a66450c314834913ce22cc7c380f901fe288c45885348eaf14e451780c322f6286c1a085330ca22754502859986a63b0448e890b1f121664343860508da11cc5119267142114e68bd8a1b0a662814389847314220d54299935d1166242c75684a901f218144588a228a6b140c50845018f822034428836d130e1ba41f644db85e203b20c9c193213a0122257c33921523b9c93e446b85ee416a1f0c53d0a9a0dee4c785610ac6288c281846d059a28421bcc2091a510bb61d0924082ff1cfc019411d872e454a04dc09b02fe13e4176811d018a0f8444c411d85da026c0bf84f912760cdc08e8533063204a444c8c2f12410bb608e809b06ce0de41bd82ed0eb203147cc42ed8136152c25782ed02fe140c2378885111611ac09f88a6895f047445c80c507c3026c1bc837b11dd0bb604d817f09fe04741b3837906f63e64176889286fb175c3ab43778146416a0bfc11d06ce026c299837906f6239c2b0880d02fe136c49d8f9910fe0bb606288ee82ff239c468411d8136152c08e817f114225344bf853513360bb448d809b0a660ddc1be898f095e22bc40780f905ce0bc43fb892f07c212b20bfc11d0136140437d854102fe25ac456898b0aae123c294841f0a72140c4ad8fdd1efa0b8c2eb803a8a7304744738501129a0cdc04d853306fa0dec81d85390ac122b64738501023a253419b809b0a660df41bd84f9273a40ec29cc8af10320c4c17887cb118505fe08e894d013611bc0bf88ac8a0304744a68337013614cc1be837b13361bdc280896b11ce14e2280c11d0a02266a468c337013614cc1be837b11a240ea477c4770eb1239e2a5809a91c703143ac45398f561df44068851239614e42b145018136152c235c3450dee026c299837d06f61eac235877d101a214407c91cb0ac63bfc38580a308da1a1c302850091a30c4c7c348a1823a228404d43e18d0e0f82461c11d129a24bc95f81371235047604d853306fa0dec8b3880f023a0f5443f411d81360df41bd91670f860472450c4ff12fd227e2f686768fcf150401d87188eaf3d7c1e5873d80da0c6204dc09b132e154c39e89271142250404d8997066e0d5437c837d06f601bc1b789110f8241a40948eed0f56261487b85370aae1acc7f389748e7b250404d899705e21adc48990f688d70df41bd889e85db0df4117409b813625d4176898506fa13d4450806f045e244204dc8d11322026c3438941114211ac47b91d313262592235c8d11b5a264204dc94111a226442a082ed0dfa11ac39f803311c615648d580c3247a17446c2803b085e264c38c809b12ca02d46a5461f866e4762235c8d11322187c2a082ed130a153c468899106f20dec39f873d1ea204a406183190c6e0314235473d8f8223444c8873f245e22f447b928911c5136e2a7837d06f20dec7a887fd09b6044c18c84d9018a1acc918846a8c3f0bdc1788911026e249a2c2c3610d821cf2259c4950d090bb617688d10e7e2642176c2ed235510de16586490b0d0bb609586c9124e1afc36288d113220ddc1bd88e712ea14dc30f8fc30c92161c176891106920b2c060858511c61c6c2a183410c0a259405a8437207a1f9a176c537067a) (ReplayFast.packedGroup 6 0x60c546495b873610523e7cf1b1dde256c3e78a27237a27aa516ca0f237a2782515d1bd13bd288e501871113e9286e4f68f2f1469284645c90f90d9d25661748958940b2ed459591d317b527de5f88bc723a62cea48bc917016e007a4f3c303241d27560b98025031e47824e0c649004a063c2ce8ce6933736c42768ebb057e3dac6ff47cf9f5e0b12177c2ef0f9e268a177c2f505de2772424c66b19d515ee37a857b1091265e2768991a44a422c18c498b8bfe4bba4c2c1811dd5260e3f983390d1e49f45a7497f8a960dea4a2cee1128904d611c82370416063c0c68025026a21344638495227525de7ea8b610d1e2d6a4bac3670c36189c2c3801112df196c912496b8c92180a4b4c4ff13e9259627f8a1892c34b444ee44fd944e287c50a838909fa11e4749495b9406282487889de929f13fc514494d8a2e417a4a5ca0b146a4694514472d8a9a280c500872d13990a4e1948292928b09a41724917922e007a4a0c9ff13c24b4450b46cb84d21b2c474493b81962c9a2d3c3af20f616842d39194925f429c5864927967646945a3487786c621da211c6fb0aae123c95d88810d3214a42eb86cf007643e42118c98924334243ef847f123734846bb80d51ab524668b58620922f21347c1491588fe4d32488cf6b21163cca484c557019e07d424b909a920f13fc5f846318c621ab2481c62b1e4923ae5ad93611691230e5f79159171d22be1048232910723641b647f585e64332396c46f0e5a07723e7c2e913491e961c190d505551d860b882548eaf05c4339471585ee29648dc46d78dae1f0a185c30b1792038c009871500de2dec1998757167a19fc6d68aef18120d542a980ab05ee4b4449c87670f9e48243e087c30f8e2e8429b80f90c6e3bb43cf87ad0ed22ff4094861d21ee48fc35987610d0e00ec3fa81b502ee0b841808a968ec347548f4831d17c6474403e8a968eaf01bc5bd833306a6032c3ab8aef040202ac3b08c090df21914896908d0bfa1e943cf82788ec301bc5bd873f018618dc17b85fc8eaf0d4c1a587ef19d2302238ac30b1792038c0098bf308e202b485f87830ed21d8459e87151b5a302238ad0bf1e361f0c03792d116f512864c1825686171c5425080130eae0c2a3ddd21d12f222c49c688828eaf14cc23b87ba86171c5425080e3002622bc39f8dad018618dc8a5830b15511c5607187150942004c33f87568fdb11dc470438d866e0e323abc34b0fde1d5c19b8c208cff3c8c2ca85ad069618a479280450412224c1b1906111ea46cc33f81710c4200923ddc7230e2623aa38ac4a10e2a237400947158942038c00987150f7636b445747bb81c61fb439f87ba8fdb2fd43ab932115e51c560718013069618ac29987150b2a082479280451f7a15cc46147158026038c23b85330e2a0cdc3f6873f117a150448147158a662cbc19b87149207241c27f89030ac91b5e78d90be8943038c00984a117721b5c4848bcd0c5214cc1a5848107aa2c844078f251e36028c0ab833d11262d72484c73f1f1a1b5a13dc79f06660d4c100827b25f5230e4618bf48943004c071853307aa20344078f1b0fc6152c29980ad0896199c10390d3101210741868b5d0c0a1eac93084a11781241e8e98b3480133f84004490586aa14cc77148eb91d62bca3e9c3330fa50b1e1638af281c7038c468c8d10026301c8a58af091ff0cf40ab48d181c6301c0098bcb11fe11dc46849039e8642fa47fc0e31796038c19b8c070a662cfc1a98c1f0025234629983372702302c37e854b07aa3e2440c83510f962e8c1b88f0905ee2df2461d0bf11833c6c40783d49157067c873453587421302141c2f91155038e14180e3002601bc4468b7a8507038c48280130a6a0a0c47f8355115f452c57942838a6223fc1aa83d5101e206478d8eef20a21f2c35e83ed068e0dc41418b7e8a6b038c298890500261564328895d115e23fc1a88535118204a42c286c706320374067910f03e2232446182fb185523262f788c922f1230e8a58a409183452c56245358a6223449b68f1b0a6922be2ac895d0ca21bf41b1833904120b5c12c90e3068e0314457861911860dc41b78351118222a444682fb14bd22be481847d115d23066c2888d11822d42482c9050026038c59e83530a7a01bc60d8b7a8eaf0d543ab490581c6004c48288ff06a6452c5544905802623fc1a7835506a60d445a08b13120a04a418c86fd068e0bfc159806924991ee63dc9002920b22345824903911a2dba47fc33906de230e46187c88f77004c05f88d11a99126e24d85288e931d243dd40e380262f2407186d7a2962b4a071c01301c62f2447b8bb90a62224c5ae86d707a923de29888ee91cf239c37f48c38f7e305a442c5310ac63d04882432b91ce0caa163c6b71589038e5e48b211186004c47b8bc90a6218b423b80cb07aa0b1c445880f1026028c78d8eef0ed2487435e87f31dfe038c5d780f916ba1a1c03e888491ef1abc56942c797824cfc16348ef87aa239e4078f1b0475234605680ab15c1230e5dc801317922c8423e80ad0196222a457c0ad111522b62a99208914f18e431f88a18d1a1a24418c6110f7320c43dc409b83e246aa04ac09b01291d3604d874c8347026c0d14009813600223a1c09b0e851ee604d87b88f77026c3dd456b813615aa3a2c09b0e891d2604d87489133)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152c299837b131e27ac406880f10320d2c7768f1b0f964db438880a313ba22ec441429d802a151c247829d058a155c23b853307aa203c78d8eef0cce4e6c07c923905c63f741d885d71e422ef437d85410a5212fc20d86990eb203145084547853a0b1400a8533067a0f544078f1b1dde46f452b815701463c84095896117890a76162801508ee152c2998563101a203c7768f511e36151c14e8b610df6150424785570a52106c1868b63214e2d2487c813b018a23ac440430d891e22e4062830c8a8f0b145ad82c508ee149c5b085330a96158c406880f1e361f8c1038b590b5a2d8c2a3867f15f916b616284770a4e2d841a585330a96158c406880f1e361f8c10387ef16b10c3645b83b105c50a762ea823b16b1081e299854b089602b420e8207061a0a7440442c588ee14cc1ea88190f962034776880f1e3642fc16280151db603e491c85a90aae1c445a6813b026216b47f342c5858a245629983d508d320643e585a8858b14cc1ea880f1e364db405190bf10321f2c777880d1dda005416284690256250427f8961106a24524b0c6330a863c8c8aa9077090611542298081044d25061a58b7916da151c3198f25160511a63a086ab08d242bc27f87df0fb62a0c769446996f21de45bb42c58a660f544078f1b217e20643e5880d1ea2152c2ab88b9018a0b141a58711025611a43f78b4c858b22e4062853307aa203c40c87cb1dde20347a8854b0aae04ac16284698d9211a40c442c5858a29ea497c2f120b5149e85784ff0a4d247e41a84230e4123ae1d888b68bab3df469792388b5b1acc9c18b7288d313b431b83b108d1005600a85330b5a27fc4ef84730a96158c4078f1b1dde46f450191250baa28222d6c0150b5a18c42ab88eb12ce11cc4a089f103124e7c3288353139d23ae23685330f863c6c9b68edb014603e42378473141a28b431684531f0204ac44092bb270e107c01c463188e627822d6c5ad002a23ac2ea93370aca203c40c8f1b0f9646f4511863125a228a2475c5330a96158c40788190f9e1f2c2478967112a235645c90f912c227f22d6c0150a6627842818565101a203c40c8eed1e361f2c9b68711014627742d6834b0c62220e4f681dd12062722318c13b15dd16b629989eb0f9e1de405ec13113d9011e2aa88d4802b11dc023848f0aae17242ea812b112a3f7444088b921f2175c85087411eea4a9400a800b0b5a121405e80d68bab18ac2a0834b00661c8439f812b106a108a2d6c53f276614a421f84391235011e23b80468237151c49740478b5a4cac2b2880f1e36266c40987690baa04ac1a5862b0c6223ac791915520ee011c7c6866b1106020484786c31422031444a8fdf158a4e2c48f4047884e1c0c10b84c71b623ad402385690562046a475c8eb151916b62ea88350b59245629989f6906b0d2c1b1867f0b2a240c48a8f988b5b1754318834b0c5620d42428f2322aa220c84786c314221ab4062889525da4a642d68ac502223f1c051933305ce4ada441d15502563f7427684951fbe1ab47cc85ad216d20d62ea863102560d2c315888321f2225494c85170a461c8477e93551069220e02388358a6628144fb40479e46150c847822726aa011c22a463191721cfc31888948fbf2e148de8c048bab1aac2ea932b12ee29547698eb90fbe1d022eac12b0d5614cc10b84c7106a1214213862d15a617543ef874114e215947678ed31b6a203c40c85911e363bbc3e589830562000c3bb882f0ad2400c8d28ec126f22cea3efc48515a618b409588b9132e2bbc44a92ed2532138408887df158a02dc223801f1ae21e2a3efc62d0cd6198c5628621016e111c2c3801f0b624ccc0c283048bab1aac29984c70fbe0ac4577874114e217547678ed31b6a4de42c8811b20051f7e19b85330fbe2c3c44148358256296453f83631f32225406880cf1222148c24b801f09da20d454b874094ff29640958af112ea22e44cb8aef112a4a6428b852314fe113c1d685a10cee1cbc8214a7f8a0629fa52cc12b0a6629641b18f99112a244429184ed0d662a5c6fe85d4952f08244ba8aef0ca234a43018a970b0d296619b812b0a662bc44ba88b915de031444a87df14b22c3c28b852306da11543e380a31e3d2bc63a08a711d792bbe364899695c3360c2558e2695a704ac316855706c63e6444a8d9b158a02e443b4ac5a55a08da4cdcbad237a2d5a318c34b0a2e125438e86311e95225609585571fba22542744567875a159a00ccdb1098e3aec276899b1ed6000c6ff877b0f2e006241acea7008220d2554c50313fd2a5e2f78670950b1c444fd4a718a06175419b854d06aa29c45b4837b16c929c629984ff18362f7a48ac0451f7923ae99589150aca204c3b4880f1e3614cc52b88ea93ef238429989f714e22a142b0850f045d295e333939b01fe2eda475c91526562d5c4758b5921f204ec0568207018a037c07c807700fa053c1808a56951b2efc3338b62950b203c78d89f7237a29c2502c5332652140c4708a0495071b749c14a7f8a66296423f8565101e206478d8eef0f96260e4c191a5237a29ee3888b5493070b143888b9c858b260c1624a598fbe0cdc587836d0f863c6c7778a5921920b12538cb7323a62c2a52fcbb706562f1252ccbd90cce2da252acbad16ae3cbc5d94a41978e2d8c7978bd29437286c5144a2f8172) (ReplayFast.packedGroup 6 0x6609580151bca155c00c848f021a3f9c27485d702ce0d8c43b8f99001a002c7ef85c10aea053c2608e6b052203ba0b3c12b0aae006424784e91fce0054086834700ce4dc43a0850f20c6059c30d82ff14f1059e09585571fce123c27485d7112a428487c8f99029e4a94191933b0559019e2d68014803304ac00a8de50aae0d1c00c82091c360d8c43b88351f3238ec084929d02e21a9c4ba8f33227a24f426290bb09d9012e1a39210804700546f288b9244a4a647de864d0095006621b8533002a0064236802313ce019c13686b31bfa059c149c6fd012725d4049426d879a11b409591ab1fba13b424a840507fa100c1dd906302e609b476a8d271b6a3a747668e091d9e014c2c9802f0b6e073c415426d8a6623844a74067802a008c4f3801908da04ac21b85330daa19a433180670d66024c6fe8167929e276c4d9833706a6152c17d80ec8143253c489938281270d1c45c83670d7e1b1494c929d1f820ca40c788e880cf48944a6822709da1d049c283bb23c60302011c485003304ac2ab84370a66005400c802313ce019c05086b30126059c09a8e8109860bec4d941679d7a37f44a740938d66279c1a3827705ce05240a682ff20360ddc9ca838b254a1b3c0f985710afe09b42a2842f055a109483d80930832177c0b38871026a0ce415b41679d7a36cc7018d8d1d2e059c02d904881432534276803320c60a4c17080a110e204d44798ead13f90a4e17382ff272a0284438813506723b5407685fb0a9a27f2050cebd1b66380c76282bf12d1019e00a83470dfa22e418680c323564a642d385450c92262c2c384e30bda1042011c019025610dc2998015266e008c75e936506aa45648d780670d6640fa033c9f108f227ca00cc12b0aae10dc29980150daa00644f380670e8218ac14986b306220a5c050813509860dfe2378a20852f279c095869b0d420a5c0468089075e40d48a08a790d9d0a5e34d8347029e0ddc14b86cf01820d7c39940a18d6604ac6f285570a660d1c7fe93850a2e146427483bd20c60eec426801f14f21b3c71d815d0142028c71a894f26da42149c143119bca0b9c0a4814d05fe0ddc952831086ef175c2e5841686234e543158533068e4e1428b84e9077a0eec367826d055a0634426837704710a4e3158533068e253411384ed270a0eec060820d0566180c9ca86370cbe08e477580a3053e39dc09a90df125e27f209ac46f12c9019e6f2834711720d9c4ba92991f7a169c8a0804b0d7e019c09a856f0bda0c444ea41358d7e1cbc1a3858711d2083414982330c064ccc04f828080cf05348fa84190b3a23a2025c97506ce155c1a392250c9204d200cc4370a66005499b80230e82006435984c3142e28a4510847907123a4c1d385ab00950066315843700464cdc0958533002a253427693851ed60064170939506fe053c033901d000a19c21bfc33706fd006634384ed1ed60b9c0a68303053e00646768ce70bbe15ea00cc4ed1ed637fc00c86971a39008e99b8015117225d4186929907523ef401184fd141a28642398526886f005421b80390cad02f639780bc89cf123c27380711fcd00e629f848f0071195e00a8437091e0d1c2ab86570412386c1b18e3b02e2096412a929d0e7305cc2ec85db09cd195e21b85b3802a4dc4247810d02563f74440850f20c616b43a085b30c3609a417f91a88c37175c1a386cf254a15fc13682ad0982195c0c6906507fa19d22d9cfdd0bae121423b88951eea42844a1891a8b5b123c7ee812b1102175c6f28347117225d435f929900da3f1c42688c5031e25ac01240398aae2464247810d02563f747b0884f00722202287d177011e428221bc533002a0d1c1ea880f1e364db4051843704120d8c71d88931c363c9448188af0c36228c2a28035031a242221bc3370a660f5440c87cb0f22203c78d8edb01f24db405190bf101a3bb400a85ad086e18b42d986fb1e461a8434d836f06e2143c1a782e702761b2c83345b3866e14cc1ea88190f961e444078eef08ee4e044934437866e2ccc21b82dd27060d7c09d85b28b5b25d43d3850f8f220dbc1b8835105ce478493c8181149112b627f898f0aca143c23684ad070e114a21bd27d1621108e2e684ec861b155c1b3873f0e7210dc061429d8a8612d209fc68f24e902f63108586802b005414e8533017a277c19e85471406123c09f880d101e3d4478d8eef2736055c07c80a32472280420e846f1e4228242a084bf0a820d2c095830d1206108a09fc54b0dfe28042ea813f1411151e2a5846ba37a0b1678d880f131d02f616280bd08d615041a5862b0256247a05ec0bd058a123c14e8533002a16b4406880f10323d4478d87cb1db6259c46a80f9018a48e417183b10e1a151c50f470d8a96107423784648b5b152c24786ff0a8e287c316853f2472487408280b705c60ef425e45478666175417b8691133a1c344f983550262288205ec29d058a14cc00a80bd13d611ac4f6813f13c61fdc41a89c888d70b142a0817e817b152c2ea89e30dfe20643e587110ef202f44ee42c5853a152c16285470b5a203c40c8f1b0f9646f451192d1145211ac7c945ad8a9614cc37f856112ca3e344c7846b86660bdc41a873f13a611ac51445478a9614cc3e787c3101e259c2b08969131e155c968939f14360d4c0c4865113a50b1614e833713ca)) (q (ReplayFast.packedGroup 6 0xcd619a8333136d17a63a590e504ad171632788328b6f0d747da45758c9e15d22d9c355223907e67e881f882fb05f485345ad8a061572118c54d04621c922d3c46f275d16761a1837a8b1328d488289c68af745ec4dc411f8196047a087c6a5021e485a2bac5e90ce915a605691868acf02b405a89c68aab1504443439588ee0e520e8c10b0a6900b601681d08a8b0d2c481451980060c2a27ec209212d08661a0821889c30d8c4a34037806e411226dc5330abd12b61a5862b0e4112861a9835513b511e639f88ed06920f0406085170e36188c0b685870d090dfe23b837e888f0d4c21bc533066e03b2214c46f08e62eaa1e0c34901821c72059d1cd15b102a68e5918f016602a4303860b0e910ef61a9896287771abc56843af86921a8438d43a98736013a1d3c5310e3d0e265928aa307122c721cac46f14010e262a5888486eb0cf47ed4293a562055a0c4c55503121b241494069909201a2188c34506f50c3673f8ec885a3198471042cb8c92009208dc11b09d90afe2f7802485270944170426d8dfa0dd20e4c3bb0b9613b20e2c5151fd106a619480f7109905e62aa818882cf15c4798411b892a1b3a06fc1810f49024e4268096803b371c6f381c91c85003e00e800f25da231a034d3631c25019e6e2806703a6071470040679ce607246f940619ce207146ff403980d601840fd4023872a104200acf53046900461fa83e91a19000e00a8011007201a40018a01004600540088815141214cc1a380670a961bfc505880d101e3bb478d8eef03ba472c8c78f2d139901a60088015007200442478023002a0d1c2ab80690412386c1b18e3b02e20afc39c8f3280d316cc00840678aae0044011913100cd00460118003002214cc50180691f1a18b450490af0d1e215c42d87f90f0a1efc8e580a3095901a600880031402280c011801508de149c504862b059607cc186869b14161cb40b882be8023008c0498f8d0c5a000c00a8893002201a423b853302ce153499c811a80d30d1c134813b06be43e417f842900d2205c0c08fc680230054049802300060a5c45c836700223934449862d02f24caa049c00308ee14cc0118015068e024c1048e1b06220d8c71d8171057e3ccc315817302ce06d42a68a5f0ac6203c27f90511185024e00184770a66008c0d480df012600cc2b28517101a203c78d87e30712081c91193988353008c00a82932355059e5e3852717a5037e29983a717a623bc5df402380460054449802301be082400a83470daa1d042ca89030c5606044a1929d1e120d8c41e412f8aae04ac43b40df8046082400a85551c3625742b980bd12ea4a72011c01500464dc43a080150b5a008e001802301be14cc4e68a0314160d6c27f878881bf008c3a0862b0daa005406f85431e461a6c35081670906379409781a9254a175c1bb82e30b82148c05b845482cf000c23b932b0aca20443a8880d1dda008c3a0801501be3c8c350869b0d0e1b540b386b303524a9408d85cb176a1bb437885e505ce208453b416782561d04791869b0a8613b4113816681bf008c001853308ee024c2b2880d101e3c6c3f183890eba081a049c53307aa20344078f1b0fc60e2424084ff178d008e001873f0046280c504834512fd008e00a8023012618b445c812f02f202f2049c00308ee4cac011862d002a1e9c1a388b90382031444a826d09c21cbc05e8589031e3f1c6b8862d084e09dc10b856510261da4049866b23122b1467380a3088e29ac9c580de81273ad46e28eb71a3a17d4308802d05a1008e36a80150126008a1d3c4770a6615342b1880d101e3c6c3f1875d0711081e5e38207177d0e2658f820716390c8e2a089568623155489842bf84120d1c82e8235253a19bc4a1818d09410ade2378a0c855b145c900415d821a48e2050c35106a6272a03fc503142d006634e81728007000c00a88930031000e00c862d00fe005401c812b0aae10dc00180a11f1a0ab424189e702ba13a428b85230a4a125422782b7072a06a20aecde5068e175c83183bd0646057494c8429109a4dca156c6b30a660d1c2e4933709860ab45148a351e9a2aac879818f05fe0acc07c83828143000c359807f002a006401c84370daa1d04791869b0d4206a49ca80a10a66130c4fe83370a96136a0d4c35f0d95000e00c862d00fe005401c8427025610dc2998217098e3f744a6822709da125409793371ed6059c7678e091daa36d402d85c5057e000c3bb877b105e1e5c2b481a906720d4c2a58f8682cf0c443a0412f82562534113862d090604bc22a816706450c4679186a10c5a0c441e083232532034c1d680b71e7d0c8e6f283471f32245c1928f0c862318b40128f750c42002c3318566856f1acc2998aab055a028605082f112d10ab62618ed314521a3c51a407f802a006401c843711721e9c0e0829712ea09b403f81790b0d0a5e106861882f3120c1a3818f072a17b47e38d71083101fe13686c50d7e25d4095834704ee085c99b8297018638246da864900b6161c2c4818f1f8e376c6b889c11a4e05e4016807e852f2254291851704da1b147ef9337061a25d41a380bd031e3f1c6b882ad08ce0a5c2368849135a149c4d842ad831e0c0c14b846d0cd61594673880f231a26c214bc44f0b42339c4d48f9d269109b64ba812b132e2534113812f090611540b3c0b701a5) (ReplayFast.packedGroup 6 0x63c54f85190a9213e49ce837b101a203c409881916063d443fe8f1b1dde1f843e5866107da49f4302868715f604a418c80c508963b6c9b68b0101f2028c8f4924115fe0e1c23f83b3124a0fdc288889a831f03ac050914b1391028607582fd031e12841b38533014214649ce88190f961c4493c89cb07022682050c4a1136a0d243f783af13a202848ef89ca8943276c29984a10a1e0c2a250c53313b6153425083230256274c27f84c3086e456435982e723ae272a10ac6a323a9063e07582fd13b208544ed84b90006038c27c91b1101e20640c787cb0e22272a25cc2fd01d6276410a89db067214c44da854b22f60dec4e889d3021a175407184f9273a203c40988191e363bbc3f087cb26da19841f680a30c0a1a1c90e924106e2273c1c386e708e612e22eac8b9091e175444a42fd81d60bf4305851903e618ac27c85332362203440788191dda3c6c3e5802126da49e4051925314a51c6e35a8dfc8c17182c304c3490e7e1fbc304460b88ee210a17ec0eb0e36146430584f90a920bf419c8987101e20643e5927924fa3bbc1f686870cc2181478d8531031e3b6c9b68a4901f2028c9d642fd89f20d1c19b91b1101e206478d87cb1db649e493e80f914a22c5c0c082fd206d1c6e41e8337229611dc2a58c17101e206478d87cb089649e45528a370a4e2a9c0868eef07da1a1c33086050a623c6c9b680a324823e241a88aa106e209a417f91a90dce1ba40d7925d1312390a305c4f9068e46c4406880f10323bb43e5802124f21c445a38a531632060430540eb81d60d4c415854b0a661c6c4db88830a311c6e19b854b06a624cc459801b1f12278c07c84f909fe18c4185923913c9143e27c86b5098512e61d983f6842b14c42fd40eb905603ac10a8003061614cc0f9862b273a203440788191dda3c6c3e5802124f226cc92d936c842b143c1a483670fde23b41e0873f018646ac326837d018212e438d82150cb219748fb8e411d4e105c15b450f86a6143c27c84ff06160c8c4df83e11451221635a91ae8c1346ac0618367017e0d2447683c10c9a12e406082150e3647dc32e80d68a1f152c00d44518a0613fc5f040eb905611441a980eb110a146209fc48f025622042878fdc81d7114419c853306a60dbc48e87c30f921a1c77787bf0bf604fc344939d061604ac2c483190f4e0704062833906a60dbc3e18f1b0f823d4448e890b0b221a1c37b88b326da03e401888a5137e27d41008609014e44a43db80eb034522960958557091e3f9c440884f09820ec42878ff9209a1c3454389aa88a314cc1a983370a9622944e284510a31229619b835326423e1c4598a1f09f2140c27f80f90616285491c8a26910f1d0474548858a920ce429984508b13252c2c4810d091e213c510488389f2006a432c5492291210e29983372702452c55745a78b4e4732420c8d90f2120f68a58aac906b2be48a88a3490670b3450b482f86a611dc7c547e9856a1fa4498482b866e308a3dcc5f50f71142634886f11082210c3fe8eef0a11208636386c101ba202240ec53d0dee25f403992b520b512f629f84bc902f1694337480988a63e041cf88a48f9f00443e747f9863a3f8a3fbc34d065d00463fb80110d951fde1f183ef07e234423f3cd1f26920f7468a47cfa72634720e7cd251d8e073c70347a982924ba44664325a5ce3a2216dc32506520c0416d47a58da21e5e95285d711011e2612588628ee300943b893188d33150434c84ac8c1b1504306466d860206c4811426f84de041486e46578cda01e22e8c73f11da46ac06185d10fcd05b639f88ed0cae05b23bdca6104c229a226fc4fb09bd1de634980ff237a3cec88c47498d2e00ea22ac45308aa0e84210801e84f73c6c9c881510a1a09ea0b5c2f702d518be317829c8e8f3bec0ee425b85fe26140c0804b04b6082c081424b8f5a1d1c0ff824a8e731ad443291268e6b007c0b7855488f3107439c416d91da1cfc3f3803b0c461d240b643c18e7e1cd423c43af91da1cfc1e08fd90d8e0eba1c6c53b07191bfe19b86fe8eef173c20a475d867a4a8a329c33d214a1a4c329451ba14a436428d424b8696092a081c1030212007a3a5d29123791d260f89032845f122427a822e82d70bec530416982d205ac3db45b7869216da39cc54f226d1cde97c87a910391cb64c687c10e3d1c96498830a8e3f0d4c5404267868a23f2028c0eb04ce014408045c38a7a3b8a111c22305ea1e7c2e145d38ba60f0a33bd3470e6e19da37fd1bd05ea404208cc009023118361a5872124c21832365ce951d660fac68f45d391f6174c7b582568d2f10642e684128d0b1a4417b8ce08ceb27cc58886af1581198629892fc87831cfc47683c10caf15b432b43af8d8207c40b683ae8caf193403c418f84d204cc1a3818e8c3727cc0558ac08c2b4734566438186960e02125c23504961c821c0c2690e660e02305c269031d0ede1a382b2876b0c1c22540a9876e0ed405441f38e7e07cc47691ab01861744060438184d20d8417e8380831f3bbc78d86148267060437e83470566082c1b082690e66063c0c681f1026648944a283188703415c06086c703623dda165d2251f76193416540ef868e08241c080ee8c0f0ca418f82a8850f0c54143427984f24bea301d1cd137517ee19c83550a9a3ab43bc85010f863bb477788cb2705))) (q (q (ReplayFast.packedGroup 6 0x40c095814f09da47e41948f728c634db44ff417d9476291c0be8a3889a336cc76284d11d7918be6d28e4d09a2397230dc32923f2053a30ac0ad0c35081e35a820713f916765cf859d1595184e826934082a714cc8a681528c1f176427645d586ca1cbc35f85d48adf15b42b7862e820f041c0fa46099ee63d6a2fac3db1d511756196925e8b5b33fc9828e528aeb120c2ba80dd058e1d5a2d3c80f10323bbc3e5870508ee2a1450444b5869218a48ea85430d421a6c0b8861d0ce217ac25a45a388ee27fa2c8d3ab142915e61a0853302a9157e72686131cb914be4d290ab13650aa61b18ff101820aa226dc47709b5140e8e593911389136e7ce89a8894309448209242889b37146c68db30c82113469041c981a2033c1b181fd039207ea240cc19207507261268187119d001e0e480070237046c274407180e203321c8c5930bea0e443074457891e492a1abc35722b22b22162d17b239a0b1451343fb8be2105a1e0c52f138e253c2d343bb89fe140c5ea43b5943e0dec50c4389800628248bd89ba86230c445db435789fe2baa184c4ff137d0bf630a8baa84cb04240a740a18a66202204ac3492285012e23b89cc803300640508afd00962c9c2a689cd04ca2c7423e852f012a000c18584f90aba20344078eed1e360ed486b409580962c9c2a689cd04ca2c7423e91491545012e4e68265163a02b423e852f05fa14642a484f909b6203440787b30ffa3c6c11d815702a62c94183830901f2012c58686b9228a031418c81131e1e0b0c58f82f3012a292a17ec9cd163a11f4304838884cb09945928345139a14cc8a58aa30a32152427c939d06f6203c4098b1f1e363bbc3f0810d23963bfc8c780a30d0e18148ff93ad08ee2c6c52582b580fa0ecc1fd4265939a14cc37d811f164e08542a68b1f09fe453c8ac8aa3161a3c8c1af826905fe017c8d486a10d361764474411f86921fba06fc57920fd006600c80a113be006413280df0a320284299939d101a3d442a48217056a2d8439f8f8d0186047c5ac42b588ee032c299939d101e3bbc78d880d1ea213e448085490b4608ec9d586bd231e2d6c5ac86870b221a2407c91e916ae24c432187b881bf006405080de84cb006405089df003202843578ab2848b453c55d424187663a820f0c1f703c235d20aec4770c61037e2408b62819b0df48159224812b205408683470606037a025c34705fe0bf200cc0a102ba0eec1858095068e03340e0824509f20d9c2ac801903e6012c4f789a70d72067c1798241018a46c40cf8357101a1e8c3d9929f0fe9090618c81431be9012e29985490ac2203423b80cb00960ad48a2807d014602b41208b8910fe2e1a120c6b90481012e29985490ac2203c7778f1b101a1ff47a88a7514ca23dc8e5918f0d7229b40518605243a29ac1d99249124900660868303030249c4025925d19de00620d1c3b31262249431b8511034509161a380cd038207cc1dd830b0a66099499f81f3048909962a48a090622280a122c5490ac220344078eef08ee032c15a807704ca1ae41209189048909965c790af17150916537852714e9068e4489224819b09a417f812900be37648d48319013a46d40d780d2812b02840ae83bb06161524122853309f2033404a826905fe04a402f91a9063206748da81af018a4a640698fcf013e0274123855f101e3bbc0d189bb141245ec8c78a010c0a14fc30c8457073e07c2123c46d09420e520d1c5330abe211c40788d315ae3bbc12388f72756463c2fa86431141033639f8814812b02840ae83bb061613e4122849d0a9202546b7815b256213e42998549019a26ec4f78a0904020d5c37b8561101a203c3d187b71e363bbc7e9824304ca098c0ab81551dfe463c2fa8031014e1a340d140cd88ee13e429985490abe211c4068abf0eda1ae403b824122ee28ea04ad2b10a66032c43d89bb13de28241008357019a1bdc2b0880d101e1edc78d8263012909161858549267e14cc12283490e7e18248a183951402157c7a18602877722e406287a70256379400185590dfa0f0494c82451fce04fc3598881118a0ec4271863b0a560e542a587590ac610744068a6d048219d2122d2b10776152c1bd824514110eee1dd8a02858f120c44f42458d5e2b5a0aec0a102b9081e2a484f9229e0b1a0aec20714160d6c299815d10120c2a0aec35b0c8a077443487bf0b5a27fc2a6883b131e0e540ae8a02840f12042ea85190a664e7440787e31e3620341a3893b048a2e441af826905fe04a48eb83990e66433c2ec8bd326e218ac14e8206848b1ff47a884f90d72090453b89e7176a0ecc4928511264909063d987a305e6091412088288bab12042ea480989f222123e4c53322b1197655f84ff229d182e279914e8bab1abc56c42b588ee032c49182b4820f056c08345ad8a9611cc2d644c38b2220c225cc4f90d6a08c210ac3490429128641091ab244a193432d88090d3a40ca1c0c45b12690bf6099903682fb0bc40be42c7858e1ae4565418f8cd2197406140eb84163e0a050c0eb014227240c78a9f0a3213e417e834b07022c2c19b91b1101e3c6c22587ef16010e0607580a113920d541c08963153e146401088690f7e0fde23b90c2870303ac05087c10f923bb43df80212706429c68d830b0d662bec9468b0285fb03ac05089c9161214c419c85fb1616) (ReplayFast.packedGroup 6 0xc2c34387410a66074c2b0880f1e363bbc76a86b51dfe20d2034c30306c6155c0958f991bca04fc0978aab266a04240458187012a3f7c27884950d4e21640fe403580d2009c10a8035055205f62a586d106161d0429981d302fa15847698ed5101e3c6c34786b5106900d610a8069004e1d041b1812b1f32379409782af040e053401a8e4d08ee4cda01ac12b06c63e646f2812f040e009c157810901a211b43a083cd072e1a5c0df82d11c9a156c6f2812f004e1d041918969129e0d6472d8db725623794097810906c600d414c828f032222fc2598d870d6612a43948a2714063bb42804323a5ae01146db42d18e820b4423b867485a33b4c6c78db51a4e3a74029859709561f4210ac069042a0aa6953810d100e213c260851d209a21dc0a1925c842b009c3a08533042a0c2c368854b03a6158c4078f1b1daa1ad435c859d10690856013853300d21d0413b812b1bca04bc08482151c9a4cdc228932b120a0e9c1ab4215879a0e5c10a84831d8636cc6c68e9720123d3c812421589063af20b1c53302c615942b183d50a9a253a103c109029e025491a82aa82c720643e5880f1dde3c6c4068eed039e45442c490b1134901a60138741055211b403492a7021a0abc368816305a2136c185874109f21b441858e811daa0bcc1034163872648dc905851d271a454c0a0808d10ed01a6154846d0d0e009c2998aab266a0c8c185854b03a605f42b0806902c6203c40888190b4e0e1c78d87510f96181410a84530146140a191c46d06c6155c0958f991bca04bc084811b05220a6c4a684ed09d6089c7ef8525092a0e5c45f85a5089d0b460a1862f06150aa601382a9055e0c2c368869d0e8215d42e9855e8393072404682d1098a1dda0eac53303aa158a157d2a708ae04ba154c0270e820a74013933515561d041b184c70aae04ac7cc8de5019e0344921812f0206046c0a6829f09da3f7c1e684830899046e04a8fdf02350a760e98e4c8393002c04681bf05a10256046814e804f1bec1a4802704d204a417f812d05663afc10781b502060aa2030cbbf21562e22013c02700c20c2c3688549012a0a7429981d30392158423b83228393009c03086d1053a074c04a8533061615242b181c906450a76181836324c21a8c157934f2382188c08383291145072601380610da2025405f8e3506060d2437d8485011e17c40e48fa4812b0d2404a91d50ade18a425a869b02e2120c335861d0ba645bc14e406186060d8c2ab812b1f32379443b8109011636ea013c027061601841c2837f072a13e41ddc5490a66455c01040b3861615240e985330ac22034407881903aa0c8c7768f1b0f9611f405990ab22a22b021c2c027061613e40308027061615940ea8295102a49843348e34852b20643e5880f1e3620347768549064602cc855829524f21972059d27901662efa191c80f1e3620347768549072200841e08a20852b2e5485f8b8a842b152493c865d05e64bc20eac8190f96203c78d880d1dda14bc8a881ce80c3009c185834923aa150c10a86290d0e074c030846d02fa14b49dd848902c6203c1c38f1b08a6113c051938d0836108405d803d070e11b418585490902454c1f384770c6105f623b853313ea456451441638a5a4eec244901880d305f48d84061804e074c314834923aa1a6c2b781710c3a0a7434380950da20c2c1b1813500c2050c0a6829f0646347475d8db11b8a0e140ea84d702c63acc7508795038901860348141028e47e414a83231d7636c46e284d700c21d8c75043238906174c0f241d389f20c2a034c0690cd64e2209ac30b09f2173a013c3230846074c173814d004e0dfc1ca87db08ee04d2013c2e7004e0c8c29983631f3216cc1dd8385085225a44a783590d6e46b2214c0c50692159c38e87210cca38f21c2c3490df60d8c148829f065e09341c243bb817e35642b2880f10323c6c3e583bb06e20e421ddc3710c2a1f249af41d38846009c1b18f9901a2033c0818de5025e0c8c095814f0b8200fc155868703a60dfc214846f0a9a0d541dd801a83a7371432081d3266e0eec22893072655074e738806103a607ac71b43918c0628020e7ca3b0e2228e2013c3230a6602fc6f2812f004e0d8c7cc80d1019e040c062812b0aae0d24381823f08da121400385c1029e0b9c34685b30c36145c4a682e30d6636641fe85e3039e25a49da894e839f16b433186691c92073c7138d431c8e2b8421883908bc70d2430d82e7090a0f34236812b0ace178a30dc71d0cd21c822b3c3230a6604ac28b894d05c61acc1d8861b1bfa4adc2b389068c370c8c29983d5101a3d4438684ff176d178e236856510221d441738e4d0cd24e144a686b31b321bcc2f18cf9034a379a2d9c61b1356267c4d385b313651a36173846d06921bec1b1868705220a7c197824d150e14cc2e7861b0ceb13fc4d6461b87aa203c40c8f1b0f9645441b88a3a88470c8c1b18f9902560d2437d809523aa15bc31486870d3605c430e80250c360a4414f832f049a19d433885cb084519d623684830cd62a1c320c5cf266e11449958533120a37f435b8a388b9f05f42b240698ce2173c034417d901e3c6c4068eed02fa45444d990a71349186e2b7834923aa1a6c0b883631f32034406781030256190485d861b04a919061a491d50d3615bc0b8861d004a0d8c7cc80d1019e)) (q (ReplayFast.packedGroup 6 0x150c31486b31dd104d609a807502c205f68a58ad082c304d403a8a02826b0c2c2a4853300ea04d40b1835502c1058e8a58aec826b01d40038a2920d2279203ac075026a1534235813f800e277c8a58ab28273001c18589df0c162aca09ac007025a3c6c407852d07aa282a03ac0750a5a001c0968f1b101e0f542a5894f11f101d61aa88db06aa153429681610a9a14b400389b700ea04d42b183550a9a1be419b852d11660dbc24f87c10f563bb41c0413586aa2652096d1bd13da46e455e411b860244d2086d0ab1dce259a084c4f31829001e13b80070031041e9bf939c82071c4456440f795ae26ec11d8ace810f152443c40758a9a006e1aa801a80c72aa41c49239140100fe8a78ad6804f131430781be801b15e40e74007800e00348fb8dad000e00346b8814d019e040c01387a7027e022c01f83831a51009e003800d1ae2033c081802d029a009c063808b1b0a08f40fa808709323d34369860721c5009e003800d1ae2033c081802d029a009c6c2909105560e0c33d8035a1c61b4a013c30b0a92001c0068d71019e040c01686b306c6053437e826902523afc01386c10d8e09341288331006a4a9c08385c1007a010401f810f098207c42f986870c3214cc24286710c0a0124031824708ee21c427c82fb2229012626d8f5d00d100d618585490d6614cc024806505561a1c806892d0b4a00d4338856108da203c4088eef0ea21c2403480750bca1bb203ac5330ac2203c78d8bdf0b2246e456f4069948a452c4d840498a6609a42a480c5011a17047e780f700920aac343900d125a16942d592a90ce211b42b1880f1e363bbc384807515ca26c2024c5330a9201dc8499353209a4aa4338846d0ac6203c78d80750eda01a2006c0071b5a001c0069251001a0c0c003802d02120d8c06780d1248e040c08d92a703ea012408682af091e02fc1d48894821b0b9c2ac8d8506fa04346778fd71ef22262086c30b184a256c29984db021a13dc0a2934907421212024c29f0091046e06880cf020600341818007005a042437e811b027e1afc3628135027224b40964139800e1bf4006811b027e00b435f86c5026a14cc06880cf02060c0c92382e7021204e47ba816319ce4cdc615932a82c704340a286c5245e34a42ea85ab268104e601686c5245e04e405f804f073a175209ac36305320a3c0c888be8237001c91780d1019e040c0068303005a04246c28f4d02363f5c33591530c2634a208dc007005a04246c28f4d001a034406781030606046c096d3411a51046e003802d06161524006837d06060b9c359904d028a105408d85a308ee28544c08a0e823714cc2b188190f960dc45d98527175904364d48a6b0ece28f2006c007005a0424006810d063204f408d85c50ae63de4303411b800e043418c813d001a00b40848d8506c63da408d86070cf606cc12b411b8ca20972086c0cf01a2040c6dd410984d204a417f812d063236ec067810281670bf450a90bf17b101d62a4807507222b94225831080eb0bec9d04069933e0b141da402d8ab22572013c26912a9001e0038027005a09a48e882ff249e0c8418f814702523afc0da805f0e8201a4155803f212204fc7684069828e09a417f81291d7e06d402f83630cf6401c43e813f012a3f7c1288041039a40344968816805b001c13482ff02523afc0da91d100be009c3a0800d029e1d8c3669007021a04242b881d3032e3a046938db51da6376c01683cd075a1e2a01ac4f700d1001e0038027006a14cc03a8141011e022c09f80b280d313cc03440b3861612143a086d109a20dfc1ca84770bf621c203ac0070606009c3a0829d001b04ac132813e800f009c3a080350236050c0a68149001a001c18586d102fa4a9c260807510ee147428a84be80eb002c1cd8485078a13447538477056d001e01380bf0e820d8c7cc813f000e013c03a848f0736225203ac13f017e009c3a083631f32001c0278075090a19da03ac13f017e009c3a083631f32001c02780d11c9a01d405983950ab60cdc23b83b5058a0c22059c0270e82390203ac74108da10241fe816309da36643a7400781a2155c1b1890f0322084412786350ce619bc0038484801b046c0a4814d02860b9c01a83630d0e0a4414f829b1fe2003409f80b3254e1a9434e810710ee009428e85150a42233419783ab041e007c0db83bf00e900363438027017e1d04299800d0016013c21285ab03920c2c36880b3073612141e284d11d4e0dfc1ca846f17b20d542c740b3861602cc0e98207026907262ab867d0f4a3f9a08dc035004e046c0e4813f02fa043494a417d8a960c2c0be81d303aa081e14a8564839314cc08482ab007e01240a7812b0616152c0be81d30ac20a540ea411b804e1d0401a8687023604fc0e4810d028e0a8c05981d3276204d20e4c035023604fc01387410616081c01a811b027e0c2c2a5853306c611b42b181d5052a1a9434e8107032e05c41c182588237009c3a0803506c6042408d830b0a960724103c4f9040d072601387410a6611b4242856303aa0a541cd81c88237155c0958f99012a225424793350235081e1858ebd06fe0eec1ca4187973a42ac602406997ca283c41f8ada806b00d40138069227a04fc0e986d106061d047698ed50dba3a0209fcde5025d021e953823d003e021c8bb4069804e00d4034854b0da2) (q (ReplayFast.packedGroup 6 0x156437e922f01e60c6406780d102de158c4078f1b0526028c08687751f96020c954410d8a7e12fc2608493074221da079c129024e03cc6c2832f1f9a083c0b785350479042e29980090616152403a853f0ab21bf48d592250c9a192432d86630f7613e41e18cb50aba3a8475d880f09a61e6c20d8529234e12441cf8024820b002403f807481af04f4085810510ed01fe31485d0804314fc29484210979002603a80090616155c0958fe700fe008406b810d08ee14cc359854d0ac637f44078f1b229203da086c07f00ea002418580d7000e0dd42ab812b1fce1acc010810d10e20e541aa938310c63bb423789bd13c6367413e881c821b01fc03a80090616035c2ab812b1fce1acc01085331bfa0e2450040d780ea0024185807f01ae01d42a080090616123c2ab812b09d23f9c2eb86b300fe00842a680070a66046c7cb90f9021a0d3c95283950e5212fc19a877f10c5046e2ab812b1fce123c27485410df6138c2eb889500da027c212816f0afe1554367826f003d01fe03a80090a7e001c18585570256123c2748fe7007e1d0403f81171f2e43e43d483270f4a18ec7be93b3214210fc21c892080ff01d4004830b00fe00642ab812b1fce1acc010854d0a66045c7cb90f9021a0d3c3d28729235e3df44358aa90fa6064208bc07f091e155c09584e90a7e225403680d30726120c932410d82563e5c1a791ac80ff123c2ab812b09d20d8c7cc889500da033c09a403f891e155c09584e91fce175c37d863b083e00ec7be93b3112a10f47cb831b11ad008601f837f0042452c03f40d78aae04ac7f3848f09d21bec2a084e301ae43e4137889500da027c39a40d78aae04ac7f3848f09d2150437d84e30bae02fc3d286cf097e12ec2b8857f02160eac413842507fa027c06b407f8a96045a01fc075001214fc003830b0aae04ac24784e91fce00fc87c826f112a01b41c992371efa12f402182a71f9a1084971403f80ea0024185855702563f9c24784e90a7e00843d2838b1efa4ecc271889508ee428421f84391f2e246c18d91d50e8100864e3802106fe152c01f402180ea0024009848f0aae04ac2748fe70bae282c00389ed05ee008487c86c3112a03743dd40218a96155c0958fe7141627f43d283511efa01fc21b400980120084086847708de26f2086d14b02360084004846f000e278c500810d13e60d042a4847307c228344e888e513560bd41e887db24121f043e1845b1dda459c265938282370084004837e8233259c4fe4021804200242a48007022e046409f906902c10466299871b1565045e2998007138e2b9c55e88550ac503ee2a48701143d016627c811880431524010403fa29214cc3708a208043452429980090ac6203c78d8391239a1c4c510400980b211dc299854900b2158c40c87cb101e3c6c40687fd1ea23bb408b8075000e00849cd88ff01f600c4052811b215613e435a90690012225c01f400991a613e42a486290f762b3426f83b3264a144445b80c90011046e19e84c715b21c4493c8791273e2b2c5238aaf069e04a48e881ab02360b6c34186cd0c9e0952010cabd00422aca08bc05908ee219402cc059022e271a09fd0691375045e4dd800720d226da02cc13f00b2045c44b811700ea41a4504862908e61eec4ff411780ea001c0ae87bb0c5205e202cc13f0a66152403a80070ac620344078eed0ffa3c6c85581970af24e4401880fb014e1c4c43d84f90d6a1c0450486290f7627fc1d984df09b214443ac80590013002408b41978a661c4c4ef413f8a6601d400389ed027e11b42398a17059a1eec3148a34827f282c2a48563101a206409f8f510f9627f41de83d102520d7c4ed89b311ca0c048e881ab237e285c19480c507663d1412a419188e627c20bcc46d13d60b340ae41638ac629f4236883282c3001c5678861156504fe40688191dda1f2c8558967141504d60b792368233001c4db89e30aa227aa03ac13500ea2b4409a816100eb04fc00c813500ea058c48a88b9018a131c00c8533137e223c4e982f706a60ef4100905b11661f0405880a701f61e8c12482430c6e48940bc86b313ea24fc0d0811882c704fc00c8135061615240b1801902fb11a41fb416393a6074c17b8446827f04d409f8ad1026a04fc0b0d14b140504fe09a8075000e04fc09581630a66452c55b83d510321f2c4b392791586058451f4163800e14cc4f28dad008e289c7d7899d13e904fe09a8075000e0c2c09f914b156e225c6d68aea827f001c4f281d308d246c209ac1350a8e04fa09ac1350a8e006209cc353273d04d609a8075117214b409c8163118246f20b1c337000e36b48a5897f157504e60958139237a3c6c3e185a8827314b400389b70a9613fc2b088190f96481c09c89dc82c31b2408d413986e20b9c0c44135826a0c2c2a493bb101e3c6c8de8138826b04d403a80070616152427993bb101e3c6c8de833700320dec6d68244826b001c00993bb101e3c6c51580132776203c78d8135237a006209ac013277620643e5880f1e3612242a4852d00ea156437e8007066a46f40ab89b7016a278c90389dd02520dec4f5854312c649e418989a30f364a2c08d841b093501d603a813502c623740be4135826a04ac2998075000e26fc51489e51406152c1aa92d10d0a0bdc3e08a27223a416c21b8eed1432028c99b93830906) (ReplayFast.packedGroup 6 0x239c4ee40a9801214649ce88190f96152400c812925b20b3c054927911ce296a054c519273a203c77783ed0d12198478d880d1ea21bdc2a4887313c6268c8c681570e1a107417d8f53086202a43d580f11b4d07360048003004e006416b83311b5a14cc0e489eb07aa20643e5927924fa298c4548b548393009c00c8dad16c214c432880090a32000c10490ef05ae277c2a484f921c20c7419888e706f611dc5ac8b5b275618b4343804e816f07d405b823c81270c7404941b7963614cc9cd88ff072603e40518160804f009c0db854102fe00220dfc667171106de0d084f9236211a401381b700120d2c3f78394836f068401382772186203c78d81b300120d2c3f785470cce2eda0dac003001106ce5158a02804f009c0048003112e0c2a013c0270011013e067920d02de07d405c82ec804f013c2998003004e0c2a027c003061609dc50484f90a664e74406880f0ffa3c6c0d98b25005a1acc23b804f0cce2ef40598bb3076603ec99281130a22238c18c41b38a66000c18584f914124e744078f1b101a1ff47a8854904ee013c3338bbd01662ecc0d1c0cb0345068628c8008827304e458f419782722f1a0c8cedf11fd05e627b87e8804717b4241802282bb11dc438413f8666476209cc4f3149904d635a86b9172101e61b088ed0e76195c03c85150c461c62091c37d2355046e4078819022e3c6c3e591bd12ce2e7208bc33d101e206c40c406986a601a2085c5df12b5042619e853300d1041e315860c820b0ccc87a4103867a3c5207dc54f09bd03de250911e81e7189416340ed80322c1a075c217001102de05b80ea81cf0cdc38a40d386964b7a059c393273623fc07c80a3016647a42d28160816747a491b84910d51027623e914681330be4998408d8a96042203ac4a3277501b6143822080b3153402c40698a9213e4545406782ee0be441b406388b24eea02cc35501d9013e2a38bc4806f048c137403589f246c2013c2f7020d0076359819d058100361b082e48013003400483670ab21bf403a8007003a22e40958131091e13a4007929911be01b4462827501a609b404e85410fed00760068019003a0c2c01a803708ee009a01bc01d061600d4299800706ea152400680190ac600dc4078f1b1dde2b943488708806f1524299856310321f2c4078f1b01f60e4409c8569052500d600e80090ab21bf403a854111da1cfc2e880c32356076438b86230c9a10bc4c59387027a0c62006c01d0012156403a8007020a0dd42998099019e03440b7800d072a00d40958131091e13a444a80371b76023c20084c10d0e11dc43882ef1e061c2201bc39508da001c17383052442181423b887122be0d442bd89f2806b00740068105061611dc438889700b1009e44b8870801b00242ac895d0d6602640688075019e05bc00e81050a66001c1ba8035025604c424784e9112a00dc0a6808f078e100420280272096019c2608dc500d21a1c384804f10b6217421687850f9609fc0064037806a026403a848f112a00242ac812b09d2257436281310d660344067816f020a007424e80071b760b9c18281c3009e1a1c2608fd1151e0e6c6e2801f01ce00dc6c0404f8a660dcc299800706ea203c40888191e363bbc3a887cb0e121bc4572806323b227ea01ac0090ab2257404c80d100ea033c0b78105000e013c01a814d011a170411e920d04de09cc91e8d850d520ae42058e74806b034406680cf02de36ec01a9153082e0e6c2f8823d003e09bc1824035a45e15644ae866b12b608f400f920d04de09cc1948034809f0024328855912ba02640688075019e05bc00e8105000e0d341b3804f029a02cc6c2895506520b4c12a40b39f9a4d44260404f803a1214004830b0ab2257404c80d100ea033c0b78105000e0d3405f83670dfa36ec0ad80b304de1b1c36082c903ea22fc1d284c12606013a059c5490a66158c40c87cb101e3c6c173800706ea02fc91e8d850c6a3f342608fd11b8a192c07b91d902061c045584099803a04142998007069a00241b385590dfa01d445c8319061604a409e807112ba1acc1758d851f9a083c260823d1fa20e6c04c8477072a057427c80f2813312142a48533000e158c6e2880f1e363bbc08580b312e60262085c4f7048104166d6800881e712c4438409993c2454455a401d80ea002400e8117117101264b791aa803b00241b386fd00ea001c299810506ea0d3400e846d021603cc024831925da4a6408d4049800e01d4004830b0a920d9c2ac86fd0252049c090902f004212440a18141247a1b4c04c8cef06ee18140f08ceb0091046e09a8fcf104103ce00380750012041400e810b08da0d3429f83670ab21bf491780f30632033c068816f021a3f2c04181ed0ee9042e00e846d000e04141a68009061601d41b385590dfa46ac912802d0c9a192432d87bb078613e40f280998a7e04a40938121004211549408098803b001c082834d06ea14cc004830b0a920d9c37e807502161acc08d8019027e0c6497692991f9e158c4078f1b026a055436386c1104203e406e84f902c23f441cf81f10c32192410980c301a619ac999806b23860074173884500d105869548f60827f1acc2a480090ab21bf403a8113024e048401084870ac620343fe84f909b904d691e82751e0d046e004810b000e04141a685330616152403a853f06ce))))) (q (q (q (ReplayFast.packedGroup 6 0x39fc76586e91d0902760018ad5179e2eec8918b228133000c56a9213179d00463e7801101321b2c1f38e9881330fcc9ba408d80062d7c3498bc2810f000c3558324810b000c56a930d16bd01d600184a708562fb2037c00325fd01ae001816b16be0be45394069800627a417b8a0680c7000c5d882f716cd01860018b23171a2f444558a7280b3478c012404b8ca20d940d583010fe24b6c12a86c7041e2324196403b8e0e1c2201ac00310dd009e001806e8037000c43a4019879a0212004c0030a25001e3cf8278800700640048007068e08240d0854906c638ec70d889302e23ccc12c806b253a033c302862b0a66000c00d80a30bf24db40ae9146803708241a380ef050208ca001c03500120064003889304120d8c1a38e3b1c3605c412c929d0c5614cc001801b0342152401383950ac6203477690ab00c22e3c19589ee806b002400c8007112608241b183471c76386c0b88259253a18ac299860503421524013837f0ac6203c777803b0cc20cdc01a403b801206842a48019000e224c1048363068e38ec70d817104b24a743158533004e0dfc2b1880d1dda000c00d8a0b00c2239c5e9401b868e0acc09482ff00be3fec1cc400981d6068401d800900960cac1a285330bf6006c48084f90d6a11dc22e8823114e08c2004c03b0a66006c02580090fda2d82004c5330342002478d880f2739002600c80090a8a028c01d85330342055c1838808809700ec29981a10036143c4ef403b8a66006400480030342006c01389ed16c60cdc23b83d5101e204c78d8eef0fc24db476d90bf014603e45b985450c5a2e147928eff063a1a1c4bf8b79243a48349208b6b0ba60e1c1d084f707660fe40fa80d51ad500d60138bfb146a02745a5401b834213e401a803b003606848d8880d1dda012c8558533101e3c6c9cd80f91dde002400c80591b3a3bfc3ed868713de13040df83a100d2213a02cc1a123622034776804b215620643e592d1171d012e29981a12362203c78d939b01f220643e58eef067a1524004801900963bfc34380590896018c42781d100d3147424980b70219018e013809912ce2e6202cc0270232282a025c02717a6259c5d4401b8096153400d81a1112e012c01a803b00b221840d091b110261f844078f1b101a3bb4299800900322ef440580b30c6e2ecc96c847f056a29d202cc1a120d2225c504404b806a00ec02581a1236220643e5880f1e3600240018019004e1d040d08533067a225c5e98b4b05ee49e40598a9d17d6174c18083b31cdd012e0d091b1004e282c2ee8a34807700640048533034200ec8d84035804e00d42998059009615342b0880d101e20647768f1b0f9606848de90ab030e367416e8b8a80b300d4299804b0a9a15844078f1b237a0cf400c800900c60d5402c90df022e0bd431b92d91525018e01a8533009615342b0880f1e3646f47778f211789012e01a8027034201d48d88a410bba301201dc80f1e3623fc0518544806b00d400c867f001100d600c81b50a6600d407185490ac2203c78d803b0012012c199835500b2437c17a863700c64b6408d406380ea045c549404b806a14cc0da80e30a9215844078f1b036a038c025803b804e1f7c031803a806b14cc01a854d0ac220643e592d1034200d4299854d0ac2203c78d804b836601d403440358a66006400481a10a92158440c87cb01e2259c02585450b2a011493c8fbd09fa00d2025c02700ea2e7a01ac02700ea2a5200cc1a1011a00d48348018806b00240468087006a00644e681090a660f54316880d101e20447a887fd1e361d4447f939b036e029402588971649012e1d984f70a662734084804b11e2152479186870d6a12e437684d90c7e18e42f08511091615ac49280c90e99023601a8027164e00d4013801902fa276a043c035003214cc05080a90012021c09a808d00ea0d5459c811707a904d6054803500323c8c34390690271021e05480350a660064084808710c22cb2043c35500320ccc043410990c22c72046c04b164a023458f40a9806a006401380751675028601a801900ea274a01ac03506b60284004406990c22eda01ac0090a3201a400c803501520d4c41780090a321524298870304ee009c50d811702c502a600c803500121464031854901d601a4213833f0a621bdc0138a0b12922f1c29f862d12760f544078eef04ce1c2438584870a461a2c34a879b12f217dc5da861102f220b432187448133009c084403b804e1c0c0da80e30a9214c45f888e7143500d6034801904ee002428c803506a602a400c85330666210201ac153001214642a48019004e2f4c5058533069618cc7918687006a13e4406880f102224ec7a887fd1e361d4447f80a3243a2ed40bc83b30132249431b8a770a22188426c803b04721acc336813482a700640048519004e2f4c45a819680d3006429980090a32054c199806882a7009c00485190a920064084ca0b004e4d7c5df8533013a23fa078c549004e2f1c9af80ff09e6054a054c027141604244f640a181421462013c0270152001c1a3800305ae0062054c1c9004e00642ac895d0ca20d9c004800304123ccc87782d70a664384062831d06620734054862d001214642a480190a664e741bd880f10323bbc3e583ed24fa1a1c0278b4f24f24b6452e40a9801214642a4939d10321f2c93e80a9169a) (ReplayFast.packedGroup 6 0x8ec132800306e21f0c78d91bd04f21f0477681290ece141c0c981a120d243dc174c30b0d664aea0c9c003004e09943b3850b042e08ec3e18f1b237a09e485f82b50f823d440168047255e1b1c360830b018a037449287bb036d019e30287990f76019c0db41598c6e194445681a0815f0d444b382e904c2416c3e0850d0f6d01260018049015e08f2024c003009202be29d87668093085c00180af010a14ec02480ff04fe064c10b8427017e02140578d3480930cec0248158840f081c07682f5037d02d605580b5055d0afe2f582be85ef0bdc0df835b03690bde1aa8353030d09f607691bd04f90a9e159828f054e03fc122416b894e05aa178c1550a6e0a1a16dc337030e08e43a58274854f000c0cb8a67051d09a61758e1c8297009c18182b9058a052c19b872c84b742fc0d94219847a0a643c6827e841b141c77140c98e820bac69580c882ab0cdc85f8155048e03fc14340878e82021a0d7c25d03924a1c14e41ab847a09fc7978264830b06147308e6307de39920c2c1851ce20f9473d418587d20f8c739415d83c2079410781d3237a04fe78e813e82670a7c37f8280820742fc14e40b186661c7c3da85988143025c1ec8d22812f01a403683ef07ae3462036c3f307e217d2035c587218101a63f3934907ea0f7c75140518dfa04cc9a083b680970ba413081030a6e08644b340498f061e043d087af00d9006e4279074800f1adc13a400381820ac4003801b000609dc01383af066e073417d86f70a7a052c02582b906a60124119820112fa0ef460892750f6e1f0c3448f1b23961af405880508093096c0e380488007001c060801b00d2000c025815d066e0d4c8e980970f221f043e180a10e7e05c4035829705ee000c777823b021214f48d29275030a090434386dd0dce07c48198e510bd600920b8cf1b066e02ac8f8827b0475028600380c11f260c2c00d80690006012c0ae91d3012e3d4495791ab0186048c06286370c9207c4011893100c5025e17b824680d70bdc124401b800e030400d823d00d605c4133822f04fe0cf415980970d821b1c0d5872f01421fac0b686491e36099404d844b23e2472c12e82130146037497a41ab8182001c04b801b047a01ac15980c3067a0b343488eff107e216c10987850896472c12e80a3052e04d40f840a1800e030400d92af02e2099c0d580c5047a0cf415986370e5e19241be809b12621234031802304b9025e0608007003608f4173806b255e05c4133822f04fe00dc09482b306c246ac17082df035e0c74194884b00920b3404b80a1107e084a0d5c0c1000e006c2a781710615060686d821282e308f40988f9304fe3cbc16640c185a605c400d4007800e03040b8c2d305e2009c16240c1800e03040b8800305ce03540ae8353259905c617b823882bb0bdc07640c78e8219ba060c027000e0bec0e7819704d20b9c1af91a9018e06c415c83e104660d1c0c090570e6640dc34380c101f247940e640078566001c013806a800f0acc003802705a5001e173800701ab0d740d5812923a246fc16d8271019e44344648170800f0acc0da8027047a06fc003812906be06d41ad823d067a0b9c06a80cb0aa61914246825d02ba3c8c0ee886310ce3c6c3a9820d237a1a7c13f420d9e4618b42c1820d0d5a15dc153877104ce023c498824e841b3c8c316835f036a0094310820d0bfe4034153897904ce1b341e1824f0d6a24da0aec1b50b02099206ac27105be1b0c13380d5045e1a6413f4007837e0d6c37c82b3042602ac1008007251d03260db80c902b906a624b912103520c7411a430787860f2463541e387ce078a0b5c3e90f9a3cf41554003800605aa17ec0030ef50be6001886c85df000c31e414b8006052a176c00312a50596001816483c7000c0f142d580060b52175c00325cd0b9600192b885a7000c96e42d180064602167c00320250b360018f568593000c3d842c780062272162c00313f10ae600189d6856f000c5a142b580062fda159c003140d0abe0018a1c8557000c28242a9800625c2151c00316290a7e0018b52853b000c5cb429b80062e4a14cc00317190a560018ba48527000c5d3429180062f72147c00314490a1e0018bec8503000c5cd427f80062f0a13ec003166d09e60018c0084eb000c601426f80062f8a136c00317e5099e0018bc884cb000c5e7425d80062eea127c00317610936001890c8493000c55c424780062dc2122c00313d109060018b74847b000c5af423b80062e0211cc003170508ce00189c28463000c563422180062bd210ac00315c5084e0018ad48423000c574420f80062982103c003149d07b60018a4283cb000c53441e1800629ca0ecc003153107560018a9a83a7000c54841d180062a220e7c003135d07360018a308393000c59841bf80062c8a0dbc00317cd06d60018bd08367000c5fc41a1800630320cbc0031465061e0018b448307000c57b417d80062fa20bcc00317ad058e0018a1282bb000c5b3415780062ca20a9c00315b904e61a0892a826b189c97a411b86aa13ba08cc6c50ca9045e0b8832d04b10426001918d170103c6316818281df000c6068ba71706256460140eb9c2e383c1e98e1081ab000c5e88f29179d03260018f2f17b902de26a84d309921422054c39323ce1c3c25d40a581420c3473f8e830dc63b5a050c687103e)) (q (ReplayFast.packedGroup 6 0x2c40748f93002602bc117816d051d03a609480e881630bfc09480b101d3065c2a9824505660cdc00182a720d20ba489540b185fe091439f80af8566025e44681cc80ff0ce41a18212800f047c013800700df0cf419b823c809709741998246800f047c016804b004e001c00740458e6e06d2007c2d5041e07940e881e1027e112a003c02d023e003c025802705aa01bc3158007046e151403f8f5321020c1470c8e0f086206ba003c2d50c560d2c4a192d3000e165411a81b904164b0c182896c800f0b54315834b1ea60114114906103324c5c30685710ada1cfc08886cf060a35fc70f8e0f1c3a12ac003407f860a34f2037c02700fe0b540378061017e043c04b859b209642540ca9310812f084c1189257042901fe013806d83da01240e84061848e0124124404b823e003c01680358a86012c6d6817f0069012e013830500fe018416a82e5009604ac036867f1e460574847915506e204cc0dd87c10f863c6c13e819f1bee365415e83371eb20b6a036c2e505aa01bc04c83690f821f0c7768f1b021603a40e3404b85ca0c1416a830b00121b440368c9300de026404b820f03a6012c0f24097860a0b5404b8dd72096065484e91131092222204bc177263e08e203fc061004e0b5431485d1007e0c14172830b00121b4472b8c9300da01bc3dd909906d2375c3e08099012e087c10d8d4f0f6e1f5c17e807d1a0d01b616a867f06e21f04776806d215608e40c380b103a9018601382d50c520a6410c85d1060a06d435b803f0da201fc33f806080ff021484c8dd6805b003c08f802d004e01fc6d6867f00de026400180af001200fc10c82e506da1f0c78d80e9a372001e0038280815f01fc6d6867f00de02641b1823f0006070c0ec819d041a0b941b587c10f863bb43d98f1b038e08e4149812d01562014057815104ea03a40ff820301fa00fc1298c130da21824718420d80fe36b433f806f03b2067404c836300060a640da823d04c2154c05583590e521ef4329886703fe09fc3a9825304aa068c01f80c50c6e1c94127406f80de0cf411e41d98006076414c81b5047a09842a983591f89076604c800305ca0dac3e08eed038e08e41608292838f083439440f18d6647ac00440998006084c11887310305025e0be824f0e620a6a03fc0030c52150c01a817f1e460bdc343802700fe0a640da81bf047a098419e86f90f12077203fc027066e0bdc001836b0f823bb4036807f038d01b6036829280ff0dac3e1826112f6092c0ba8317046e028c05740358006009c01a873f00fe030c8d587ef132608648aa86370cf60cc434382d106d21b4c3e188b91e36031413e85fd046209244af821080cf061c0848182806b000c04b802706e201bc3e180350472061c04c8182806b0dc43e08eed00d900b608f800f005a00d414c825d061a02b405b877d0f063bb43f284350c0a174485881b4806b000c01a82e500ce0ccc90d87310365019e172921b053900d6001873f1b5a030c31b8035053a07243c680cb050e17f42a088bd042900d66d680ad006a0a8c29d84710196064201ac6d712cd00b60018027053e091c11e83512435003e08f8067001e00d411d400f84ca0a5449c826504ee1e3413c89670f863c6c85f82b5034606dc3e387690f821ecc1308351000606842ac8475001e0884055817101c20adc06286510bd1003e132878d04f2259c3e18f1b217e0ad40d081a30ab20d9c16781b70f821ff47a880f1003a0adc01688d10256003c462863a8347120c047885e805b153c27d81a2803b0d9c104802d0ca2007412a4067823e076414a82f304ca019c1108035060a088c0ec8379052a0adc0e0928684471d047104067852a00d410b81d904ca0d44179823b00920ad43bc80ab0c0209e411180670f8d047e0e682b30006047c39f833704f5047e08f82ed0066150414782c503e61e34122411f85660cdc00182c5023e0a3c40a824504c209ec11982b3066e0d446d6807f0ba20ae405f80b50c0a30a4844411f85ae1a1c1198003058a0acc1a882ed223a257c157811f04890bb61598337000609ea16bc2330566000c162835111124474157427b8566065c176822d8aa644aa0e3c939047105be06581be821f02b405a8214821704b413a410986660266055827a809b0ca48b140478216009c02380e301a2033c01681590d8e1b0402681ab047a026401b816f0d2203740fa883f0742084c05c8160809b00b436086b3021605640018559004e011c071888d0a7a0c243b3824104920dc401b80d705ae071c3e181f51e36042485f822d009a4c0c92082468217034402380cd01c6073415986fd019e000c01686b30d8e1b04184828f006e07d408582451e120bfc087823303e20cb48bd8619055d042e184828f0a7a1a4479084b110ae13ec3a881630dde170408540b7804e199c11e409985660974238841d0a9e099429e83630dee000c790809910a208247a887ab016e118c77b8464861b009c10c43098d1e13d488a42fb883a11c4219425984ca0acc0c9853f014209720c9c027035502861a28027089647bc11e4097842606fc77c81b480db077449c82a280d301a404b806d0142345a0acc265004e08ec199800302b20d741b887c30f8e3c6c3b490bf237a0ad413c803703260b2411092d9041213840ec8259017228bc062921d08da4cbc0db4193804e) (ReplayFast.packedGroup 6 0xb4328922101ee3ccc182801700860252016c703005a0be408d82188037006c0028063090608fc3b180350da200f40e28007001210041ff87031cae1d046968e0d1db2162c0d2403d80361d8c002806309060d8c005902b1e66005c01e811c808303f4032401786c602ec7e791028017005c005812710ed00d62ac837d12b9006e0028063003601040118013004e0b4c01a8305014e15644ae8fcd1a5208243dd826880cb000c0534041800a018c2418041072e0ab4171404185c6125c097401b800a018c24185f124f50016020801b01a20f340038703000a1bf42ac895d00be0c1403281190d7e04ac44a8f7501ba434428b8523092e443c355842f03ea0afc1d1818b0b61019600285590082017c182895d245e1bf400387030026006c06883cd078a038c6c2923d1f9a019433582bf0d0201fc29f806880ff1ea4034c2eb08ea3a92032c363029a01a40a28439088610bc8d981ad03f1001603283cd00360d8c48880d1000a422c003870300261d0403f866f0c0a462c04c406580ca001c38183cd0e82017c07880871d6234b41ef8ed4810f1b440b3812b1f9a22040644065829a0106060801b079a029400387030082174c7ef90a10aae04ac02f81191fce021a020c0a500ca006c06883cd01160104048818501a2033c00f80b104a206b433890ed01ba09cc90640b186c607dc83a85af01d64832020c04101bd022e052801b01a20f3404592691ffe00f4058408b814a07ac00387030036033c06883cd06c6022c2f7801f01d648341d680b10ff6224c7998651010d03ae19482730ec102c603284530cca02c206fce111c260f3c70740a5803601941e68013000e009c38180a501f502e63168237017206a400f40a581a200147ef85d701be0292032c0651c4219ac6788e1707ea3852032ce21000e1c0c3a083cd003603440a3815f02b638842e486690cd6198c067895d221e428407a80650026009c1e6814702be056c080804101d504060688877012212646cd8d850da6066c8fd40f5889200f48cb843b10ee02ec8e38529085e03d48908d8480cb0d8c7998065046d03f6381800680d3053403440a78012221a00dd25506160f342e98007018203f42ac922f0ca20c644ae91f704ae04f40a18d8501f617647b480a70cd63de434081d7003607f207ec70300121b443a083b31d6103ee7098cf107b63842074c41700d2018a073c05f047a0c2c35a82170e06001c009851b04fe039c05f938d0c521eec06a80630fae0f1435881e1010a3072073c30b0e06001c02f801301ce035618080d481cf085c024808504ba18a490e909900c634e41d990c11a6d018e12782ef02c603ec03180e9036e001c0b680e70521018e07d816302fa0d5403185c3036d018e0b180fb05de05f41aa802700c641a4073921b04de0a4401f817881f7058c01382ef02a603a40db80fb02fa0d5403192d124361f040bc8eed03ba19fc0ab40fb81d206dc0a980fb06960bbc1998163004e05fc3f780630a561504808815481f703a40db83531b5a055a074c70301d20d441aa8353053605f40ab8047255d03a634282ee816b11e43be40b19cde399c1e78e78814f0d8c05340af8daa325a053c5c5022d025e44681be80bf009c009403b802600ec013829f05320b9434280068077004c013800300de001c01d869104721cc411e403b8026001c3818741004e01bc001805f014e025c185853d133200ec0da40978aae04ac04b40a78e06009c17c8193095e141c4cc40979fce123c0b387a91f9a3a2202fc7030a56266412c402d8aae3f9c3cb8f7c8027029c009802d00a34abc6d68046805b029c01682b3066e000c0cb855322561acc35a830b0276475c058401385660ae41a980130466029c19b800306d21f043e18eed1e3601440ee819680a301440f9816d048a46f4147405180060acc0e6868519c21af4122868701f20142009c097014e0acc19b80030026065c153855300be0136359912a8027025c14780a7025200b400182b3255e031400980af0571004e05392af0dfa00b40c48047009a004c11785b7048902be1a9820125121f043e187a31e36090c8de819d04d6091204bc0a7056602bc12280b102da025a058c0e9014d02be053812906be00b41598337000604dc02f83990d660674057822d032d02be0e680a705664abc02380c522520ae2053c02d05660cdc00182c7058a0d4417687110f821f0c78d80070dee1a1478c8ce100e6472c35e8245051e1a1c30280a301f2181c0578233016a15f430c924102c60e7c05340af85660b1438887c31e36001c8e580a306a2000c03986051e320a3c342824505da156419b80b120ba494c062815b0572073c057872c814f00c43fe821d014e1edc12f82630596040435985870ede004c3a1811501f502c61a382b3058a1c443e087b305da0d9c37e8351005a000c45c83190026044c093813d02421ae4161825f065e0a940c6884c815f1acc35c8fe7061500b61598337000602bc13d80af005a0acc1628305000603f40a181490f863c6c2ac8351000e3c64670807323960a3c34386050146042c086905d0161042e057802d05660b140e7830500060d440038ce102860c6407b80c50572052c0cf86b30db21b6c4258e0481fb0acc30f82c4805b0c0c01640b1816a08ca016c2b3015e0b141a882450d0a00b2057c2ff048a))) (q (q (ReplayFast.packedGroup 6 0x1a4411e402b80aa006401580291a610026004801280b3004c04785f103f600ec00481c0803f011404785f111ca0d7c18092ed2532119c01c81fb03fa007c42681b102be027c02c866300c5016602c82710b0a23d411580c680b305cc02c4045802601bc04785f10906017447290f906024abc18581fb05ee0674022836f0f821f0c7768f1b21ae096a02ec05d0cc6018c0a183190075018e0018e2080bb023c2f8805b0076070418c814303f5016e1b18f62808b097402281be80af192404d40538a7206d2027c5b50b16191c41c80b4803b02fc1048950802f08bc13f400981aa001c01d8559245e257400480a104ba001400b813501790026104805f000e00ec2b990e10e06000c037801d053e002429e91d91332486c03987c30d0e0bac060860520a20c74027401d80be001c01d82090ae6033c0ad90e10ab2000c0378691003a011c6708f2101ae0c3c42b885b0f5e1e14144810302ea02e4002402f80be08f40ac81931e421a44050885b23ca09743c280f90c5a472c051802f046d011e14f8f2f050100be7a98160804b371c02d8ce30116009402d8ce31b8e014c02a80571b2236e46e1802f1b7e01ec6e486df00b900be02d8ce300aa36e402b8dc30bb6014c6c88dc70dd21b8c6e787731ba1009602d8ce300c6372401280831b8100961c38075004a374c0318dc9008e016c67180811b860c2c201802f044e2534332844e80eb371c0128dd11ba61b8c6df80631b92016c67180811b860ffc2018dc11b8a00bc03f86650292372c95d80751af501fe023826d085619946e5402f9b8e00946e886e301ed009602d8ce300fe018c6e4804700b6338c6e383ff1b8200946e78fa9094a1f5440180b2804b018c6e485cb0cf6167c012805b19c60ffc6e0802f008e371c06f849d016620047a480b10b26372c02f86170881018e02d8dc70bbe1bac36f8dbf1ba202440318dc70dd636fc0488047012e0ff46e0816b01f5025e6e386e51b9e1b7c6e886eb1b7e19ec2ef804700b6338c00882a10b5635ec01580190ebe200c059849d01bd024602d807f19c5022e03c8dc9012e02ea031c1c300c5020e1ff807f8102370a02ec3cb1ba1016e02d805d081a37240538dc680bb016c6e3805d080e01fa02ecdc300b6022c208805d0b7e373432f8dd280bb016c0458dc31b82020c6e28dc70282364402e87dd1006024425380b28107020c02d8dc70192370c20380e8819340e46e3408b9b8e016c207807f814e372202dcdc700b6370c0458dc900fe02ee0648dc480b7407c6e385cd0bae372436f8dd0808f011c02d40a78dd6020e0a68dbe808f371c04a8047080e40e46e140479b8e011c6e88fe50dc603dc6c840479b8e025402d8ce30102370c1ff80471b81016e6e380951b921b7c02d8dd080c73d1c0de405b9b8e018c6c884cf1b86175c6e484c70dca374c3758dcf204e36fc7bc900f1b9a0ac417f8db90b6a0534041805b037a372c0d3858b0f26209405a4091828e35ea031c1410122338a023cdc700c6100c6e285cb098e3d6c6b280d9008e372c32c80d0812302046e180a709c902066e380810121029e04083cb1b8502066e380f10102070c05384cf1b223da46dc81cb01ed02066e380811b22133c053408181ea04f402b8dc71af600ac00c80bb0102373c37480f6817735ec0158dc501e20ec403b8dc71b22053c3ec8db908be02ec9238d64810303c403b837701d63704040875b0f26037491e84c7014d03de0a18dbe81bb0ac416c80dc81eb03ac6e084091b8e372407a86eb1b7d03d66e380a7099e050c6c840a781e203ac6e0805700ee371c07a8dbf014e1024074c6eb1b91029e6e983b11b8e03a42d080a70fba200c05986e9093a037c6e740f59ba6015c0758dc101e203dc6e78dc701ea12a407dc1491af503d66e380b30dca1ffc6e48fa3014f029c2df80f481ef371c2d580df093a02cc3ff8fa3014e16e42df8dc901eb197c6e640df8cf6037a078c3b11b8e374426686e31b7e171c18540eb876201dc1c384150192104a06fc05f0d5903767f68db881b705ec05a40d188c23732064c66b1ba5030614e805f06a20322025c0c10095032634282468183223402f824680970ad400380c10366017c123804b0026000c0b292d10f863c6c178804d8aae04ec7f385530099030602f82470e7e05b47c9830b045e0a1a05dc1e703d203a2054c26721ae06d2044c2b703ba0682010c3930df602a401084bb083e02243a440b782b20ada05ac3cd0bcd02ce1e682aa81630f341c740a7879a0ee2031c3eb00c501f603e8062814b11ec031409988ea018a04bc3f100c5025627d806281230f7c031408b87ba018a043c3d900c501fe1eb806280f30fd403140698bca018a032d0bf016d011e01781e280871cfc03c404184ee02ca01ec09701d900d624784e71fce0494010402d84ca0974133827f0dee14f405a91ca8023004420c806280373ecc183400b8766018a004c35106a60a7c02380ec800b004c013800500c6120c00b80090ab225746c2800b006a000c003870301c63f3400d802d0ab2000c8fb815b028e04341758e6d1cfa133c6d5402d800e1c0c2419153072609a200dc14d07f60c12004c0070e06004c36880410e8200246b18ec501b6053469640178146005c30285f9000d005e051800500c6120c1b1801b1f320304095800700be) (ReplayFast.packedGroup 6 0x5400781b500be0dc411c87c30f8e223478d87990342096c314800100461eec06a81d5002200c2000c1b50026005400183710f863c6c12d805f047222340d0803f061618a42a087c50ea20cdc01b84ad00661a1c00b81d5009e0004458851f096e008200bc1a30602002c00d400f802e004c02f823d001e00741328f210302214477681dd037e0354017400f80260064009805f047a0cf412e844b0f061da405680d5001e11c401681e0803b017c11e833d002a00fc18586b5002618a42a0805f047a000c00e8213095a19fc34382f7037e05bc39c80a9044a02544318315051622c200ec01301563be407381be802f005c00e800300260d5490d805f00de00540268164803b000c02f806f002a00fc98f830a802f017c1aa86f90026000c03782dd24361f043e18eed02d23c6c777801719c2154c456801d2255005e00b8012805b01f4072402380ce08e200bc159011100560098017000e1c0c0c980150026017c00b802305ca00b2011c0070472093411e829f06aa008c3ce402d802e001c381805f002600540778f2f0f3a0aa41408023a38a012200bc05f002601bc00a80170006008c016827f036a06fc04691bd25e61df418a87a3225900b600a805f00de005c00182f706d20b6c3e087c31dda3c6c0ee827c8047000c17b8239047a1d1c076401780be005406a8017004608e413a81d5237a1bfc17a8781061e1ebc3ae4023802e0354094805f002601bc1aa802300060da43e087c30f8e3bb478d879f0f5a1e6485f82f10cfe18a401e91bd0072084401682bb21ed00f612091b9049100e68de81d3042202ac141402d8d661a1c46b87f9033a00b48dc81390482074c36c828503b500b610886930491008e1aa86f902b214f49ae879d238a1f043e185531dda05a478d8eef21ee1cac00ec6790089005e06a805f047a09fc8de87810f0e1ebc42e827f00be08f407f806f000602341468f2102ea02142ca8264802b017c00480070a7a1c0c009800305d60c344cc80468023060c0ea81770471003601e82b68013004c0048003002e00b40148099003a007a004c003002e4a5c00b801300be000c0288009001a11b400880991e3646f400a8211111a0b243dd40159e36004c02f8017021247c413e816d016d004612480ed01964a242fe87c30c6e010c0b8400d802e004c02f8003001a092407680ab01961dac944400d8006005c1b880170f861f1c78d8769237a0034108888d02da0882006c013015635cc070400980a2017c957929925da0044316800300121b241be80550615002609489911096002400683011c26385c0438e10802304a4316829706c20004011884b001a0c0401c809305bd003691281291dc21fe4170800d029a0ca400a801080471b240f8837d0045005e02f823d0026014c7c98267002e05b41328f9304ce030c09180a100ae09740798055812a002c716405380be08f400980030e7e0b3479081ab014214f4348885710b604c412e87510f0a099c02080950dea01a400581e10602006e00d8e10809f025403486f4809701c439e80cc8093154c1aa87c10f863bb478d8eef21ee1cac35d80458b7a18e477f918f23e2130a018c07d00d2077a016c001090900a600f800f011e004c03287830fca14ec05685f100020bec1c38010801f000c009800100be01bc007801f005208f420e844b015a14ec3c181910ed21f9406280e50866384c6a08077070e0c144a190f922a500a6007801f0006000400ec0291c25003e0098471003d00062418001001e00b4025801c805b120c000800f003a00a602f801305ce01bc3c7401d80be01bc009846d03c2097411e802b089614ec20e80ad00521df43c1819104121f9406284330ae60e1c0da836300b61be42a98f990cc61eac069848704b22334016400f8026120c007801d015a097200ec4830096004c056800f80be00040098483001e00ac00e806c8057084c024825c803b017c24180010026003c03080bf05ea34f2007c001090611b4007801d0053017c009802904ba08f40b7853b032100a602f806f002600ac3b480e1018a00c401487c31e36019406581c8805300a41b48cd7040d00c616892af05ed00ae3c187c700ca00a6123810503910076241800100be004c2368209003a03843b28f1b11160194003815904ba041c178401d8906007400fc04b04b90076062805f00de0004009848308da112c3c1876901ca01dc00f82d5040a0d8c00e401f8026017c037844b0f0e217429d8209018a120c000800f06ba3d8c33180d302b24c6c3f9823c801f017c037801308da003c0e8820f03c214ec0c880c5255e07541aa838c8003120c000805f003e1c0c00380030026043c05f83011a79007e00080130906007c04e800306ea043c05f85f1038611b46a28d4d0cc619a43a08d491a8e1c8c027885312521f1a00fc0010906004c08780bf0be2070c11f8d451a9a198c33487411a92351c391804e8003017c0004019837e014c12e4009a356198c91240018906023c02280c5003e001c02c82e70076002494c81c11f7a04d40ad8149031e17c40e180130002198c67f8e591ca637c42c5802a80031c0c23692251f9a01540008de91c8635146d08e4f00521f641758e2f07fa1302000c0010b1a162c72a4001805637ac6be8d3b0b6a00c400080b502f60062015c5bb01b600aa02ac75519fa)) (q (ReplayFast.packedGroup 3 0x7c0d1803b052e0014025806b02562642002c001000e0024001870306e21f0c78d8011002a42fc00f862d007615640d180992396028c11b844506160014005800d1c2238b406581ef0eaa01e4717400980120004003800f000600541b887c31e363bbc85f91cb0d7a463c77f801f014603e4302868724823d4c8c64009847a07840008007001200ec790885b0f0a215c3a88003060a02bc348853d0e0600542ac804100d2013c37780e30d6600d2004c00703c20974056802900fa02940044011a3e20042007c003001e0004003853d0ece00464468248801f0054042802b21320092004c7272395000600480030026) (q (ReplayFast.packedGroup 1 0x8f400080070d220a6403780a11dfe060412e885710b618b43d78785221642d48e540038002001c00183710f863c6c00880092396028c09a8015217e) (ReplayFast.packedGroup 0 0x980270006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32102 : (runProg 6 (evenMask 217) (s32102,get4 s32102 0) p32102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h60 h64 h76 h79 h80 h88 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s32102 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),(R (R Z4850 u72 72) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,(R Z5845 u112 112),Z1848,Z1848⟩,⟨(R u113 Z2720 113),Z7606,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4008 u72 72) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1322,Z5380,Z1322,Z1322⟩,⟨(R Z2056 u56 56),(R (R Z6488 u24 24) u88 88),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u113 Z2933 113),(R (R Z7717 u64 64) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4425 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1447 76),Z5512,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u60 Z2256 60),Z6829,(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z920,Z4672,Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5645 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z7230 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1116 u24 24),(R Z4875 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1906 109),Z6020,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R (R (R Z7642 u24 24) u64 64) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4031 u72 72) u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1349,Z5419,Z1349,Z1349⟩,⟨Z2145,Z6556,Z2145,Z2145⟩,⟨Z2990,(R Z7769 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4491,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u93 Z1488 93),(R Z5536 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),(R Z6862 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3209⟩,⟨⟨Z953,(R Z4785 u72 72),Z953,Z953⟩,⟨Z1756,(R Z5693 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R (R Z7337 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1161,Z5321,Z1161,Z1161⟩,⟨Z1960,Z6216,Z1960,Z1960⟩,⟨Z2805,(R (R (R Z7666 u24 24) u64 64) u88 88),Z2805,Z2805⟩⟩,⟨⟨(R Z298 u78 78),Z4292,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1382,Z5445,Z1382,Z1382⟩,⟨(R Z2186 u108 108),(R Z6628 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3038,Z7806,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4535 u96 96) u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5576,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2361 109),(R (R Z6974 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z988,(R Z4807 u72 72),Z988,Z988⟩,⟨Z1811,(R Z5732 u96 96),Z1811,Z1811⟩,⟨(R u49 Z2588 49),(R (R Z7502 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),(R Z5347 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1987 39),Z6416,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2872 120),Z7689,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4350 u112 112),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1410,Z5475,Z1410,Z1410⟩,⟨Z2229,(R (R Z6736 u24 24) u88 88),Z2229,Z2229⟩,(R u60 Z3061 60)⟩,⟨⟨(R u80 (R u79 Z760 79) 80),Z4600,(R u80 (R u79 Z760 79) 80),(R u80 (R u79 Z760 79) 80)⟩,⟨(R u93 Z1592 93),(R Z5606 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7021 u64 64) u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3357⟩,⟨⟨Z1017,(R Z4828 u72 72),Z1017,Z1017⟩,⟨Z1828,Z5773,Z1828,Z1828⟩,⟨(R u60 Z2642 60),(R (R Z7568 u24 24) u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),(R (R Z4857 u72 72) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,(R Z5856 u112 112),Z1856,Z1856⟩,⟨Z2743,(R (R Z7617 u64 64) u108 108),Z2743,Z2743⟩⟩,⟨⟨(R u76 Z176 76),(R Z4014 u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1329,(R Z5385 u112 112),Z1329,Z1329⟩,⟨(R u45 Z2084 45),Z6504,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2947 60),(R Z7731 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4444,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1469 29),Z5519,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),(R Z6838 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z924,Z4688,Z924,Z924⟩,⟨Z1723,(R Z5654 u96 96),Z1723,Z1723⟩,⟨Z2522,(R Z7256 u64 64),Z2522,Z2522⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R Z4888 u72 72),Z1127,Z1127⟩,⟨Z1934,(R (R Z6055 u24 24) u88 88),Z1934,Z1934⟩,⟨(R u120 Z2774 120),(R (R Z7646 u24 24) u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u14 Z256 14),(R Z4044 u72 72),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1356,Z5425,Z1356,Z1356⟩,⟨Z2152,Z6572,Z2152,Z2152⟩,⟨(R Z2994 u124 124),(R Z7776 u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4496 u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u93 Z1493 93),(R Z5546 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6873 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z962,(R Z4789 u72 72),Z962,Z962⟩,⟨Z1760,Z5707,Z1760,Z1760⟩,⟨(R u113 Z2555 113),(R Z7346 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1172 u24 24),Z5328,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1965,Z6244,Z1965,Z1965⟩,⟨(R u120 Z2815 120),(R (R (R Z7670 u24 24) u88 88) u108 108),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u39 Z307 39),Z4312,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1390,Z5452,Z1390,Z1390⟩,⟨Z2191,(R Z6644 u108 108),Z2191,Z2191⟩,⟨Z3044,(R Z7820 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4549 u96 96),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1533 93),(R Z5587 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),(R (R Z6978 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3325⟩,⟨⟨Z993,(R Z4813 u72 72),Z993,Z993⟩,⟨Z1815,(R (R Z5738 u96 96) u112 112),Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),(R Z5358 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2002 39),Z6440,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2880 120),Z7699,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4364,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,(R Z5489 u112 112),Z1414,Z1414⟩,⟨(R Z2237 u108 108),(R Z6805 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4616,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5615,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2491 49),(R (R Z7107 u24 24) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3395⟩,⟨⟨Z1024,(R (R Z4833 u72 72) u112 112),Z1024,Z1024⟩,⟨Z1832,(R Z5782 u112 112),Z1832,Z1832⟩,⟨(R u120 Z2660 120),(R (R Z7572 u24 24) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),(R Z4862 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u108 108),Z5988,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2757 u56 56),(R (R Z7634 u24 24) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4022 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1337,(R Z5398 u112 112),Z1337,Z1337⟩,⟨(R u109 Z2115 109),Z6524,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2959 60),(R Z7740 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4451 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1474 29),Z5523,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),Z6842,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3196⟩,⟨⟨Z929,(R Z4703 u112 112),Z929,Z929⟩,⟨Z1737,(R Z5662 u96 96),Z1737,Z1737⟩,⟨(R u49 Z2527 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,(R (R Z4896 u72 72) u112 112),Z1140,Z1140⟩,⟨Z1943,Z6092,Z1943,Z1943⟩,⟨Z2778,(R (R Z7658 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z264 14),Z4254,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1360,Z5431,Z1360,Z1360⟩,⟨Z2159,Z6596,Z2159,Z2159⟩,⟨(R Z2998 u124 124),(R Z7796 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4512,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1500,(R Z5554 u112 112),Z1500,Z1500⟩,⟨(R u45 Z2332 45),(R (R Z6905 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3245⟩,⟨⟨Z971,(R Z4797 u72 72),Z971,Z971⟩,⟨Z1765,(R (R Z5712 u96 96) u112 112),Z1765,Z1765⟩,⟨Z2574,(R Z7370 u108 108),Z2574,Z2574⟩,Z3570⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z1193,Z5338,Z1193,Z1193⟩,⟨Z1972,Z6272,Z1972,Z1972⟩,⟨(R u120 Z2822 120),(R (R Z7676 u24 24) u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4322,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1396,(R Z5457 u96 96),Z1396,Z1396⟩,⟨Z2199,Z6660,Z2199,Z2199⟩,⟨(R Z3048 u124 124),(R Z7830 u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4564,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1554 29),Z5592,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),(R Z6991 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3333⟩,⟨⟨Z1003,(R Z4817 u72 72),Z1003,Z1003⟩,⟨Z1820,(R (R Z5746 u96 96) u112 112),Z1820,Z1820⟩,⟨(R u113 Z2612 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3992 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),(R Z5367 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2034 39),(R (R Z6456 u24 24) u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7705 u108 108),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4377 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u60 Z1420 60),Z5497,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2241,(R (R Z6818 u24 24) u88 88),Z2241,Z2241⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4653 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5620 u112 112),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3417⟩,⟨⟨Z1031,(R Z4839 u72 72),Z1031,Z1031⟩,⟨Z1836,Z5801,Z1836,Z1836⟩,⟨(R u120 Z2673 120),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,(R Z4869 u72 72),Z1101,Z1101⟩,⟨(R Z1870 u108 108),(R Z6003 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2763 120),(R (R Z7638 u24 24) u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4027 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1344,(R Z5410 u112 112),Z1344,Z1344⟩,⟨(R u109 Z2128 109),Z6536,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2978,(R Z7748 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4466,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5531,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2315 109),Z6850,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3205⟩,⟨⟨Z933,(R Z4708 u112 112),Z933,Z933⟩,⟨Z1752,Z5679,Z1752,Z1752⟩,⟨(R u49 Z2531 49),(R (R Z7333 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1145 u88 88),Z5315,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1951,Z6192,Z1951,Z1951⟩,⟨(R u39 Z2801 39),(R (R Z7662 u24 24) u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z292,(R Z4270 u96 96),Z292,Z292⟩,⟨Z1370,(R Z5438 u112 112),Z1370,Z1370⟩,⟨Z2182,Z6608,Z2182,Z2182⟩,⟨(R u60 Z3009 60),(R Z7800 u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4530 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1504 29),Z5570,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z6957,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3260⟩,⟨⟨Z983,(R Z4801 u72 72),Z983,Z983⟩,⟨Z1789,(R Z5719 u96 96),Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1198 u88 88),Z5342,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1976,(R Z6400 u64 64),Z1976,Z1976⟩,⟨(R u120 Z2867 120),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z360,Z4330,Z360,Z360⟩,⟨Z1406,(R Z5463 u96 96),Z1406,Z1406⟩,⟨Z2210,Z6680,Z2210,Z2210⟩,⟨(R u60 Z3054 60),(R Z7842 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4582,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1566 29),(R Z5599 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z7009 u108 108),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3341⟩,⟨⟨(R Z1010 u24 24),(R Z4824 u72 72),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1824,Z5759,Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R Z7546 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642⟩⟩,⟨⟨⟨Z147,(R Z4002 u72 72),Z147,Z147⟩,⟨Z1309,Z5373,Z1309,Z1309⟩,⟨Z2041,(R (R Z6472 u24 24) u88 88),Z2041,Z2041⟩,⟨(R u49 Z2895 49),(R Z7711 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,(R Z4404 u112 112),Z459,Z459⟩,⟨(R u60 Z1428 60),Z5508,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2248 60),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z905,Z4666,Z905,Z905⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5637,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z7176 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3427⟩,⟨⟨(R Z1038 u88 88),(R (R Z4844 u72 72) u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1840,(R Z5810 u112 112),Z1840,Z1840⟩,⟨(R u49 Z2688 49),Z7589,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 Z1050 29),(R (R Z4852 u72 72) u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1850,(R Z5846 u112 112),Z1850,Z1850⟩,⟨Z2731,(R Z7611 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z164,(R Z4010 u72 72),Z164,Z164⟩,⟨Z1323,Z5381,Z1323,Z1323⟩,⟨(R u120 Z2068 120),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2934 113),Z7720,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4426 u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1453 76),Z5514,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u60 Z2259 60),Z6830,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3158⟩,⟨⟨Z921,(R Z4674 u112 112),Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5646 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R (R (R Z7231 u24 24) u88 88) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1118 u24 24),(R Z4883 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1917 109),Z6024,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2771 120),(R (R Z7643 u24 24) u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z247,(R (R Z4032 u72 72) u112 112),Z247,Z247⟩,⟨Z1353,(R Z5420 u96 96),Z1353,Z1353⟩,⟨Z2146,Z6560,Z2146,Z2146⟩,⟨Z2991,Z7770,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z541 76),Z4492,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1489 93),(R (R Z5537 u96 96) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R Z6863 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3211⟩,⟨⟨Z954,(R Z4786 u72 72),Z954,Z954⟩,⟨Z1757,Z5696,Z1757,Z1757⟩,⟨(R u113 Z2552 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1169 u24 24),(R Z5322 u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1961,Z6220,Z1961,Z1961⟩,⟨(R u39 Z2806 39),(R (R (R Z7667 u24 24) u88 88) u108 108),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4294 u112 112),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1383,Z5447,Z1383,Z1383⟩,⟨Z2187,(R Z6632 u108 108),Z2187,Z2187⟩,⟨Z3041,(R Z7816 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4536 u96 96) u112 112),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1509 29),(R Z5579 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3317⟩,⟨⟨Z989,(R (R Z4808 u72 72) u112 112),Z989,Z989⟩,⟨(R Z1812 u103 103),(R (R Z5733 u96 96) u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z7503 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1266 29),Z5350,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1998 39),(R Z6424 u108 108),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2874 120),(R Z7690 u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4351 u112 112),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1411,(R Z5476 u112 112),Z1411,Z1411⟩,⟨Z2232,(R (R Z6794 u24 24) u88 88),Z2232,Z2232⟩,(R u60 Z3062 60)⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4602 u112 112),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5607 u96 96),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7036 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3359⟩,⟨⟨Z1018,(R Z4829 u72 72),Z1018,Z1018⟩,⟨Z1829,(R Z5774 u112 112),Z1829,Z1829⟩,⟨(R u60 Z2643 60),(R (R Z7569 u24 24) u88 88),(R u60 Z2643 60),(R u60 Z2643 60)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),(R (R Z4858 u72 72) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1857,Z5862,Z1857,Z1857⟩,⟨Z2751,(R Z7622 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u76 Z181 76),(R Z4015 u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1330,Z5388,Z1330,Z1330⟩,⟨(R u45 Z2095 45),(R Z6508 u108 108),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2953,(R Z7732 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u76 Z500 76),Z4448,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1470 29),Z5520,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),Z6839,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z925,Z4691,Z925,Z925⟩,⟨Z1733,(R Z5656 u96 96),Z1733,Z1733⟩,⟨(R u49 Z2523 49),(R Z7264 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R (R Z4889 u72 72) u112 112),Z1128,Z1128⟩,⟨Z1936,(R (R Z6056 u24 24) u88 88),Z1936,Z1936⟩,⟨(R u120 Z2775 120),(R (R Z7652 u24 24) u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4046 u72 72),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1357,(R Z5426 u112 112),Z1357,Z1357⟩,⟨Z2156,(R Z6576 u108 108),Z2156,Z2156⟩,⟨(R Z2995 u124 124),(R Z7780 u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4506,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u93 Z1495 93),Z5550,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,(R Z6882 u64 64),Z2329,Z2329⟩,(R Z3235 u64 64)⟩,⟨⟨Z967,(R Z4790 u72 72),Z967,Z967⟩,⟨Z1761,(R Z5708 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z7350,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1173 u24 24),(R Z5329 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1967,Z6252,Z1967,Z1967⟩,⟨(R u120 Z2817 120),(R (R (R Z7671 u24 24) u88 88) u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u39 Z310 39),Z4316,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1391,Z5453,Z1391,Z1391⟩,⟨Z2192,(R Z6648 u108 108),Z2192,Z2192⟩,⟨Z3045,(R Z7821 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z605 76),(R Z4550 u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1535 93),Z5588,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6979 u24 24) u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3326⟩,⟨⟨Z997,(R Z4814 u72 72),Z997,Z997⟩,⟨(R Z1817 u103 103),(R Z5741 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),(R Z5363 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2003 39),Z6444,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2883 120),Z7701,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4366,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1415,Z5492,Z1415,Z1415⟩,⟨(R Z2238 u108 108),(R (R Z6806 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4619,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5616,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7109 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3397⟩,⟨⟨Z1025,(R Z4836 u72 72),Z1025,Z1025⟩,⟨Z1833,Z5788,Z1833,Z1833⟩,⟨(R u120 Z2661 120),(R (R Z7574 u24 24) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1088 93),(R (R Z4863 u72 72) u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1866 u108 108),Z5992,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2758 u56 56),(R (R Z7635 u24 24) u88 88),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z194,(R Z4023 u72 72),Z194,Z194⟩,⟨Z1341,Z5401,Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z6527,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2962 60),(R Z7741 u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z512,(R Z4452 u112 112),Z512,Z512⟩,⟨(R u29 Z1476 29),Z5526,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6847 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3197⟩,⟨⟨Z930,(R Z4704 u112 112),Z930,Z930⟩,⟨Z1749,(R Z5667 u112 112),Z1749,Z1749⟩,⟨(R u49 Z2528 49),(R (R Z7320 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3814,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1142 u88 88),(R (R Z4897 u72 72) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1946,Z6096,Z1946,Z1946⟩,⟨Z2780,(R (R (R Z7659 u24 24) u64 64) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u14 Z265 14),Z4258,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1362,(R Z5432 u96 96),Z1362,Z1362⟩,⟨Z2161,(R Z6600 u64 64),Z2161,Z2161⟩,⟨Z2999,(R Z7797 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z550 79),(R Z4520 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1501 29),Z5558,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6920 u24 24) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3246⟩,⟨⟨Z979,(R Z4798 u72 72),Z979,Z979⟩,⟨(R u39 Z1770 39),(R Z5715 u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2575,(R Z7376 u64 64),Z2575,Z2575⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1195 u88 88),Z5339,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1973,Z6284,Z1973,Z1973⟩,⟨Z2828,(R (R (R Z7677 u24 24) u64 64) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4325 u96 96),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1401,(R Z5458 u96 96),Z1401,Z1401⟩,⟨Z2203,Z6664,Z2203,Z2203⟩,⟨(R Z3049 u124 124),(R (R Z7831 u64 64) u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4568,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5593 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6994 u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3335⟩,⟨⟨Z1004,(R Z4819 u72 72),Z1004,Z1004⟩,⟨Z1821,(R Z5752 u96 96),Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3997 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),(R (R Z5368 u96 96) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z2035 39),(R (R Z6460 u24 24) u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7706,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4380 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1422 60),Z5498,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2243,(R (R Z6819 u24 24) u88 88),Z2243,Z2243⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4654 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5624,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3418⟩,⟨⟨Z1035,(R Z4840 u72 72),Z1035,Z1035⟩,⟨Z1837,(R Z5802 u112 112),Z1837,Z1837⟩,⟨(R Z2678 u124 124),Z7580,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,(R Z4870 u72 72),Z1102,Z1102⟩,⟨Z1871,(R Z6004 u108 108),Z1871,Z1871⟩,⟨(R u120 Z2764 120),(R (R Z7639 u24 24) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4028 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1346,(R Z5411 u112 112),Z1346,Z1346⟩,⟨Z2133,Z6540,Z2133,Z2133⟩,⟨Z2979,(R Z7749 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R (R Z535 u12 12) u15 15),Z4467,(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,⟨(R u93 Z1484 93),(R Z5532 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),(R Z6855 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3206⟩,⟨⟨Z934,Z4731,Z934,Z934⟩,⟨Z1753,(R Z5688 u112 112),Z1753,Z1753⟩,⟨(R u49 Z2532 49),(R (R Z7334 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1146,(R Z5316 u96 96),Z1146,Z1146⟩,⟨Z1954,Z6204,Z1954,Z1954⟩,⟨Z2802,(R (R Z7663 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4278,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1374,Z5441,Z1374,Z1374⟩,⟨(R Z2183 u108 108),Z6612,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3012,(R Z7801 u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z557 79),(R Z4531 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1505 29),Z5571,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6959 u24 24) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3261⟩,⟨⟨Z984,(R (R Z4802 u72 72) u96 96),Z984,Z984⟩,⟨Z1799,(R (R Z5720 u96 96) u112 112),Z1799,Z1799⟩,⟨(R u49 Z2579 49),(R Z7494 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1199 u88 88),Z5343,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1980 39),(R (R Z6404 u24 24) u88 88),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2868 120),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z366,Z4334,Z366,Z366⟩,⟨Z1407,Z5466,Z1407,Z1407⟩,⟨Z2211,Z6692,Z2211,Z2211⟩,(R u60 Z3055 60)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4587,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u29 Z1568 29),(R Z5601 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2440,(R Z7015 u64 64),Z2440,Z2440⟩,Z3351⟩,⟨⟨(R Z1011 u24 24),(R Z4825 u72 72),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1825,Z5760,Z1825,Z1825⟩,⟨(R u113 Z2617 113),(R (R Z7551 u64 64) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3644⟩⟩,⟨⟨⟨Z148,(R (R Z4005 u72 72) u96 96),Z148,Z148⟩,⟨Z1315,Z5375,Z1315,Z1315⟩,⟨Z2043,(R (R Z6476 u24 24) u88 88),Z2043,Z2043⟩,⟨(R u113 Z2921 113),(R Z7712 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z465 14),Z4416,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u60 Z1431 60),Z5509,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2250 60),(R (R Z6823 u24 24) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z906,Z4668,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5638 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3428⟩,⟨⟨(R Z1040 u88 88),(R Z4847 u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1843,Z5816,Z1843,Z1843⟩,⟨(R u113 Z2708 113),(R Z7596 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3733,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u29 Z1057 29),(R (R Z4853 u72 72) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1851,Z5852,Z1851,Z1851⟩,⟨Z2734,(R Z7612 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R Z165 u12 12),(R Z4011 u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1327,Z5383,Z1327,Z1327⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6496,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2942,Z7721,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z489 76),Z4430,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5515,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R Z2264 u12 12),Z6833,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R Z3179 u64 64)⟩,⟨⟨Z922,(R Z4675 u112 112),Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5652,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7232 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1119 u24 24),(R (R Z4884 u72 72) u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1920 u103 103),(R Z6028 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2772 120),(R (R Z7644 u24 24) u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u14 Z249 14),(R Z4042 u72 72),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1354,Z5422,Z1354,Z1354⟩,⟨Z2150,Z6564,Z2150,Z2150⟩,⟨Z2992,Z7773,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z542 76),(R Z4494 u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1490 93),(R Z5540 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),(R Z6864 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z959,(R Z4787 u72 72),Z959,Z959⟩,⟨Z1758,(R Z5700 u112 112),Z1758,Z1758⟩,⟨(R u113 Z2553 113),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1170 u24 24),Z5325,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1962,Z6224,Z1962,Z1962⟩,⟨(R u39 Z2807 39),(R (R (R Z7668 u24 24) u88 88) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z300,Z4306,Z300,Z300⟩,⟨Z1384,Z5448,Z1384,Z1384⟩,⟨(R Z2188 u108 108),(R Z6636 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3042,(R Z7817 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z599 76),(R Z4546 u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5580 u112 112),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z6976 u24 24) u88 88),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3318⟩,⟨⟨Z991,(R Z4811 u72 72),Z991,Z991⟩,⟨(R Z1813 u103 103),(R Z5736 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),(R (R Z7504 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1267 29),(R Z5352 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1999 39),Z6428,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2877 120),Z7691,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4352 u112 112),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1412,Z5479,Z1412,Z1412⟩,⟨Z2235,Z6797,Z2235,Z2235⟩,(R u60 Z3066 60)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4603 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),Z5610,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7083 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3393⟩,⟨⟨Z1019,(R Z4831 u72 72),Z1019,Z1019⟩,⟨Z1830,Z5777,Z1830,Z1830⟩,⟨(R u60 Z2648 60),(R (R Z7570 u24 24) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),(R Z4859 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,(R Z5868 u112 112),Z1860,Z1860⟩,⟨Z2754,(R Z7632 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z182 76),(R Z4016 u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1333,Z5389,Z1333,Z1333⟩,⟨Z2107,Z6512,Z2107,Z2107⟩,⟨(R u60 Z2957 60),Z7733,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4449 u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1472 29),(R Z5521 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2300 45),Z6840,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3183⟩,⟨⟨Z926,Z4692,Z926,Z926⟩,⟨Z1735,(R (R Z5658 u96 96) u112 112),Z1735,Z1735⟩,⟨(R u49 Z2524 49),(R Z7271 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1138,(R Z4892 u72 72),Z1138,Z1138⟩,⟨Z1937,Z6060,Z1937,Z1937⟩,⟨(R u120 Z2776 120),(R (R (R Z7653 u24 24) u88 88) u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4047 u72 72),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1358,Z5429,Z1358,Z1358⟩,⟨Z2157,Z6580,Z2157,Z2157⟩,⟨(R Z2996 u124 124),(R (R Z7781 u64 64) u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4508,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1497 93),Z5552,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2330 45),(R Z6883 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3237⟩,⟨⟨Z969,(R Z4792 u72 72),Z969,Z969⟩,⟨Z1762,(R Z5710 u96 96),Z1762,Z1762⟩,⟨(R u113 Z2557 113),(R Z7352 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1186,Z5330,Z1186,Z1186⟩,⟨Z1968,Z6260,Z1968,Z1968⟩,⟨(R u120 Z2818 120),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u39 Z319 39),Z4318,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1394,(R Z5454 u96 96),Z1394,Z1394⟩,⟨Z2197,(R (R Z6652 u64 64) u108 108),Z2197,Z2197⟩,⟨(R Z3046 u124 124),(R (R Z7822 u64 64) u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4551 u96 96),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5589,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u45 Z2385 45),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3327⟩,⟨⟨Z998,(R (R Z4815 u72 72) u96 96),Z998,Z998⟩,⟨Z1818,(R Z5742 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3986 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),(R Z5364 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,(R (R Z6451 u24 24) u88 88),Z2030,Z2030⟩,⟨(R u120 Z2887 120),Z7702,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4368,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u60 Z1417 60),Z5493,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2239 u108 108),(R Z6811 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4620,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5618,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7110 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3399⟩,⟨⟨Z1029,(R Z4837 u72 72),Z1029,Z1029⟩,⟨Z1834,(R Z5797 u112 112),Z1834,Z1834⟩,⟨(R u120 Z2666 120),(R (R Z7575 u24 24) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,(R Z4866 u72 72),Z1091,Z1091⟩,⟨(R Z1868 u108 108),Z5996,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2760 u56 56),(R (R (R Z7636 u24 24) u88 88) u108 108),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4024 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,Z5402,Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z6528,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2964,Z7742,Z2964,Z2964⟩⟩,⟨⟨Z532,Z4462,Z532,Z532⟩,⟨(R u29 Z1477 29),(R Z5527 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6848,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3199⟩,⟨⟨Z931,(R Z4706 u112 112),Z931,Z931⟩,⟨Z1750,Z5673,Z1750,Z1750⟩,⟨(R u49 Z2529 49),Z7321,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1143 u88 88),(R Z4903 u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1948,(R (R Z6124 u24 24) u88 88),Z1948,Z1948⟩,⟨Z2785,(R (R (R Z7660 u24 24) u88 88) u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u14 Z267 14),Z4262,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1368,Z5433,Z1368,Z1368⟩,⟨Z2170,(R Z6603 u108 108),Z2170,Z2170⟩,⟨(R u60 Z3005 60),(R Z7798 u108 108),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4526 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1502 29),Z5566,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),(R (R Z6947 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3258⟩,⟨⟨Z980,(R Z4799 u72 72),Z980,Z980⟩,⟨(R u39 Z1782 39),(R Z5716 u96 96),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2576 49),(R (R Z7382 u64 64) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1196 u88 88),Z5340,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1974,Z6288,Z1974,Z1974⟩,⟨Z2831,(R (R Z7679 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨Z354,(R Z4326 u96 96),Z354,Z354⟩,⟨Z1402,(R (R Z5459 u96 96) u112 112),Z1402,Z1402⟩,⟨Z2204,Z6668,Z2204,Z2204⟩,⟨(R Z3050 u124 124),(R (R Z7832 u64 64) u108 108),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4570 u112 112),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1557 29),Z5596,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),Z6998,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3337⟩,⟨⟨Z1005,(R Z4820 u72 72),Z1005,Z1005⟩,⟨Z1822,Z5754,Z1822,Z1822⟩,⟨(R u113 Z2614 113),Z7519,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3637⟩⟩,⟨⟨⟨Z139,(R Z3998 u72 72),Z139,Z139⟩,⟨Z1304,(R Z5371 u96 96),Z1304,Z1304⟩,⟨(R u39 Z2037 39),(R (R Z6464 u24 24) u88 88),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7709,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4402 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1424,(R Z5501 u112 112),Z1424,Z1424⟩,⟨(R u60 Z2245 60),(R (R Z6820 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z883,(R Z4655 u112 112),Z883,Z883⟩,⟨Z1659,(R Z5633 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2510 113),(R Z7127 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3422⟩,⟨⟨(R Z1036 u88 88),(R Z4842 u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1838,Z5806,Z1838,Z1838⟩,⟨(R u49 Z2682 49),(R Z7581 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R (R Z4871 u72 72) u112 112),Z1105,Z1105⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6008,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2768,(R (R Z7640 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4029 u72 72) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1347,Z5417,Z1347,Z1347⟩,⟨Z2136,(R Z6544 u108 108),Z2136,Z2136⟩,⟨Z2982,(R (R Z7753 u64 64) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R Z536 u12 12),(R Z4470 u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1485 93),(R Z5533 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),(R Z6856 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3207⟩,⟨⟨Z936,Z4732,Z936,Z936⟩,⟨Z1754,Z5691,Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R (R Z7335 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1147 u88 88),Z5317,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,(R Z6208 u108 108),Z1956,Z1956⟩,⟨(R u39 Z2803 39),(R (R Z7664 u24 24) u88 88),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4280,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1376,Z5442,Z1376,Z1376⟩,⟨(R Z2184 u108 108),Z6620,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3018,(R (R Z7802 u64 64) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4532 u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5572 u112 112),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6971 u24 24) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3263⟩,⟨⟨Z985,(R Z4804 u72 72),Z985,Z985⟩,⟨Z1800,(R Z5723 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2586 49),(R Z7500 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1200,Z5345,Z1200,Z1200⟩,⟨(R u39 Z1983 39),Z6408,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2869 120),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4342,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1408,(R Z5468 u112 112),Z1408,Z1408⟩,⟨Z2212,Z6704,Z2212,Z2212⟩,(R u60 Z3056 60)⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4588,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1590 93),(R Z5602 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2456 u64 64),(R Z7017 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3352⟩,⟨⟨(R Z1014 u24 24),(R Z4826 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1826,(R Z5769 u112 112),Z1826,Z1826⟩,⟨Z2626,(R Z7556 u64 64),Z2626,Z2626⟩,Z3647⟩⟩,⟨⟨⟨Z160,(R (R Z4006 u72 72) u96 96),Z160,Z160⟩,⟨Z1317,Z5376,Z1317,Z1317⟩,⟨Z2045,(R (R Z6480 u24 24) u88 88),Z2045,Z2045⟩,⟨(R u113 Z2927 113),(R Z7715 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4420,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1441,(R Z5510 u96 96),Z1441,Z1441⟩,⟨Z2253,(R (R Z6826 u24 24) u88 88),Z2253,Z2253⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z907,Z4670,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5641,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z7215 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3451⟩,⟨⟨(R Z1041 u88 88),(R Z4848 u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1845,(R Z5838 u112 112),Z1845,Z1845⟩,⟨(R u113 Z2713 113),(R Z7604 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1065,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1065,Z1065⟩,⟨Z1854,(R Z5855 u112 112),Z1854,Z1854⟩,⟨Z2742,(R Z7613 u108 108),Z2742,Z2742⟩⟩,⟨⟨(R u76 Z175 76),(R Z4012 u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1328,Z5384,Z1328,Z1328⟩,⟨Z2083,Z6500,Z2083,Z2083⟩,⟨Z2946,Z7730,Z2946,Z2946⟩⟩,⟨⟨Z495,Z4442,Z495,Z495⟩,⟨(R u29 Z1468 29),(R Z5516 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),Z6837,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z923,(R Z4676 u112 112),Z923,Z923⟩,⟨Z1712,(R Z5653 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3458⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨(R Z1121 u24 24),(R Z4887 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1924,Z6036,Z1924,Z1924⟩,⟨(R u120 Z2773 120),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4043 u72 72),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1355,Z5424,Z1355,Z1355⟩,⟨Z2151,(R Z6568 u64 64),Z2151,Z2151⟩,⟨(R Z2993 u124 124),(R Z7775 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4495 u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u93 Z1492 93),(R Z5541 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),(R (R Z6868 u64 64) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3233 u64 64)⟩,⟨⟨Z960,(R (R Z4788 u72 72) u96 96),Z960,Z960⟩,⟨Z1759,(R Z5701 u112 112),Z1759,Z1759⟩,⟨(R u113 Z2554 113),Z7343,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1171 u24 24),Z5326,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1963,Z6228,Z1963,Z1963⟩,⟨(R Z2809 u56 56),(R (R (R Z7669 u24 24) u88 88) u108 108),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z306,Z4310,Z306,Z306⟩,⟨Z1385,(R Z5449 u112 112),Z1385,Z1385⟩,⟨Z2189,(R Z6640 u108 108),Z2189,Z2189⟩,⟨Z3043,(R Z7818 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4548 u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1531 93),Z5586,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,(R (R Z6977 u24 24) u88 88),Z2382,Z2382⟩,Z3323⟩,⟨⟨Z992,(R Z4812 u72 72),Z992,Z992⟩,⟨(R Z1814 u103 103),(R Z5737 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1278,Z5354,Z1278,Z1278⟩,⟨(R u39 Z2001 39),Z6436,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2878 120),(R Z7696 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z406,Z4362,Z406,Z406⟩,⟨Z1413,Z5480,Z1413,Z1413⟩,⟨(R Z2236 u108 108),(R Z6799 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4604 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5612 u112 112),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7095 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3394⟩,⟨⟨Z1023,(R Z4832 u72 72),Z1023,Z1023⟩,⟨Z1831,(R Z5781 u112 112),Z1831,Z1831⟩,⟨(R Z2651 u56 56),(R (R (R Z7571 u24 24) u88 88) u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),(R Z4861 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,(R (R Z5984 u24 24) u88 88),Z1863,Z1863⟩,⟨(R Z2755 u56 56),(R (R Z7633 u24 24) u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u76 Z187 76),(R Z4021 u72 72),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1335,Z5397,Z1335,Z1335⟩,⟨(R u109 Z2110 109),Z6516,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2958 60),(R Z7734 u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z505,(R Z4450 u112 112),Z505,Z505⟩,⟨(R u29 Z1473 29),Z5522,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),(R Z6841 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3195⟩,⟨⟨Z927,(R Z4702 u112 112),Z927,Z927⟩,⟨Z1736,(R Z5661 u96 96),Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R (R Z7277 u64 64) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3811,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,(R Z4893 u72 72),Z1139,Z1139⟩,⟨Z1940,Z6080,Z1940,Z1940⟩,⟨Z2777,(R (R Z7654 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z263,(R Z4048 u72 72),Z263,Z263⟩,⟨Z1359,Z5430,Z1359,Z1359⟩,⟨Z2158,Z6588,Z2158,Z2158⟩,⟨Z2997,(R Z7795 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z547 76),Z4511,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5553,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2331 45),(R (R Z6889 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3242⟩,⟨⟨Z970,(R (R Z4794 u72 72) u112 112),Z970,Z970⟩,⟨Z1763,(R Z5711 u96 96),Z1763,Z1763⟩,⟨(R u113 Z2558 113),(R Z7361 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3566⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨Z1190,(R Z5335 u112 112),Z1190,Z1190⟩,⟨Z1971,(R Z6268 u108 108),Z1971,Z1971⟩,⟨(R u120 Z2820 120),(R (R Z7675 u24 24) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u79 Z340 79),Z4320,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1395,(R Z5455 u96 96),Z1395,Z1395⟩,⟨Z2198,Z6656,Z2198,Z2198⟩,⟨(R Z3047 u124 124),(R (R Z7826 u64 64) u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4552 u96 96),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1553,Z5591,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6990,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3331⟩,⟨⟨Z999,(R Z4816 u72 72),Z999,Z999⟩,⟨Z1819,(R (R Z5745 u96 96) u112 112),Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3990 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),(R Z5366 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2032 39),(R (R Z6452 u24 24) u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7704 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4374,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1418,(R Z5494 u112 112),Z1418,Z1418⟩,⟨(R Z2240 u108 108),(R Z6817 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4652,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5619,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3412⟩,⟨⟨Z1030,(R (R Z4838 u72 72) u96 96),Z1030,Z1030⟩,⟨Z1835,Z5800,Z1835,Z1835⟩,⟨(R u120 Z2667 120),(R (R Z7576 u24 24) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z4867 u72 72),Z1095,Z1095⟩,⟨(R Z1869 u108 108),Z6000,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2762 120),(R (R Z7637 u24 24) u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4026 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,(R Z5403 u112 112),Z1343,Z1343⟩,⟨(R u109 Z2122 109),(R Z6532 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,(R Z7747 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4464,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1481 29),Z5530,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2314 109),(R Z6849 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3202⟩,⟨⟨Z932,(R Z4707 u112 112),Z932,Z932⟩,⟨Z1751,(R Z5675 u112 112),Z1751,Z1751⟩,⟨(R u49 Z2530 49),(R (R Z7332 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1144 u88 88),Z5313,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1949,Z6184,Z1949,Z1949⟩,⟨Z2787,(R (R Z7661 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z283,Z4266,Z283,Z283⟩,⟨Z1369,Z5436,Z1369,Z1369⟩,⟨Z2172,(R Z6604 u108 108),Z2172,Z2172⟩,⟨(R u60 Z3006 60),(R Z7799 u108 108),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4528 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5567 u112 112),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6950,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3259⟩,⟨⟨Z981,(R Z4800 u72 72),Z981,Z981⟩,⟨(R u39 Z1783 39),(R Z5718 u96 96),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2577 49),(R Z7397 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1197 u88 88),(R Z5341 u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1975,(R (R Z6356 u24 24) u88 88),Z1975,Z1975⟩,⟨(R Z2839 u103 103),(R (R Z7680 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z357,(R Z4328 u96 96),Z357,Z357⟩,⟨Z1404,(R Z5462 u96 96),Z1404,Z1404⟩,⟨Z2209,(R Z6672 u64 64),Z2209,Z2209⟩,⟨Z3051,Z7840,Z3051,Z3051⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4572 u112 112),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),(R Z5598 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z7001,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3339⟩,⟨⟨Z1009,(R (R Z4821 u72 72) u112 112),Z1009,Z1009⟩,⟨Z1823,(R Z5756 u112 112),Z1823,Z1823⟩,⟨(R u113 Z2615 113),Z7520,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3639⟩⟩,⟨⟨⟨Z141,(R Z4000 u72 72),Z141,Z141⟩,⟨Z1307,(R Z5372 u96 96),Z1307,Z1307⟩,⟨(R u39 Z2039 39),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7710,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4403 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u60 Z1426 60),(R Z5502 u112 112),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2247,(R (R Z6821 u24 24) u88 88),Z2247,Z2247⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z894,(R Z4656 u112 112),Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5636,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R Z7151 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3424⟩,⟨⟨(R Z1037 u88 88),(R Z4843 u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1839,(R Z5809 u112 112),Z1839,Z1839⟩,⟨(R u49 Z2687 49),Z7586,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3769,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R Z4874 u72 72),Z1114,Z1114⟩,⟨(R u109 Z1905 109),Z6016,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R (R Z7641 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4030 u72 72) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1348,Z5418,Z1348,Z1348⟩,⟨Z2140,Z6548,Z2140,Z2140⟩,⟨Z2989,(R Z7758 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R Z4472 u96 96),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u93 Z1486 93),(R Z5535 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6857,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3208⟩,⟨⟨Z941,(R Z4784 u72 72),Z941,Z941⟩,⟨Z1755,Z5692,Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R (R (R Z7336 u24 24) u88 88) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,Z5320,Z1148,Z1148⟩,⟨Z1957,Z6212,Z1957,Z1957⟩,⟨(R u39 Z2804 39),(R (R Z7665 u24 24) u88 88),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4288,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1380,(R Z5443 u96 96),Z1380,Z1380⟩,⟨(R Z2185 u108 108),Z6624,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3037,Z7805,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4534 u96 96) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1507 29),Z5575,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),(R (R Z6973 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u120 Z3292 120)⟩,⟨⟨Z986,(R Z4806 u72 72),Z986,Z986⟩,⟨Z1801,(R Z5724 u96 96),Z1801,Z1801⟩,⟨(R u49 Z2587 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,Z5346,Z1254,Z1254⟩,⟨(R u39 Z1984 39),Z6412,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2871 120),Z7688,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4344,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1409,Z5471,Z1409,Z1409⟩,⟨Z2214,(R (R Z6719 u24 24) u88 88),Z2214,Z2214⟩,(R u60 Z3060 60)⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4596,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5603 u96 96) u112 112),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R Z2457 u16 16),(R Z7019 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3355⟩,⟨⟨(R Z1015 u24 24),(R (R Z4827 u72 72) u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1827,Z5772,Z1827,Z1827⟩,⟨Z2628,(R (R Z7567 u24 24) u88 88),Z2628,Z2628⟩,Z3649⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4007 u72 72) u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1321,(R Z5377 u112 112),Z1321,Z1321⟩,⟨Z2048,(R (R Z6484 u24 24) u88 88),Z2048,Z2048⟩,⟨(R u113 Z2928 113),(R Z7716 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4422,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u76 Z1442 76),Z5511,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u60 Z2254 60),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z908,Z4671,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5642,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7227 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3452⟩,⟨⟨Z1042,(R (R Z4849 u72 72) u96 96),Z1042,Z1042⟩,⟨Z1847,Z5841,Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R Z7605 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32102 ok32102)
