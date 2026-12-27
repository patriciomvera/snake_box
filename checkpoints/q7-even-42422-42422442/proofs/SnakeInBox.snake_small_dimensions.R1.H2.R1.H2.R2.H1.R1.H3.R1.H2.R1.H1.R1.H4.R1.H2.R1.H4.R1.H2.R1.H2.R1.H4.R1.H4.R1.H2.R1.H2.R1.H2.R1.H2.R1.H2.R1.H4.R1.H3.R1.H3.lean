import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s36878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260685) (lf 9003056044246666379320) (lf 57349)) (node (lf 31338833158153) (lf 1080971124496269356) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745221) (lf 8265042150715703230492) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 1130494775867523092) (lf 16443547845) (lf 16443547845))) (node (node (lf 22541129293831) (lf 3506497) (lf 1153056760107286632) (lf 22541129293831)) (node (lf 12282405043) (lf 963880282359513160) (lf 12282405043) (lf 12282405043)) (node (lf 16040730827) (lf 9297969755648862617644) (lf 16040730827) (lf 16040730827)) (node (lf 139104127639725) (lf 1130534361642156102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10134659219) (lf 3539313) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 117653515862032) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098997070428668052) (lf 8855446060660679245876) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1990771) (lf 1153030365385375752) (lf 1990771) (lf 1990771))) (node (node (lf 118759605059720) (lf 85766403588124) (lf 118759605059720) (lf 118759605059720)) (node (lf 12953575607) (lf 1080987063388209168) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 8855401037858544992332) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675347548) (lf 9076770943156391444500) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597579) (lf 3440925) (lf 8560226106682844512324) (lf 1597579)) (node (lf 59926403915789) (lf 1135002771931029550) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 9298239962830412316700) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257863) (lf 140747555692566) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3457353) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593222676) (lf 1135019264605519939) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843418185) (lf 8265105209906579554348) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856897071) (lf 140751984877656) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339626131) (lf 3506557) (lf 99516339626131) (lf 99516339626131)) (node (lf 499763) (lf 810743593928343568) (lf 499763) (lf 499763)) (node (lf 135804250415255) (lf 9298059833138968330294) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662517) (lf 8559955859918876213260) (lf 16443662517) (lf 16443662517))) (node (node (lf 1556630) (lf 918820090991370268) (lf 1556630) (lf 1556630)) (node (lf 17248559293) (lf 1134992876326158364) (lf 17248559293) (lf 17248559293)) (node (lf 6510288977) (lf 9372081019704308629600) (lf 6510288977) (lf 6510288977)) (node (lf 14093884496544902398014) (lf 7674674287159932289060) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074084997) (lf 3375401) (lf 8560262136579375169606) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 963877534855512118) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769480) (lf 918834384642424872) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047028777) (lf 1130512369261789222) (lf 7047028777) (lf 7047028777))) (node (node (lf 112710479093893) (lf 3391835) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 1135030259721961539) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 7896071250339426730030) (lf 15101206729) (lf 15101206729)) (node (lf 17114718383) (lf 140754334695542) (lf 17114718383) (lf 17114718383))) (node (node (lf 1252030384766599174) (lf 107213926793232) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 2056371) (lf 1135006070465789968) (lf 2056371) (lf 2056371)) (node (lf 1777879) (lf 8265042170506912530496) (lf 1777879) (lf 1777879)) (node (lf 140204310421687) (lf 8707691942095406694412) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29140078370853) (lf 1144021518205829148) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940561512599404548) (lf 7379481341585722294300) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990885) (lf 1130534357481406472) (lf 1990885) (lf 1990885)) (node (lf 141304224686305) (lf 8707836070477622345764) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 9076897076931306881104) (lf 4764852231)) (node (lf 131403384971407) (lf 963877535526600768) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939107644646129676) (lf 1008918473160097832) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 1130537659237564472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222791) (lf 3211625) (lf 11745222791) (lf 11745222791)) (node (lf 105015777091751) (lf 819740897712504848) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443449555) (lf 9372080992216517935150) (lf 16443449555) (lf 16443449555)) (node (lf 132507192074449) (lf 8560036922513145774088) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429642887) (lf 117658683621392) (lf 14429642887) (lf 14429642887)) (node (lf 12953559197) (lf 1144019866924613648) (lf 12953559197) (lf 12953559197)) (node (lf 1007699) (lf 9298239982621621616704) (lf 1007699) (lf 1007699)) (node (lf 7852466233) (lf 1153051256375050252) (lf 7852466233) (lf 7852466233))) (node (node (lf 88858040197222780681601030) (lf 138551552344104) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430036103) (lf 7379517370382741323804) (lf 14430036103) (lf 14430036103)) (node (lf 7852597349) (lf 1130537656284774412) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 9076770953051996094502) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3260687) (lf 9076861034940148318264) (lf 155659)) (node (lf 10920724715757726105608) (lf 1144021519279570988) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933703852041) (lf 7896125283639350624284) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 1130517865612050452) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205138888510980100) (lf 3195205) (lf 1153056760375722092) (lf 9740205138888510980100)) (node (lf 8929043885775664726162) (lf 1080973869248479299) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040730767) (lf 9297978762848117375020) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091565) (lf 1130522267685158992) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 945853788350218387) (lf 3408249) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3825655849) (lf 139646432772112) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254343) (lf 9372080995515052818484) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 9076734907762302648328) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329101) (lf 783712101566103580) (lf 1946329101) (lf 1946329101)) (node (lf 1564855) (lf 1144046255204073488) (lf 1564855) (lf 1564855)) (node (lf 1810637) (lf 9298167931624653324364) (lf 1810637) (lf 1810637)) (node (lf 114852565098911132447113276) (lf 1153055654958497812) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 872488965) (lf 3211553) (lf 8707836088069808390212) (lf 872488965)) (node (lf 11611234469) (lf 878307492533633076) (lf 11611234469) (lf 11611234469)) (node (lf 114912455598217) (lf 900814488306286632) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1130504672546062372) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217674763) (lf 3490125) (lf 42334217674763) (lf 42334217674763)) (node (lf 103916265447589) (lf 1144026468625399884) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843418129) (lf 9298167914032467279916) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503584177088541573222) (lf 1130537662458789992) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12147990677) (lf 3408255) (lf 12147990677) (lf 12147990677)) (node (lf 516123) (lf 918829986595848208) (lf 516123) (lf 516123)) (node (lf 1108004270019068102) (lf 8855355989767643299894) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1135041812513980596) (lf 7969732107153134878732) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6509797393) (lf 963877533110681628) (lf 6509797393) (lf 6509797393)) (node (lf 581699) (lf 6715389547731715719196) (lf 581699) (lf 581699)) (node (lf 141302345441489) (lf 1130484879457419272) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304358887615) (lf 7674728330355460833316) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221601413) (lf 3391789) (lf 8707908146763358076998) (lf 13221601413)) (node (lf 11142112669538808283150) (lf 1080963977066709046) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13758980235) (lf 1135007169977434152) (lf 13758980235) (lf 13758980235)) (node (lf 131957033582820) (lf 1130533259983028262) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 918820095354028164) (lf 3375457) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 30239992635415) (lf 1144037463741677664) (lf 30239992635415) (lf 30239992635415)) (node (lf 132505178579145) (lf 8265042160611307880494) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946257) (lf 8707493781512778776584) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237139) (lf 98960543219728) (lf 1237139) (lf 1237139)) (node (lf 4362575925) (lf 918834384642424848) (lf 4362575925) (lf 4362575925)) (node (lf 15101272265) (lf 7896125303430559924288) (lf 15101272265) (lf 15101272265)) (node (lf 1144050111280234678) (lf 7969876222341210996748) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 88255274414894044026257412) (lf 105564055535656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369609413) (lf 8855220867485170778140) (lf 15369609413) (lf 15369609413)) (node (lf 1990887) (lf 1130481581190922252) (lf 1990887) (lf 1990887)) (node (lf 1157564759124345056) (lf 7231952430489609371686) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 9076843038133824847960) (lf 9597689991)) (node (lf 16174669997) (lf 1008913531800387648) (lf 16174669997) (lf 16174669997)) (node (lf 130306155323589) (lf 1008923970718318632) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478797) (lf 1130517868833275972) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1140973581) (lf 3178861) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669463) (lf 963856087935844368) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832836805) (lf 9297978767246163886132) (lf 14832836805) (lf 14832836805)) (node (lf 16175194321) (lf 7674674271766769500168) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416376981) (lf 123151745310736) (lf 12416376981) (lf 12416376981)) (node (lf 16980091061) (lf 1080973869248479248) (lf 16980091061) (lf 16980091061)) (node (lf 2056413) (lf 8855355999663247949896) (lf 2056413) (lf 2056413)) (node (lf 1693418338862694456) (lf 9076545759876487626766) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 88859811120685952352403462) (lf 810742501865848876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 8855256896282189807644) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 140754333827084) (lf 7315693637) (lf 7315693637)) (node (lf 3482023) (lf 1153056755678101542) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 7674737355146901635140) (lf 1138821)) (node (lf 1400875) (lf 864786790463569966) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 9371864809538799108124) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 1130537656821645332) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740205152083120300036) (lf 3342661) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64324987412501) (lf 1144024269602144328) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040648847) (lf 8265006130714777223212) (lf 16040648847) (lf 16040648847)) (node (lf 139104127393965) (lf 1130537660848177232) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182836931262867980292) (lf 3539321) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362543145) (lf 864785690750451728) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151174) (lf 8265006136212335362102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 1153040260990173192) (lf 16577880243) (lf 16577880243))) (node (node (lf 103364630315148) (lf 819740898585133084) (lf 103364630315148) (lf 103364630315148)) (node (lf 2089151) (lf 810733698323644444) (lf 2089151) (lf 2089151)) (node (lf 14832738461) (lf 8855446079352376918102) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131196) (lf 6789149506826970382372) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 9076843027138708570180) (lf 1409392645)) (node (lf 12684992677) (lf 1008905279020490804) (lf 12684992677) (lf 12684992677)) (node (lf 128107668971721) (lf 963865983540641832) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 1130531060825522212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 3244369) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460757) (lf 1080981569252753494) (lf 134702859460757) (lf 134702859460757)) (node (lf 62128917192721) (lf 7084369475098456277038) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 1130537662727225452) (lf 16175194347) (lf 16175194347))) (node (node (lf 1482901) (lf 3539327) (lf 1482901) (lf 1482901)) (node (lf 1564861) (lf 1135002771930857488) (lf 1564861) (lf 1564861)) (node (lf 1108003719927611542) (lf 9298122883533751631926) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986896951) (lf 9076536751577721241612) (lf 7986896951) (lf 7986896951))) (node (node (lf 303139) (lf 1080953531236483100) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 7895981168451274506268) (lf 1630403) (lf 1630403)) (node (lf 140752589652176) (lf 1130494775062216712) (lf 140752589652176) (lf 140752589652176)) (node (lf 1153061709118554302) (lf 7969930278730879074340) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 7231862348606289805445) (lf 3522861) (lf 8560262142076933308496) (lf 7231862348606289805445)) (node (lf 11142328850567594819598) (lf 900825483422728227) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 1135012667535654952) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957033566408) (lf 140754334040102) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 1144046257687216240) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728595) (lf 8265105211006091182126) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 7969732104954111623176) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1499287) (lf 105564055535632) (lf 1499287) (lf 1499287)) (node (lf 4094074925) (lf 1135007169977434128) (lf 4094074925) (lf 4094074925)) (node (lf 778333) (lf 9371864829330008408128) (lf 778333) (lf 778333)) (node (lf 7986913385) (lf 7969930265536739541004) (lf 7986913385) (lf 7986913385))) (node (node (lf 1026919682631049378) (lf 112161125400616) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 7084360458003596869660) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 1130504670935449612) (lf 1925315) (lf 1925315)) (node (lf 1157564758318907584) (lf 9002839861568947552294) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 10134610055) (lf 3359035) (lf 9076897081329353392216) (lf 10134610055)) (node (lf 131954281660588) (lf 1135012667535679552) (lf 131954281660588) (lf 131954281660588)) (node (lf 121509793800333) (lf 1080987063388209192) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722466349) (lf 1130534361507938372) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5435957263) (lf 3211631) (lf 5435957263) (lf 5435957263)) (node (lf 7010591510958326464662) (lf 1144000075715018768) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564237461) (lf 8855301945472603127860) (lf 14564237461) (lf 14564237461)) (node (lf 141303419347153) (lf 7969876220142187741192) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14564139159) (lf 131954482479120) (lf 14564139159) (lf 14564139159)) (node (lf 9298023808193998979228) (lf 1008918473160097808) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 137453719142602) (lf 9371909869724328706120) (lf 137453719142602) (lf 137453719142602)) (node (lf 1024123) (lf 1153056754067488782) (lf 1024123) (lf 1024123))) (node (node (lf 1035927981061849222) (lf 918828892922937388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874311) (lf 7527136358968959959068) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 1130512367651176462) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 7969930289725995352120) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3211543) (lf 9002902928456405270596) (lf 1138823)) (node (lf 11745468587) (lf 1008901980485607470) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 9371909845535072895004) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798631) (lf 1130517865746268182) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739467) (lf 3260743) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 1008918479804039244) (lf 64324987297813) (lf 64324987297813)) (node (lf 130855843971214) (lf 8265042159511796252716) (lf 130855843971214) (lf 130855843971214)) (node (lf 9298226494919463764140) (lf 1130533263338471512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1243022086335799300) (lf 3391869) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 12953526455) (lf 1008900880973791248) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038389123694614) (lf 7527172402059630149686) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566517) (lf 9003074032256896827400) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282651824268) (lf 878307490923020316) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575609) (lf 918820090991149084) (lf 12953575609) (lf 12953575609)) (node (lf 8523604055) (lf 9372026971011221946454) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 8707610890496253411364) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3227943) (lf 8560226107782356140102) (lf 4630683653)) (node (lf 15906349229) (lf 1144013269854871604) (lf 15906349229) (lf 15906349229)) (node (lf 8560262142083443769540) (lf 963869282075574312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258185) (lf 1130538757407031332) (lf 7047258185) (lf 7047258185))) (node (node (lf 95118293049483) (lf 3424599) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759956) (lf 1080987066810892384) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078722576) (lf 9297978763947629002798) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194287) (lf 1130538762373087342) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925125) (lf 10939072528) (lf 12147925125) (lf 12147925125)) (node (lf 1564851) (lf 918833285130780688) (lf 1564851) (lf 1564851)) (node (lf 5973401673) (lf 9298239977124063477814) (lf 5973401673) (lf 5973401673)) (node (lf 69826975260759) (lf 8560036924712169029644) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1368227) (lf 1134992876326379548) (lf 1368227) (lf 1368227)) (node (lf 11953940561512800755778) (lf 9371720694350722990108) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 827427) (lf 1130517864806744072) (lf 827427) (lf 827427)) (node (lf 141304359002305) (lf 9002947946860493013028) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 8707908152260916215888) (lf 2617319431)) (node (lf 16040452263) (lf 918839882200670272) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947140) (lf 1080973869248479272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 1130522266074546232) (lf 16040960235) (lf 16040960235))) (node (node (lf 1215997189231337478) (lf 3228003) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 93696104730989123407757334) (lf 85764591550480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728659) (lf 8855446057362144362542) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 1153011673687425032) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429905047) (lf 109964249595920) (lf 14429905047) (lf 14429905047)) (node (lf 8389107757) (lf 963875879145439248) (lf 8389107757) (lf 8389107757)) (node (lf 761883) (lf 9371909865326282195008) (lf 761883) (lf 761883)) (node (lf 7986815033) (lf 8560262104693537964044) (lf 7986815033) (lf 7986815033))) (node (node (lf 1368103) (lf 123151745310760) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 8855247889082935050268) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1597603) (lf 1130522263121756172) (lf 1597603) (lf 1597603)) (node (lf 3195139) (lf 8560226090190170095654) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 9076861061328427384936) (lf 13355901063)) (node (lf 16107700396) (lf 1144021520621748288) (lf 16107700396) (lf 16107700396)) (node (lf 8707854109071898132620) (lf 8264925065921484406828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091627) (lf 1130517868967493702) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5435957257) (lf 3375473) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 100059182333968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443285653) (lf 8855337974269622157364) (lf 16443285653) (lf 16443285653)) (node (lf 17248952553) (lf 7674737322161552801800) (lf 17248952553) (lf 17248952553))) (node (node (lf 14564139145) (lf 139648916504592) (lf 14564139145) (lf 14564139145)) (node (lf 8523358271) (lf 1008923970718318608) (lf 8523358271) (lf 8523358271)) (node (lf 6510321693) (lf 9298239987019668127816) (lf 6510321693) (lf 6510321693)) (node (lf 2089211) (lf 8560117993903508357140) (lf 2089211) (lf 2089211))) (node (node (lf 57727112241189) (lf 1008900885470511148) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 9298023790048298139676) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 1130534357884059662) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 8560262128882793775160) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3326221) (lf 9076843020541638803512) (lf 90117)) (node (lf 57728185999397) (lf 1135001675037114412) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 8855337961075482624028) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 1130504671472320532) (lf 16443547813) (lf 16443547813))) (node (node (lf 22541129293829) (lf 3522881) (lf 9076870070726705397868) (lf 22541129293829)) (node (lf 12148170899) (lf 963880284506996808) (lf 12148170899) (lf 12148170899)) (node (lf 14027415695) (lf 7084369473998944649260) (lf 14027415695) (lf 14027415695)) (node (lf 132507057823949) (lf 1130537660177088582) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161191059) (lf 3391859) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 123151745089552) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269451923604) (lf 9298167918430513791028) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986913395) (lf 7969930263337716285448) (lf 7986913395) (lf 7986913395))) (node (node (lf 118759605043336) (lf 107212853018652) (lf 118759605043336) (lf 118759605043336)) (node (lf 1581247) (lf 1135030259721961488) (lf 1581247) (lf 1581247)) (node (lf 15101305037) (lf 9298122895628379537484) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 8707908119275567382548) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597587) (lf 3473693) (lf 8707800059272789360708) (lf 1597587)) (node (lf 11068316684945203691532) (lf 819754099167117364) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147913) (lf 9372026939125384740892) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 140754333909014) (lf 15638257831) (lf 15638257831))) (node (node (lf 909820592747806859) (lf 3375437) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716973740197) (lf 1135019269370642508) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535388905489) (lf 9298122878036193493036) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574767) (lf 140754334449752) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10537312403) (lf 3539325) (lf 10537312403) (lf 10537312403)) (node (lf 499755) (lf 819750793317302288) (lf 499755) (lf 499755)) (node (lf 135804116164807) (lf 9371846809433940754486) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549861) (lf 6125057699778824273932) (lf 16980549861) (lf 16980549861))) (node (node (lf 1556622) (lf 918841536836894748) (lf 1556622) (lf 1556622)) (node (lf 17248559289) (lf 1144000075715117084) (lf 17248559289) (lf 17248559289)) (node (lf 12986944728738600517712) (lf 137997836312584) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544365527102) (lf 8560118002699601379364) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221568645) (lf 3424553) (lf 8707836089169320017990) (lf 13221568645)) (node (lf 1433647) (lf 1008906383028650038) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443753096) (lf 963870381587218472) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 1130517866820010022) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552835717) (lf 3440987) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 1135030264486920288) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948553) (lf 8265006131814288850990) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762366017710) (lf 6124949611188743929864) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1252047976952643590) (lf 95668450738192) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 2056363) (lf 1144013269854748688) (lf 2056363) (lf 2056363)) (node (lf 123709622509769) (lf 8855337980866691924032) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323383) (lf 9076626823570268815372) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88253503491431971867082756) (lf 94568939094056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758963909) (lf 7527055294175667142684) (lf 13758963909) (lf 13758963909)) (node (lf 1876163) (lf 1130537656016338952) (lf 1876163) (lf 1876163)) (node (lf 141304224686273) (lf 8707908128071660404772) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2617434119) (lf 3408183) (lf 1153056758496673872) (lf 2617434119)) (node (lf 131403384938639) (lf 1008911876090232867) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 1080976068271767592) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 1130538758749208632) (lf 1941613) (lf 1941613))) (node (node (lf 1171591) (lf 3228009) (lf 1171591) (lf 1171591)) (node (lf 135802505339063) (lf 864776894657298448) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564352149) (lf 7379517383576880857140) (lf 14564352149) (lf 14564352149)) (node (lf 16175194345) (lf 8707610875103090622472) (lf 16175194345) (lf 16175194345))) (node (node (lf 14429905047) (lf 117653516083216) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 918844280247222288) (lf 16980123837) (lf 16980123837)) (node (lf 104576584825608356753915930) (lf 9372026958916594040896) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7047159865) (lf 1153055654421626892) (lf 7047159865) (lf 7047159865))) (node (node (lf 88859811120685952419553314) (lf 139648916504616) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8486466154191170060422) (lf 7527091322972686172188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 1107962482066153484) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 8707908129171172032550) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3457297) (lf 9076897063737167347768) (lf 286739)) (node (lf 10920940896786378440740) (lf 810743601377476654) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874249) (lf 8265060165114212745244) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 1130522263658627092) (lf 7986815079) (lf 7986815079))) (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 1153056760509939822) (lf 79791760605864921497911300)) (node (lf 1482805) (lf 1080973874818842696) (lf 1482805) (lf 1482805)) (node (lf 16040681671) (lf 7379562415175108132908) (lf 16040681671) (lf 16040681671)) (node (lf 132507057627309) (lf 1130531063778312272) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 783720896249823248) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106488855) (lf 7379562420672666271798) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 1153035862943596552) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663780156267462668) (lf 878297595318222876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325175) (lf 1144052852273938448) (lf 17114325175) (lf 17114325175)) (node (lf 2072797) (lf 9371954907919625748556) (lf 2072797) (lf 2072797)) (node (lf 141304224719085) (lf 1153056754470141972) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 9076770969544670511172) (lf 1409359877)) (node (lf 11611234445) (lf 900827139937992756) (lf 11611234445) (lf 11611234445)) (node (lf 128107668906181) (lf 1008900880973791272) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781959) (lf 1130512369127571492) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3539277) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973625493) (lf 1008923975214694486) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192777) (lf 9371954890327439704108) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361578709332567834670) (lf 1130538761970434152) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1286293) (lf 3441023) (lf 1286293) (lf 1286293)) (node (lf 417835) (lf 963865983540641808) (lf 417835) (lf 417835)) (node (lf 972895731106496662) (lf 9298077847537477845046) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023543) (lf 8560027917512914272268) (lf 2023543) (lf 2023543))) (node (node (lf 6510092317) (lf 1008895937198424092) (lf 6510092317) (lf 6510092317)) (node (lf 614467) (lf 7084324429206577840156) (lf 614467) (lf 614467)) (node (lf 1153045214430691536) (lf 1130485978969063432) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 1153061709118619886) (lf 8560172045895129923620) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 11074183301) (lf 3440941) (lf 9076843028238220197958) (lf 11074183301)) (node (lf 11142328850567594852390) (lf 1135007172595253302) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1925323) (lf 1144014369366392872) (lf 1925323) (lf 1925323)) (node (lf 1080992019110461640) (lf 1130534359494672422) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918828891447050372) (lf 3408225) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633258023) (lf 1135039058432458864) (lf 65424633258023) (lf 65424633258023)) (node (lf 132506252353741) (lf 9298059828740921819182) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 6125057697579801018376) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159251) (lf 100066497314832) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 963870381587218448) (lf 4362575917) (lf 4362575917)) (node (lf 1843417) (lf 8265060184905422045248) (lf 1843417) (lf 1843417)) (node (lf 1112522164304265398) (lf 8560172032700990390284) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99517413499013) (lf 109962102112296) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758931077) (lf 9297942725255005323292) (lf 13758931077) (lf 13758931077)) (node (lf 1892547) (lf 1130484879725854732) (lf 1892547) (lf 1892547)) (node (lf 1157564759124345024) (lf 7674674288259443916838) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 1153049062452035672) (lf 10134560903)) (node (lf 16174817455) (lf 1080969474624847936) (lf 16174817455) (lf 16174817455)) (node (lf 114912724033677) (lf 1080981565829988392) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478765) (lf 1130522266879852612) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 44531361898509) (lf 3244397) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968418967) (lf 1008892084880637968) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443482329) (lf 7379562419573154644020) (lf 16443482329) (lf 16443482329)) (node (lf 141303419347177) (lf 8560117987306438590472) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14563860629) (lf 123158389325840) (lf 14563860629) (lf 14563860629)) (node (lf 12684992669) (lf 1135017065582231568) (lf 12684992669) (lf 12684992669)) (node (lf 1728715) (lf 9298077857433082495048) (lf 1728715) (lf 1728715)) (node (lf 1693418338057388088) (lf 8707836058382994440206) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 819750800901554310) (lf 864785697394393132) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 9297978754052024352796) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 1130494775464869902) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 7305793459875714990136) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 7969885260326791331908) (lf 1204357)) (node (lf 3154485291) (lf 900827139535339566) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 8265105201110486532124) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927751) (lf 1130538756333289492) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004103) (lf 3162439) (lf 13490004103) (lf 13490004103)) (node (lf 31339638464533) (lf 963882476215304259) (lf 31339638464533) (lf 31339638464533)) (node (lf 130855844004038) (lf 8855301941074556616748) (lf 130855844004038) (lf 130855844004038)) (node (lf 9298240007368016167116) (lf 1130538760359821392) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1243008891726479364) (lf 3187075) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11511056563710617616424) (lf 900814488306286608) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 103366625961301253300994070) (lf 8855301946572114755638) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 8707908112678497615880) (lf 2007157) (lf 2007157))) (node (node (lf 120956816359564) (lf 864776894657355804) (lf 120956816359564) (lf 120956816359564)) (node (lf 1581121) (lf 819740897712603164) (lf 1581121) (lf 1581121)) (node (lf 16980353181) (lf 9298167937122211463254) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 7674593222366639472676) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 9076861041537218084932) (lf 2483134469)) (node (lf 11611185293) (lf 1008913530995081268) (lf 11611185293) (lf 11611185293)) (node (lf 119311039013001) (lf 1008901980485435432) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 1130533259848810532) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 3342673) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702322458773) (lf 1080981565829988419) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716473473078755400) (lf 7896026214343152943150) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194343) (lf 1130538762238869612) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339626117) (lf 89620666875920) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548467) (lf 1144009971319816208) (lf 1548467) (lf 1548467)) (node (lf 1777753) (lf 8855446061760190873654) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 1153011673955860492) (lf 8523800663) (lf 8523800663))) (node (node (lf 319523) (lf 1080949679992627228) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 8264916049926136627228) (lf 1663171) (lf 1663171)) (node (lf 140752589619408) (lf 1130504670667014152) (lf 140752589619408) (lf 140752589619408)) (node (lf 1148555360443678910) (lf 8560226089090658467876) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1105927) (lf 3359023) (lf 8707836094666878156880) (lf 1105927)) (node (lf 11745452199) (lf 900825483422752832) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 918844280247222312) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 1130511270958104632) (lf 1925227) (lf 1925227))) (node (node (lf 9961448974183116652550) (lf 3514795) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407855654) (lf 1144046255204073539) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839151123) (lf 8855401021365870575662) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792662171728) (lf 8560027915313891016712) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1761431) (lf 105557613084688) (lf 1761431) (lf 1761431)) (node (lf 4094074909) (lf 1144014369366392848) (lf 4094074909) (lf 4094074909)) (node (lf 761939) (lf 8265105220901695832128) (lf 761939) (lf 761939)) (node (lf 7986913369) (lf 8560226075896518934540) (lf 7986913369) (lf 7986913369))) (node (node (lf 1026915284114751620) (lf 112163272884264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027664485213765386246) (lf 7379508363183486566428) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925283) (lf 1130511268005314572) (lf 1925283) (lf 1925283)) (node (lf 1157563658807279808) (lf 9076626837863919976486) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 1153056759033544792) (lf 11208351879)) (node (lf 16107552940) (lf 1135014321366990912) (lf 16107552940) (lf 16107552940)) (node (lf 130305886822541) (lf 1135030259721961512) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 1130537660042870852) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 94560953106448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443449493) (lf 9298023803242437673012) (lf 16443449493) (lf 16443449493)) (node (lf 17248952557) (lf 8560172030501967134728) (lf 17248952557) (lf 17248952557))) (node (node (lf 12416360585) (lf 138549404860432) (lf 12416360585) (lf 12416360585)) (node (lf 1564735) (lf 1080976068271767568) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 8855446071655795523656) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 7674584206371291693076) (lf 1040507) (lf 1040507))) (node (node (lf 8486322024707295297670) (lf 918828887084392492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 7896071240443822080028) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 1130517865209397262) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 8560226100085774745656) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 9076689904751377694788) (lf 1335431)) (node (lf 11611234443) (lf 1008913530592428078) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 8855446047466539712540) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 1130522263792844822) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3293511) (lf 9597722763) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 1080976071694614604) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130855441318030) (lf 7896125292435443646508) (lf 130855441318030) (lf 130855441318030)) (node (lf 9298240007367613317292) (lf 1130534362850115672) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10537312403) (lf 3416479) (lf 10537312403) (lf 10537312403)) (node (lf 12953526453) (lf 1080958476085461008) (lf 12953526453) (lf 12953526453)) (node (lf 119311441748167) (lf 7896107283534492270646) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 9076861008551869251592) (lf 7852564533) (lf 7852564533))) (node (node (lf 12819030159) (lf 900805692213452828) (lf 12819030159) (lf 12819030159)) (node (lf 141300197744825) (lf 963856087935942684) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 9372081014206750490710) (lf 1843297) (lf 1843297)) (node (lf 69826975227967) (lf 9002758795676143108132) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4630814725) (lf 3260711) (lf 8707800060372300988486) (lf 4630814725)) (node (lf 15906218125) (lf 864791194952532022) (lf 15906218125) (lf 15906218125)) (node (lf 7969930299079227113608) (lf 1008905279020367912) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584161865) (lf 140754334023716) (lf 7584161865) (lf 7584161865))) (node (node (lf 112710479093899) (lf 3473751) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002839869819446395028) (lf 1080987063388209219) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432137) (lf 9371765740242601426990) (lf 14027432137) (lf 14027432137)) (node (lf 17114718443) (lf 140754334629998) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237015) (lf 13086556176) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 963869282075574288) (lf 1564843) (lf 1564843)) (node (lf 6510288969) (lf 9372026953419035902006) (lf 6510288969) (lf 6510288969)) (node (lf 69826975260727) (lf 9076545758776975998988) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1400995) (lf 1135014318951071772) (lf 1400995) (lf 1400995)) (node (lf 11953832472922519257092) (lf 6641611578635998052380) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 106994141370981130044981282) (lf 1130522262853320712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358904033) (lf 9076734923155465437220) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 9076843033735778336848) (lf 4764803079)) (node (lf 12819226767) (lf 918841539252813888) (lf 12819226767) (lf 12819226767)) (node (lf 100344237589254090412032012) (lf 1135017065582231592) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 1130531062167699512) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 3309923) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730988573316399126) (lf 774704900767711248) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309215443) (lf 9298167915131978907694) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 6789149491433807593480) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12282159251) (lf 112161125400592) (lf 12282159251) (lf 12282159251)) (node (lf 8389107741) (lf 1008911876090232848) (lf 8389107741) (lf 8389107741)) (node (lf 778315) (lf 8855446067257749012544) (lf 778315) (lf 778315)) (node (lf 7986683961) (lf 8707836057283482812428) (lf 7986683961) (lf 7986683961))) (node (node (lf 30239724216359) (lf 123158389325864) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430052551) (lf 9297969746852769595420) (lf 14430052551) (lf 14430052551)) (node (lf 8929278100447367282850) (lf 1130531059214909452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 9076734924254977064998) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 1153051262549065832) (lf 13356032135)) (node (lf 1466419) (lf 918844280247222307) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 7084360466799689891884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 1130522267014070342) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10035389073414974177288) (lf 3408241) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 105557411561488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269854691524) (lf 8265060178308352278580) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16175145169) (lf 7969885227341442498568) (lf 16175145169) (lf 16175145169))) (node (node (lf 101165137297544) (lf 139646432993296) (lf 101165137297544) (lf 101165137297544)) (node (lf 4228309039) (lf 1080981565829988368) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 9372026963314640552008) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 9076626827968315326484) (lf 2056435) (lf 2056435))) (node (node (lf 31338833174537) (lf 1008900880973979692) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852101) (lf 9371810766343270563868) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 1130537656418992142) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 9002983986652628320312) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 1153049060304551992) (lf 155653)) (node (lf 57727112224777) (lf 1135001672419401772) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 9298059818845317169180) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 1130511268542185492) (lf 15369543845) (lf 15369543845))) (node (node (lf 40134926016521) (lf 3547567) (lf 1153052362329145452) (lf 40134926016521)) (node (lf 16308936883) (lf 1008916274136809539) (lf 16308936883) (lf 16308936883)) (node (lf 16040730823) (lf 8264961094718503436332) (lf 16040730823) (lf 16040730823)) (node (lf 132507057823917) (lf 1130538759688732742) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 131948911853584) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269854576788) (lf 9371954894725486215220) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986896947) (lf 8560226073697495678984) (lf 7986896947) (lf 7986896947))) (node (node (lf 237595) (lf 774708756574732316) (lf 237595) (lf 237595)) (node (lf 17114341567) (lf 1144037459110920208) (lf 17114341567) (lf 17114341567)) (node (lf 16980386013) (lf 9371909871923351961676) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675216444) (lf 9076843000750429503508) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 9076734940747651481668) (lf 7158066364012550996100)) (node (lf 11068532865973856059428) (lf 864790095440904244) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119311039013061) (lf 9372080982320913285148) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 747687700647411739) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 1144026466477916236) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192781) (lf 9371909854331165917228) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324271) (lf 1130533264412213352) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147925139) (lf 3359103) (lf 12147925139) (lf 12147925139)) (node (lf 516147) (lf 864786790262095888) (lf 516147) (lf 516147)) (node (lf 118211661586583) (lf 7896125297933001785398) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 6789140486433576091660) (lf 16980549813) (lf 16980549813))) (node (node (lf 12751913102) (lf 963859940924637212) (lf 12751913102) (lf 12751913102)) (node (lf 1153027620231151800) (lf 6420241642551826022428) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474265) (lf 1130480481410842632) (lf 141302345474265) (lf 141302345474265)) (node (lf 115457101795695841518534718) (lf 9002839860469435924516) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000375941) (lf 3457321) (lf 9076770970644182138950) (lf 10000375941)) (node (lf 61026049810471) (lf 1008906378532118582) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679563) (lf 1008906378532012072) (lf 1679563) (lf 1679563)) (node (lf 132506789404873) (lf 1130522264866586662) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112711552966797) (lf 3490139) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508519) (lf 1144037461594194016) (lf 65424767508519) (lf 65424767508519)) (node (lf 16175079633) (lf 9298023799943902789678) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 6789032397843495747592) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044238822162438) (lf 107214061027344) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1126004373065187498) (lf 864791188308672528) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101272279) (lf 9298059838636526469184) (lf 15101272279) (lf 15101272279)) (node (lf 1144050111280365782) (lf 1153022669072302092) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88255274378863047984037892) (lf 95668450738216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 7895990175650529263644) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 1130538755527983112) (lf 1876131) (lf 1876131)) (node (lf 141304224555201) (lf 9076861023945032040484) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 8707908156658962727000) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 1008911880586788928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 1135019264605519912) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930667) (lf 140754334187576) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1433743) (lf 3309929) (lf 1433743) (lf 1433743)) (node (lf 101717107859607) (lf 900805692213133328) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443400389) (lf 8264961099116549947444) (lf 16443400389) (lf 16443400389)) (node (lf 141303419363537) (lf 9076545756577952743432) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118209782145159) (lf 117660831105040) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 963880277192015888) (lf 12685058221) (lf 12685058221)) (node (lf 1810643) (lf 9372081002112122585152) (lf 1810643) (lf 1810643)) (node (lf 1693418338862825560) (lf 1153056753933271052) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 88859811084653856798556166) (lf 139646432993320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 7896026204447548293148) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 1107962482402443276) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 9076843010646034153510) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 1153055657374416952) (lf 77978150488493595035746308)) (node (lf 10920940896786378440712) (lf 878301994572759086) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57730333745161) (lf 8855355975473992138780) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 1130531059751780372) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205152082650513412) (lf 3260741) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638579237) (lf 1135017065582231619) (lf 31339638579237) (lf 31339638579237)) (node (lf 13624729743) (lf 7527136367765052981292) (lf 13624729743) (lf 13624729743)) (node (lf 139104127590605) (lf 1130533262801600592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 29139004465171) (lf 3449251) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362543157) (lf 810742494416699408) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254295) (lf 7527136373262611120182) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 8560262102494514708488) (lf 16443662515) (lf 16443662515))) (node (node (lf 103914386137229) (lf 810737553593761820) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 774704900767809564) (lf 1564847) (lf 1564847)) (node (lf 1810589) (lf 9298239989218691383372) (lf 1810589) (lf 1810589)) (node (lf 141304224653533) (lf 7674584207470803320854) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 1153040265016705092) (lf 2483101701)) (node (lf 15906218155) (lf 918833285130903604) (lf 15906218155) (lf 15906218155)) (node (lf 119310502109321) (lf 819750793317302312) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 1130517866685792292) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 3178833) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025317) (lf 1008923970718318659) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750363153) (lf 7084360467899201519662) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503521126143666995246) (lf 140754334580840) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12147925125) (lf 3473791) (lf 12147925125) (lf 12147925125)) (node (lf 417819) (lf 1008901980485435408) (lf 417819) (lf 417819)) (node (lf 1108004270019068054) (lf 8265105215404137693238) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523800691) (lf 8707601870102859120652) (lf 8523800691) (lf 8523800691))) (node (node (lf 6510092305) (lf 1008892084880957468) (lf 6510092305) (lf 6510092305)) (node (lf 680003) (lf 7379472334386467536924) (lf 680003) (lf 680003)) (node (lf 123709823844560) (lf 1130493675550572552) (lf 123709823844560) (lf 123709823844560)) (node (lf 9445881521099734106302) (lf 7674737337554715590692) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13221666949) (lf 3457325) (lf 9076861042636729712710) (lf 13221666949)) (node (lf 11142328842320922066958) (lf 1135007169977540662) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1663115) (lf 963875879145439272) (lf 1663115) (lf 1663115)) (node (lf 128108541542600) (lf 1130537658029604902) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828892453707914) (lf 3440993) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65425170161703) (lf 1135039055815114819) (lf 65425170161703) (lf 65425170161703)) (node (lf 132506252353737) (lf 7896125293534955274286) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695761) (lf 6789140484234552836104) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429642899) (lf 100060054863888) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 1008906378532012048) (lf 4362575901) (lf 4362575901)) (node (lf 1777865) (lf 8855355995265201438784) (lf 1777865) (lf 1777865)) (node (lf 1144050110474928310) (lf 7969885229540465754124) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 125906229436549) (lf 109964249595944) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369543813) (lf 9371729701549977747484) (lf 15369543813) (lf 15369543813)) (node (lf 1892515) (lf 747674506507804684) (lf 1892515) (lf 1892515)) (node (lf 1157564759124213952) (lf 8560118003799113007142) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11208302727) (lf 3277113) (lf 8781713147352444665944) (lf 11208302727)) (node (lf 16174817453) (lf 1080969471201927232) (lf 16174817453) (lf 16174817453)) (node (lf 130306960662733) (lf 1135024762163740712) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727060930637) (lf 1130531062973005892) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1140973577) (lf 3309933) (lf 1140973577) (lf 1140973577)) (node (lf 105015642742935) (lf 1080949679992307728) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832836757) (lf 7527136372163099492404) (lf 14832836757) (lf 14832836757)) (node (lf 132507057856721) (lf 7305793433487435923464) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416376969) (lf 131952334995472) (lf 12416376969) (lf 12416376969)) (node (lf 16980091053) (lf 1144024264971190288) (lf 16980091053) (lf 16980091053)) (node (lf 2056403) (lf 9371864833728054919240) (lf 2056403) (lf 2056403)) (node (lf 1693417238545760312) (lf 8707908115977032499214) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1035927981531652258) (lf 864785690951942188) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 9371765730346996776988) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 1130504671069667342) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 7969885253729721565240) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 8560181070686570725444) (lf 1335429)) (node (lf 3154468875) (lf 918829992434565166) (lf 3154468875) (lf 3154468875)) (node (lf 128106595147973) (lf 8855401011470265925660) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 140754333892628) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004101) (lf 3211591) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864357) (lf 1008918477656555596) (lf 64325255864357) (lf 64325255864357)) (node (lf 114362766901390) (lf 9298023798844391161900) (lf 114362766901390) (lf 114362766901390)) (node (lf 9298240007368016167084) (lf 140754334384208) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1243022086335799314) (lf 3219847) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 106115288719541) (lf 918828887084204048) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215151126) (lf 9298023804341949300790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566579) (lf 9076842994153359736840) (lf 8389566579) (lf 8389566579))) (node (node (lf 120958896808084) (lf 864780749122306076) (lf 120958896808084) (lf 120958896808084)) (node (lf 4362592313) (lf 864776894657396764) (lf 4362592313) (lf 4362592313)) (node (lf 6510338135) (lf 9371954913417183887446) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513899808129212) (lf 7969741127546529169444) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 1153051260133146692) (lf 4630618117)) (node (lf 15906218149) (lf 1080962877555081268) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035209) (lf 819754091852234792) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274569) (lf 1130534359360454692) (lf 7047274569) (lf 7047274569))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936804533563976614036) (lf 1135024762163740739) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396644407632368042000) (lf 8264961095818015064110) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114734831) (lf 140754334613612) (lf 17114734831) (lf 17114734831))) (node (node (lf 10537312389) (lf 85766403489808) (lf 10537312389) (lf 10537312389)) (node (lf 1548459) (lf 819754091852234768) (lf 1548459) (lf 1548459)) (node (lf 53332287348809) (lf 9298167919530025418806) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800631) (lf 6789149493632830849036) (lf 8523800631) (lf 8523800631))) (node (node (lf 352291) (lf 1080971123422527516) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 8855211860285916020764) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 1130511267736879112) (lf 843877) (lf 843877)) (node (lf 141304359002353) (lf 8707800041680603316260) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1006706695) (lf 3408175) (lf 9076770976141740277840) (lf 1006706695)) (node (lf 12819226791) (lf 900827140743299136) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162573) (lf 963880277192015912) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 1130512370469748792) (lf 7449976939) (lf 7449976939))) (node (node (lf 1215980696489771014) (lf 3162467) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 93696104730989123407855638) (lf 1144052854756982908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761491) (lf 9298122879135705120814) (lf 1761491) (lf 1761491)) (node (lf 1657386792662138960) (lf 8707601867903835865096) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12282159239) (lf 107215269134352) (lf 12282159239) (lf 12282159239)) (node (lf 8389107765) (lf 900825483422728208) (lf 8389107765) (lf 8389107765)) (node (lf 761931) (lf 8855401031261475225664) (lf 761931) (lf 761931)) (node (lf 7986913337) (lf 8707800028486463782924) (lf 7986913337) (lf 7986913337))) (node (node (lf 1026919682161262724) (lf 117660831105064) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736542807803314182) (lf 7896017197248293535772) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990851) (lf 1130512367516958732) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 1153022670817132582) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3473723) (lf 8781713156148537688168) (lf 13355835527)) (node (lf 131954281660588) (lf 1144019869408149568) (lf 131954281660588) (lf 131954281660588)) (node (lf 8707854109071898132676) (lf 1144037459110920232) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630630988) (lf 1130538759554515012) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 44531361882121) (lf 3309935) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 95660598951952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443482309) (lf 7527172400960118521908) (lf 16443482309) (lf 16443482309)) (node (lf 16175177937) (lf 8707745983091911983112) (lf 16175177937) (lf 16175177937))) (node (node (lf 14563844233) (lf 138546787147792) (lf 14563844233) (lf 14563844233)) (node (lf 4362592311) (lf 1135019264605519888) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 9298167929425630068808) (lf 6510321741) (lf 6510321741)) (node (lf 1007731) (lf 6789149498030877360148) (lf 1007731) (lf 1007731))) (node (node (lf 31338833174565) (lf 918841537910636588) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745223) (lf 8265006121918684200988) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 1130531059349127182) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 8707800052675719594040) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 1153030369411907652) (lf 1597575)) (node (lf 8633859947400709554314) (lf 1080959575597277230) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 9298167905236374257692) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 1130531059885998102) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3342663) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 1080976068271767619) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 8265060173910305767468) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1130537661385048152) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 3441021) (lf 12147925139) (lf 12147925139)) (node (lf 105565532897460) (lf 1135001672419213328) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804250415303) (lf 8265042165009354391606) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329300533) (lf 1153051256106614792) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12751913102) (lf 900827138327379996) (lf 12751913102) (lf 12751913102)) (node (lf 17248559295) (lf 1008892084880736284) (lf 17248559295) (lf 17248559295)) (node (lf 6510321753) (lf 9298240000213807661152) (lf 6510321753) (lf 6510321753)) (node (lf 14093884496544902529118) (lf 9076545771971115532324) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 9076734941847163109446) (lf 9463472261)) (node (lf 103915460010125) (lf 864791188510081078) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560226109437932765320) (lf 1144013269854748712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584161833) (lf 1130504672680280102) (lf 7584161833) (lf 7584161833))) (node (node (lf 112711552835723) (lf 3490135) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857884217955877012) (lf 1080987068958376032) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206733) (lf 7379562416274619760686) (lf 15101206733) (lf 15101206733)) (node (lf 17114718439) (lf 1130538762775740532) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832446984211) (lf 94568939094032) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056383) (lf 1008905279020367888) (lf 2056383) (lf 2056383)) (node (lf 15101272279) (lf 7527172407557188288576) (lf 15101272279) (lf 15101272279)) (node (lf 65428660084791) (lf 7674674273965792755724) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1466531) (lf 1144003926019784732) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 6715398554930970476572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 1130531058946473992) (lf 1892581) (lf 1892581)) (node (lf 141304358904001) (lf 1153035864822644772) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1543626759) (lf 3424565) (lf 9076861048134287851600) (lf 1543626759)) (node (lf 16040583343) (lf 963875884313002048) (lf 16040583343) (lf 16040583343)) (node (lf 100344827885064449117683724) (lf 1144024264971190312) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 1130533261190987832) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171595) (lf 3342691) (lf 1171595) (lf 1171595)) (node (lf 101717107957927) (lf 783712100156669968) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 9371954891426951331886) (lf 14430134419) (lf 14430134419)) (node (lf 16175194349) (lf 7674593206973476683784) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429642899) (lf 112155286855696) (lf 14429642899) (lf 14429642899)) (node (lf 12953559221) (lf 1080969471201902608) (lf 12953559221) (lf 12953559221)) (node (lf 778267) (lf 9298167925027583557696) (lf 778267) (lf 778267)) (node (lf 7852597337) (lf 9076770938758344933388) (lf 7852597337) (lf 7852597337))) (node (node (lf 30239724199943) (lf 131954482479144) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503794375) (lf 9371756723147742019612) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 1130533258238197772) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 8560262118987189125158) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 9076870068527682142312) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 918844280247222339) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 7527082324569524437036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873069) (lf 1130531063107223622) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 109955994943504) (lf 1515577) (lf 1515577)) (node (lf 990910679371776148) (lf 8265105214304626065460) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17248952529) (lf 8560181037701221892104) (lf 17248952529) (lf 17248952529))) (node (node (lf 118757323341960) (lf 139651063988240) (lf 118757323341960) (lf 118757323341960)) (node (lf 8523341879) (lf 1135024762163740688) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 9372081006510169096264) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 8560226080294565445652) (lf 2056427) (lf 2056427))) (node (node (lf 57728185999399) (lf 1008913530458210348) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 7527172387765978988572) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 140754333843470) (lf 15906676933) (lf 15906676933)) (node (lf 3195149) (lf 9076770962947600744504) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548871) (lf 3244303) (lf 9003074058645175894072) (lf 548871)) (node (lf 57728185999369) (lf 1135014320024813612) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333810761) (lf 9371846795140289593372) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 1130512368053829652) (lf 1892455) (lf 1892455))) (node (node (lf 9740061023700435124228) (lf 3178821) (lf 9076897092324469669996) (lf 9740061023700435124228)) (node (lf 12282388627) (lf 1008916280780783688) (lf 12282388627) (lf 12282388627)) (node (lf 14027382927) (lf 8855256905078282829868) (lf 14027382927) (lf 14027382927)) (node (lf 139104396091597) (lf 140754334302278) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161207443) (lf 3375481) (lf 14161207443) (lf 14161207443)) (node (lf 4362543159) (lf 138546786926608) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 9372026952319524274228) (lf 1761367) (lf 1761367)) (node (lf 111830139851395719213236274) (lf 8707800026287440527368) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1286173) (lf 783715955829489692) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 1135039055815114768) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 8855446073854818779212) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050138345532) (lf 9076861015148939018260) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1089541) (lf 3522845) (lf 8560262135479863541828) (lf 1089541)) (node (lf 11068532865973856059404) (lf 864790088998453300) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035269) (lf 810742494416699432) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 1130494776941264932) (lf 16040911047) (lf 16040911047))) (node (node (lf 42332338626571) (lf 3457357) (lf 42332338626571) (lf 42332338626571)) (node (lf 134702591025331) (lf 1144026463994478659) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750395921) (lf 8855446056262632734764) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438291503) (lf 1130534363923857512) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537312389) (lf 3383707) (lf 10537312389) (lf 10537312389)) (node (lf 516139) (lf 900815587817930768) (lf 516139) (lf 516139)) (node (lf 135804116066455) (lf 8265060179407863906358) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 7674584201973245181964) (lf 16443547829) (lf 16443547829))) (node (node (lf 4362313745) (lf 963856087936163868) (lf 4362313745) (lf 4362313745)) (node (lf 565315) (lf 6641602571436743295004) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 1130481580922486792) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358953199) (lf 1153022670682914852) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11074117765) (lf 3375405) (lf 1153040265150922822) (lf 11074117765)) (node (lf 61026049777679) (lf 1008913531129298998) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 1080963973643681832) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 1130531060959739942) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 774704907278172292) (lf 3318163) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424767508503) (lf 1144037459110920259) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556937) (lf 9371810776238875213870) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 8559919828922833928200) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1252047979033059334) (lf 98966985670672) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 1548349) (lf 900819985864507408) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 9371846814931498893376) (lf 14564384969) (lf 14564384969)) (node (lf 1144050111280365750) (lf 7305793435686459179020) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88255274414891845003001860) (lf 100066497314856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490495621) (lf 8264925057125391384604) (lf 13490495621) (lf 13490495621)) (node (lf 1925351) (lf 140754333794312) (lf 1925351) (lf 1925351)) (node (lf 141303419248833) (lf 1153056755543883812) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4765048839) (lf 3473719) (lf 9003056061838852423768) (lf 4765048839)) (node (lf 12953444525) (lf 1008911876090257472) (lf 12953444525) (lf 12953444525)) (node (lf 112713566560397) (lf 1144026463994478632) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722712141) (lf 1130512371275055172) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9346855575561) (lf 3342697) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669479) (lf 918820090991050768) (lf 135802102669479) (lf 135802102669479)) (node (lf 14161584277) (lf 8855256909476329340980) (lf 14161584277) (lf 14161584277)) (node (lf 17248952559) (lf 1153012773199069192) (lf 17248952559) (lf 17248952559))) (node (node (lf 10134659209) (lf 123156241842192) (lf 10134659209) (lf 10134659209)) (node (lf 12685058205) (lf 1008916274136809488) (lf 12685058205) (lf 12685058205)) (node (lf 1810635) (lf 8265060189303468556360) (lf 1810635) (lf 1810635)) (node (lf 1693418338862825528) (lf 7674584203072756809742) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 88859811120682653817520134) (lf 139651063988264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 8264961085922410414108) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 1130538755796418572) (lf 7852630117) (lf 7852630117)) (node (lf 3449251) (lf 9076861025044543668262) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 1153056756886061112) (lf 1106053)) (node (lf 10920940896786378424328) (lf 864786796906020910) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 99135754527527676485877828) (lf 9298077833243826683932) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 1130533258775068692) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205152083120300038) (lf 3293509) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 31339638579221) (lf 1135017070347386952) (lf 31339638579221) (lf 31339638579221)) (node (lf 16040681615) (lf 7896071249239915102252) (lf 16040681615) (lf 16040681615)) (node (lf 130307497500845) (lf 1130534362313244752) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465157) (lf 3506553) (lf 29139004465157) (lf 29139004465157)) (node (lf 3825639465) (lf 819749693805658128) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 7896071254737473241142) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 8707836055084459556872) (lf 16577880275) (lf 16577880275))) (node (node (lf 121506572181645) (lf 819744752848519196) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325167) (lf 783712100156768284) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 9372026965513663807564) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131228) (lf 9076861016248450646038) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630585349) (lf 3260709) (lf 8707908145663846449220) (lf 4630585349)) (node (lf 130303739125925) (lf 1008905283517022260) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 900815587817930792) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 1130522264732368932) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 3211601) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025301) (lf 1008923977362178134) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843385361) (lf 8264952088618760306734) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735787) (lf 1130534364192292972) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220741) (lf 3506559) (lf 1220741) (lf 1220741)) (node (lf 94905178124558540946620442) (lf 1080959575597105168) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108004270018969750) (lf 8855401025763917086774) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 7986896983) (lf 9002749775282748817420) (lf 7986896983) (lf 7986896983))) (node (node (lf 158336117375004) (lf 1008913529384468508) (lf 158336117375004) (lf 158336117375004)) (node (lf 1614019) (lf 7527046286976412385308) (lf 1614019) (lf 1614019)) (node (lf 140752589652184) (lf 747672307484549128) (lf 140752589652184) (lf 140752589652184)) (node (lf 1153061709118619838) (lf 8560181053094384680996) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 13221798021) (lf 3506477) (lf 1153051260267364422) (lf 13221798021)) (node (lf 11142328850567594852366) (lf 1144021519950659638) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 1008911876090232872) (lf 1679437) (lf 1679437)) (node (lf 131957033582792) (lf 1130538757541249062) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 918828892453707908) (lf 3473761) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424633159703) (lf 1135039060579942512) (lf 65424633159703) (lf 65424633159703)) (node (lf 1080987069898653896) (lf 8265060175009817395246) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312605488510992464) (lf 7674584199774221926408) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1237127) (lf 107214597963792) (lf 1237127) (lf 1237127)) (node (lf 8389140541) (lf 1080963973643681808) (lf 8389140541) (lf 8389140541)) (node (lf 15101272265) (lf 9298077853035035983936) (lf 15101272265) (lf 15101272265)) (node (lf 9372058511608756486326) (lf 8560181039900245147660) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 810742502000967812) (lf 112155286634531) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412634141899923931268) (lf 6715425576528734748700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 1130494775330652172) (lf 1990891) (lf 1990891)) (node (lf 9482770506746634698944) (lf 8707691956389057855526) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13355786375) (lf 3309881) (lf 9076861052532334362712) (lf 13355786375)) (node (lf 12886327468) (lf 1135012670153392192) (lf 12886327468) (lf 12886327468)) (node (lf 130306960629957) (lf 1144031961552699432) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 1130533261996294212) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898505) (lf 3162479) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968320663) (lf 1134992876326060048) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443449541) (lf 8265006135112823734324) (lf 16443449541) (lf 16443449541)) (node (lf 16175177961) (lf 7674728314962298044424) (lf 16175177961) (lf 16175177961))) (node (node (lf 14563860617) (lf 131948912074768) (lf 14563860617) (lf 14563860617)) (node (lf 16980091037) (lf 963882476215304208) (lf 16980091037) (lf 16980091037)) (node (lf 2056395) (lf 8265105225299742343240) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 9076861011850404134926) (lf 2056315) (lf 2056315))) (node (node (lf 1035923583015338118) (lf 900827139401121836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852103) (lf 7379562406379015110684) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 1130511268139532302) (lf 7852564517) (lf 7852564517)) (node (lf 3383707) (lf 8560181064089500958776) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 8707755023276515573828) (lf 1597573)) (node (lf 7181033515) (lf 1008901984982138926) (lf 7181033515) (lf 7181033515)) (node (lf 110514274869385) (lf 9298122869240100470812) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 1130504671606538262) (lf 7986798663) (lf 7986798663))) (node (node (lf 109960357789828) (lf 3227975) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864341) (lf 1008918473160097859) (lf 64325255864341) (lf 64325255864341)) (node (lf 130855844003982) (lf 7527172396562072010796) (lf 130855844003982) (lf 130855844003982)) (node (lf 9298240007368015970476) (lf 1130531064315183192) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1243022085866012676) (lf 3375485) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12416639157) (lf 963864884028997648) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215052822) (lf 9371810780636921724982) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852679221) (lf 1153049057083326472) (lf 7852679221) (lf 7852679221))) (node (node (lf 120958896808076) (lf 864776894858919964) (lf 120958896808076) (lf 120958896808076)) (node (lf 1441187619047702584) (lf 900805692213231644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523620447) (lf 9298239994716249522262) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 8560036937906308562980) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 7969930297422576746566) (lf 2483200005)) (node (lf 12684992653) (lf 1080962874132160564) (lf 12684992653) (lf 12684992653)) (node (lf 128107668906121) (lf 900818886352863272) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274537) (lf 1130537657895387172) (lf 7047274537) (lf 7047274537))) (node (node (lf 81000834017453136398098436) (lf 3408215) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 9002857885867424759972) (lf 1144031966183538774) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716465226405969936) (lf 8855256906177794457646) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140203907735727) (lf 1130537662861443182) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12147990677) (lf 107212852920336) (lf 12147990677) (lf 12147990677)) (node (lf 2056381) (lf 864790088797028368) (lf 2056381) (lf 2056381)) (node (lf 6510288983) (lf 9371954895824997842998) (lf 6510288983) (lf 6510288983)) (node (lf 7986667575) (lf 7674593209172499939340) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351843) (lf 1134996726765027356) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 9297933718055750565916) (lf 1613893) (lf 1613893)) (node (lf 827459) (lf 1130512367248523272) (lf 827459) (lf 827459)) (node (lf 141304359002337) (lf 8781587017975575740452) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1543577607) (lf 3440943) (lf 1153040265822011472) (lf 1543577607)) (node (lf 11745419407) (lf 918839888039215168) (lf 11745419407) (lf 11745419407)) (node (lf 59928551661581) (lf 1008916274136809512) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 1130517868027969592) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961448974183116652550) (lf 3195235) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104703966975552176150) (lf 1144052852273938499) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1990867) (lf 9371909855430677545006) (lf 1990867) (lf 1990867)) (node (lf 1657386792527921232) (lf 8781388844198808289288) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14429642887) (lf 109955995164688) (lf 14429642887) (lf 14429642887)) (node (lf 4094009373) (lf 918839882200645648) (lf 4094009373) (lf 4094009373)) (node (lf 1007709) (lf 9298122889031309770816) (lf 1007709) (lf 1007709)) (node (lf 7986815065) (lf 1153035863212032012) (lf 7986815065) (lf 7986815065))) (node (node (lf 8412526040113556504708) (lf 123156241842216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 8264952078723155656732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 1130517865075179532) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 7674737338654227218470) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 9003074085033454960744) (lf 11208417415)) (node (lf 16107700398) (lf 1144019866924638272) (lf 16107700398) (lf 16107700398)) (node (lf 8117504253868195217548) (lf 1144052852273938472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016382146554406048989228) (lf 140754334285892) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5435957261) (lf 3342703) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 98959536488464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832672917) (lf 8265042163909842763828) (lf 14832672917) (lf 14832672917)) (node (lf 141303419314385) (lf 1153029265873731592) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14564139157) (lf 138551552344080) (lf 14564139157) (lf 14564139157)) (node (lf 4362592303) (lf 1144026463994478608) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 9371954905720602493000) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 8560036929110215540756) (lf 2072827) (lf 2072827))) (node (node (lf 22542605918217) (lf 963864884029186092) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 8855301932278463594524) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 1130533258372415502) (lf 15638241477) (lf 15638241477)) (node (lf 3260681) (lf 9076734934150581715000) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335435) (lf 3391773) (lf 7969930296323065118788) (lf 1335435)) (node (lf 1417261) (lf 1135002774548742190) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 9371954881531346681884) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 1130534358420930582) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3408201) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 1080976073842098252) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 9371864818334892130348) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929839) (lf 1130538760896692312) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220755) (lf 3473789) (lf 1220755) (lf 1220755)) (node (lf 516157) (lf 1144008871808172048) (lf 516157) (lf 516157)) (node (lf 119311441649815) (lf 8855337975369133785142) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549875) (lf 1153056753664835592) (lf 16980549875) (lf 16980549875))) (node (node (lf 1228942) (lf 918823944650850332) (lf 1228942) (lf 1228942)) (node (lf 12953559225) (lf 1080949679992406044) (lf 12953559225) (lf 12953559225)) (node (lf 6510321745) (lf 9372026976508780085344) (lf 6510321745) (lf 6510321745)) (node (lf 14093884496544902529086) (lf 1153012775078117412) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 1153035867104346182) (lf 10000343173)) (node (lf 130303739076749) (lf 900827140072210486) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 900819985864507432) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 1130511269750145062) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95118293049477) (lf 3539287) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424645268) (lf 1135030262339436640) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948557) (lf 7527136368864564609070) (lf 16174948557) (lf 16174948557)) (node (lf 16040911023) (lf 140754334679156) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832446984199) (lf 94562496643088) (lf 47832446984199) (lf 47832446984199)) (node (lf 1466539) (lf 1080962874132037648) (lf 1466539) (lf 1466539)) (node (lf 14564384969) (lf 7896107289032050409536) (lf 14564384969) (lf 14564384969)) (node (lf 69826975031351) (lf 8560117989505461846028) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 1144000075715338268) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 7084333436405832597532) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925349) (lf 1130533257969762312) (lf 1925349) (lf 1925349)) (node (lf 141304358772929) (lf 8560262117887677497380) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617368583) (lf 3473717) (lf 1153051260938453072) (lf 2617368583)) (node (lf 16040452239) (lf 963875879145463872) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114947084) (lf 963882476215304232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 1130534360702631992) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3178857) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669491) (lf 810733698323546128) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564352197) (lf 9298239972726016966702) (lf 14564352197) (lf 14564352197)) (node (lf 141303419363561) (lf 7969741112153366380552) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282159239) (lf 112163272884240) (lf 12282159239) (lf 12282159239)) (node (lf 12953559213) (lf 1135012667535654928) (lf 12953559213) (lf 12953559213)) (node (lf 680011) (lf 9371954901322555981888) (lf 680011) (lf 680011)) (node (lf 7852597305) (lf 9076861010750892507148) (lf 7852597305) (lf 7852597305))) (node (node (lf 56628540203047) (lf 138549404860456) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503909063) (lf 7084369465202851627036) (lf 15503909063) (lf 15503909063)) (node (lf 7315726437) (lf 1130534357749841932) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 8707836071577133973542) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3440961) (lf 9076897090125446414440) (lf 1122313)) (node (lf 7717953587) (lf 918844288233209928) (lf 7717953587) (lf 7717953587)) (node (lf 14027415751) (lf 8264952087519248678956) (lf 14027415751) (lf 14027415751)) (node (lf 139104127639757) (lf 1130533262130511942) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 112155286634512) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269854691476) (lf 9298122882434240004148) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 9445818464107210014928) (lf 8707754990291166740488) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118759605059732) (lf 89620666974236) (lf 118759605059732) (lf 118759605059732)) (node (lf 8523341871) (lf 1144031961552699408) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 8265105227498765598796) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 8707800032884510294036) (lf 2072701) (lf 2072701))) (node (node (lf 57727112241161) (lf 1080958476085649452) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 7896107269240841109532) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 1130493676355878932) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 8781695115361749106744) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p36878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x231c3fc42f98c5601bc1f142f785ee0ce417c5205807a471a901c5f50c9945660d89158a3f306cc8fc520181a620e48ffc905100d47f628f83e2a3f706cc0fd81e5232602328fcc60f00c6079a8fbc83b23eb23cc40d42bf82720aee15f8333057543ee03d90faa3e704ac2c684fea3e313142d847ab8d6a1eaa882c38f220947be21385f70c8d32066408cf306b231ea640c34f06920d2c64051ed836e011c0e751eb888a12528f4c5810d3715242d646978d3616fc34b51e78ee215ec05785550ce6479611391e3923e213647f884c90a3221442851e191be244c44991a4a3bf084c12751dd8c0a075a8edc58d0325139e27385709233093c48c891b10a9476604d80c6a3af1c2439451d58e12180439451d38662068a8e8c0dd0049435e86b8344a39f16f48e6c5bf0d85472e1c181a2a153093c3b990a8a39321e447347d78fae237a7ebc60d0c1e3f5a0e2c1b1006608840e251c78136032a8dac7790eee1f323a6c09b03451d263a485c90e99432e86585708247048c8da41f38c5a07ca8e2c5ad2387159c24951c18b0216b28dfc101034146f62c385ac90ef24c4197888510ed46ee16a91b9925621964868864a36f18943d38746a36b16340ca5107871a441a8d9c7470e8a0bbc29551b185d214aa8d7c09b0191086e0dd821b0049462e02d918aa35b0b140f351ab8fe21f5e3eb91a9912646828d3c01b0bb5469630d91a0a34705c40d051a187520f523d4c0f30115097612e87a90d8541c6838875f0eba3ff2838d00b0ec641c28cfc25f04ed46761d4806707ad466e07c80f31ea53fe63aa87531ff146660dc86290bb5465e0d982cf010e46560f39193a1561fc28c8c7790ae1463e3f887d711260f528c6c9150fe5461e85588dea2ff45fc8c3808aa3170ea41ea808b2313224c8c3c9130fe1461674887511d25460e20583f11b6d384673082931c2146062ed877b0e1e15c28bfc3a9036620d444981e70e6e0f5a8becafd172e06a462b517b8c3a19228bcc1b121e207228bbc5490fa545d61bb8396a2e71cdc485c91d0ed21f9e3f3890aa2e315dc3c0516f874e0ef28b6c82b22d7244c4495169858a30fa8b3c1b103891e0e3b88782a2cb062456c44e189c215c23c0c7710f01458e3b883550f051c2e3bd870aa2c30e9c2f183fd0779457e2228476a2bb08b41a2515b89ca15c2385c70b0ae1456614985e5006e071a8abc7250f25033e1c887b0819b033400880cea2ab0e2485751538b120f0c23b47958e461c7c2ed455586b219cc3c344638ef20e143df87af0c4a0d8c2c287950cb2452a22ec45d0aaa118a84fc57b0cda427a8a8c7790f7e453e1c287b0a29b163c3ca514b8eee1e4c3ca87090bf6176a8a4c1b70082180c15681d48fb7121c29547d9801a1f6c3ec5147a13223228a2c38f0f65450e0dc82e503e145062f281c48fcb0ec43f24815906204443f0c7e1102944fe26a852ca27b1bec20d864ea27714741f1513989ca13d42b851378372188c0f7513585de20ca899c6f9226317d4324512f8c5644b638482e90e953fde14082f29fe344b47f88ff30eae3fda896d12d20a21d6c82d512d8ec61d6482a47b38ef21eca436c8f310d944ae26a8570a25316242b85127922a2042477c91311dd449623f85250ae1448e41688e0a243181402783cea23f231c447511d8df609da416c915105920ce384874a8fcb147c20c83e284ab1f94419425384aa094c1a2511b815a02bc5da51198ef207cc314862d0f65445e31681f0a22b06e40f944c7898e16b2412c5871049444e1b59090a22304d4887c1230049443608f812f0049442e2e78728a123163484851098b1213f2883c0e5034544163bc86c10f61440e0dc862f03e51ffe48287fea2032234409c8f3102523ae48288eaa1ff1ddc3ca50fd922a222287dc62f03e143e64758905111522d649388b49093246c42450f7a136232a45ec8d3117943d63f388b8a1e722f44698868a1e3223c4638830818b164406250ef8b76425e84b8886a1d7164c87547ad8ef21eb2876c889122a2382875c36f032d43a638c83550f09438e87186d2a1cf2174486891c924b17d439485c90c8d19462de87468c9f193c2de86508fdf249431e87ef11f21b52872c6d521c7249449388f891fb430c337891f0da61fa63f488fca1870d5c86150e1a132245a86fc9292136433e1a990cea1bb1ccc39a90af02a6346a86dc0c1032d43660dd81bd0689435e0828024a1ab1ddc1b686910f2d434e31e86d4a1671dc485942a582fa0a940c050d18fde218416a50cf8ee215fc38c8784a16b0dd485a481f9236207a866d0bb072d432e08381a090b7246c42d50c987660ed42b850c78186072c120509da13a1b5a862c66f044d430e2bf866f0f0d43061a7834d180942fe10c8365068942f63b8830d0e320e5c3c190bba13621f285cc3670252065285bc24f06560b5285ac27d05a942ce2bf8784a16304c40c150af82a20682856c82b2157244c41a488392620e5c3f6c7ed110523563eb88d50b7542a63d190a7925a216647f8858a14b093c47c8853924e214a851c1010049428626a84fea13f1b4c3c3909d91f6426e48d8918a133249c49250979226235284ac925124e21ea062c0c5104b0dac0cb47eb8fd62092849c36f0b2642460958194a11f173c2e381a102a605443a54447888e11d2846c44b0925) (ReplayFast.packedGroup 6 0x15c94252678c2e49a2926d24d0be649ac3109266a4d7493493b8fbb1f5a016c30b92890c463e4c0fd8fa10dde49ac946cfb123c2226c44988c7122620f43f8928d246a0c74044802b02623dca946c1b3058207a4121923504e208ec9078088a517245446b85baa2ef1e2c8bb52898be6499a93bc5f30c3e496e3778648a49b493431092771f62496c7dd927d0c9217d43a98fb8a4b74a1c7d4802f24b63e4c02c9281a502494a92dc6210372496c0f852878c421054930525b85de3e3402b925b0bee17d47d48fb9250b00bc90f9281a31a022292dd25b1f7949de926841f24e749f4327524d9f5a3ed41ea8fa124e63e4c926861d0c3e3edc32a9276a4f713bc7dc52779f76186c0d9805b075249ac7d891e1112a224c48a891311ae1fc42dd80890e0600bc0158fb91f5213e47b9526b80b6491c93b524d9f6a49ec7d8805b250249cc7c9861b250606cc02d83a9249a02240158f7324d60f5c44a889b122a231c46b88f524ea1d1c354802f0c9217dc7d446a98f321b143718fb70caa1aa2926c3a90fe61fec48a887911ae227493a924d07ad4a0e160805b24d23e3417492819f76478444989130fe202240178fa90bee49fe324927d8df23ef2934c05b0752142c93483d6a4f7491c9398f9300b649f42fb8fa924fe49ea93ed2731f26016c93e927f9112245493c527d8c9a10ac7d4924724f70ea41df5279912a469293bd237011149d62e087010c9249162dd86e3248949ce02d83a90372188c8a181f11f1a0b041738fbb2416143c934c8931132244c47987f110360224002814487ab3eb402d83a903f63e4c0dc862303de46a412b82431f6e3d9c30983d51126225c48989050fe2201c06b8003011118467d9861124d21bbc31085f30c9149c60d98059235b18648d640918eb63eea047c08f00020242937c4150c8d49b617381f0a4d7142c0b48f8ca4d33ecc3088fad0be649a47c9926b248e492430f9266a4d7186c8c552698be6188c933c64924cb1bac7de521d8e960bbc7c646119f6648743088f9300b2023c931c7f3122a2224931841524a63ea2931c62124a63ea4930c5f70c99494e1d3925ca497119c2b846119f6a18447d886210372494c7d081f105ce3eec3a9924aa4a7494c7da518da31a222292fc02f243d497601783bea4a718447d8876124973ef47dc85f524b5184631083b1083e0f8c28f851d1f1a3eec02b808f0ff61fe443c88c711ee20f43088f930366186416781e68c2318841d8841f07c614747dd81b903de193c12186c50d723edc32a86110d5948767d98fad243a3ecc02d924701161fe4463883d24a60b0492b8f930c461fec43c889d0752492c7c6920b1f7649743098fb71f7a1e9c36f86490b820f4c2838744a4bb491c8c5524b80b6491c04587f9118e20f492982c124ae3e4c9258fbb0c2e462a92dc6230df2192292bc1b30c36079a929c05b248e022c3fd8879113a494c92b52598c46450a92bd1a51f2549563d38fbca4a7188c928c1b903e1492e31181b905de07c2923c02f00563dcc2788fa8a32b06cc1619195011d48767d6805b1f6248747d0924b1f2606e431181f105ce491a925d24b1f59487602d83a90eb61d840478fbd1f763ee43fd87f90c3e1c2443c88c7113a20f49278f9324a20bbc90e8f8ca4a30ea43a591b70a0e3edc30983d6a49f0ea40d9861b03ce0f5c160924d8a0e1d2a925c05b248149267d68fb100b6491e7dd91e11126244c3f8808ea48b19547db5241811e48de3fd922990f222748d2521d8a160f4a8f0c3a90c2e14241eb51a984b244da7ebd1e11fae46a4767806f1f5a0fd490e51a981da0fe47b380751f593f5e8f0805323523b3c037806b00da01a47d68f8d1f263f5c7b39237248248767d884ef1f721d7c0bc8fa0a3533ed402980ed1ece01cc03a80711f263f5c7d68f8d03fe46a448988df0c861b143638fb71f7a4874914524387220682920c1b30752142c1eb889b118e20f447281e50c86091c3628fb724523ef2915c91324131fc404651e19f6a014c7d491e11d9e00bc20280ed1ece01cc03a80711f263f5c7d68f8d03fe4824915523f83fe183c0468fbd0ff61fe443c88c711ce20f432186c50d8e48a47db523d846e08ac1a2523b90663ee28fbd0fd112947867d4805300de01ac0368fd71f1a3e4c8f0800500723dcc8fb923982e63e8290ed21d107d47de0d982c303fa05048fb81e6a3c33ea40378fad07d601b47c9806b1f1a3f5c7da805323c248de0fe922f1f4148d61d18fbca4671d243a5862522a148c6463883ca45f05e40b98fb11ee648b628580ff028547861f591e1245706cc1f583a70c861b143638fb71f7a48a441b883f122a21e446b8889113a0ef41eb920b0cce141c7dd85bb0c4a1e9c3808744a45306cc0f3921303ca0b047dd82430c4a1e9c8db92278b9e1b0a912c23b0196113c2398fa9005e0ef2911c00f0032177c7da85e304763ea423980ca833745ac46f418d80563dcc080802f1f520ebc90780271c5a03b47b3809b004a06f40dd818d03360d120c6c237031a4762910c1b30c1e16ea90fc3a70bda0efa90ec879113a468290dc541227d486638486010bb5485e00480d4a42b482c906d20d0289484e16791f8a4231d8c3ae8fa1055e3ee2907c02d00523c9a0a1c3a907ae050c906d1f51131482e30b850f07ad4826472808d240f)) (q (ReplayFast.packedGroup 6 0x201440b920f00e63d9c02982c1242e0502907c1ed048603628d6c383033945de0c08fa100a6491c8bb8f9303f602348c98504a2ef01cc8bb517f8bee17d47d492691f71450e0fd861b23291416161925682274404069408380ce044c92b400b81063b3c7d98505001544ce0dc90fa8a0b108c93945018a0215942824113a45220fa005cfb301063b3c3548fad001610dc0b680831d9e3eb47c691331f5a3ec47c6850b00ca3ecc0418ecf07523e4c0dc862303e205cc16082e71ee63eec07f921481a700d407f81890225002603083a90a160f5c0a188970012241440380d28017002c0b68f8c8017002c7c991338c36019c91750ef922a2044089400b8c9e0ea40dc8623228607c432692031f1a0b0417385dd0be63ee40328fbb1f6a1c0c30b850f2416225444c891511e6235c40d81450016491286bc0d723fe225a354cfa10d5249ca47ac3610321223e444891500ce49e2354c4371f621d6c3b08fbb1f7a3ee430f913285c7184c17142af885e4982048c913102d020e7d980830121051e24685708107020c0a386210bba0aba2f3c2c303cd11ce1d7804908e510ee27884f3249a3ea20a3cfad00b6020c03f8e2d0d52492c7c981fb1f4203b40798f671e4e026c44785e71f76051c8778f8d0b9617347de86f90746193c13b827921ae10ea2f3cfb11f5a016c2ee85b500fe38b430f92770c9a19247da843b0df21b8c2f38fb90e1213e47b9922d1f1a0ba40678746911f07ec7d08fad00b6223c47a50ef8bba49fa447c5dd111d42fe12186ac911f187c93b864d1f6a10ac2f48fa88d533eb402d80830b6a1aa4002924724d63ec2354c05b011a1aa43fd917f1f251aa602d925a88e3111424b42a5836646b2041c08308e1063632a867681070634041924b1f2606cc0fd8fa10d5218849438fa9054a3eec30c80ed1ece223c91a9288911f3eec12f8fb724fe0e9c2fa85f31f723ed4381921f0caa43ba171c6e31f6d0a960c686a9250e3ea49258f9303f63e84040807f24ee3ed4929888f118e236c41e82a522ed0b7e16f82e324790a9691a913b250e3ea41d3862103664a24121825b04be3edc30a927503d20b0418e874b241e149c15246a9831a492c7c981fb1f42020403f8e2d1f5a03b47b3809b0d523eec0a38f8d217e3ef437c83a30c9e4a0c13c82770876172c2e690d7846e08ac12d804921ad4a2693e8276a17f3eb447acfbb028e05c47c6414787520b3c287920b113223cc40d81468d53026c7d681fb1f4201fc716861f24ee3ed485f8fb10d520ba494186f90dc623d41cf839904d609b486c80cf211a1d1c10e92858e220d1247ac1fb1f420ba430f8e2d11ea096c942920ea507192432785f70875483e716923d251123d613b81530df21b8c06787488d53187c30d83a903663e34907850b07ae225444d8915118e235c44488f524ea494c3a38fa90d5217dc32450bf83f63e840b881fb1f423e3490790bf0732068285fc61b03f63e84716831d02ee3dcc07f928304b642fc944d27d04f14a1638887b10e8d42fe30f8269217e193c38885470e954a0e13b86f90dc6050c06792638a0e1d22907c2e3034106360c6805900aa498c7c9418d831a11c60798f26831b06347d68471241d499631083b124c911c61d88e2d004e00bc0158fa91ee617dc20a83cf08cf11c423384e6a4cb107c8fe52639ece148e12b9136831b016c2918fbb24963e4c9318f8d031a016c925925b1f25498e1d482cf2416495c918d2311135492e89b825722ef03b47b3447388e60f3a291d1771f2601649328fad0a46483e931808c8a470ec430f8e2d004e00bc9078fa90bee10541f183cf0a4611c4925526f8bee49ba932d1771f26016430d92651f6248dc046800524d706347c6850b028549968bb8f9300b2491c92dd237011948ae9158892a2ef187c0dc91771f5a07c494382ef1f523e341d3802f00ae493e04687f3122a222492e513b8762187c20f913aa2ef06e430f805b03e20b041778f8d249e023400292471f62142c0a2881b11e622648bb524f80b61fec8bfc879113a45de8d486119f6e16e630991a081233ecc30885dd01221884157d28724b61922048c2af1f7645fc0488f9303f63e8402c85b51f5a16e4377928d03f63e842dc86ef0c9e10ac7d485ed1f723ef41d191768b733eec02c85b90b6a3ed42f385e91f723ea42778fb123c2226c44988c7122620f43f8924f0b6f49f42db524f9f7601641678f8d011200ac0b48f728b6f07a41218fbd07ab0e8c13b42afa2fe02447c981fb1f4201642ee85b70b6a38b430f92770c9219347da86f90dc6179c2f48fb91f521c2421584151f623eb494188330e8e141c8a783d7063a224c15789131ee61fc40158088812345fc2ee81b90c4607c4324864d0582493c7dd80911f42450c7c683d524b73ea42f492651f690f5621584151f62499c7d6409181223ec420f83d4a49f188c0dc917f03e249dc1738fb51f4217a41ea92871f5149362f68fb8a43b016c8f0517fa43a18848bf85dd24b549263c5872922ee0a2c1c98312a43b3eb402d808f0b6a46aa8bfcfb50bd23ea494385b51f5a016c90e86230c3e3e4c7dd9249248e45fa90ec05b1f6a17a47d485e71f7213bc7d8808f0ff621e444e91e11f761c242db85b50ff61fe443c88c7113a20f41eb924f0a0e142c90e8f928c233ecc9268610a4d3) (q (ReplayFast.packedGroup 6 0x14c02c80571f263e3431791fc80fb3b3c00481f3080a3ea42068fb109e23b3c00481f3080a3ea41d7840d1f620fe47d683e500fa147c03c83e30c56079a03ececf1ee600ac333800903e610147d483af081a3ec41fc8fad1f1a03fc03e85070a3a146c7dd83bd028a206c479883b0fee47e40438f93037201ec31790fb03de0b7412b825902123d9c24b80e7089a3c9c024802480fb3b3c0f98009080a3ea42068fb107f23eb41f286390c6a01f40f3d1e11f7501f61d780090c560f8c03a807b1ece3e4c03e883512261fc40438fd701ce17f42398f2680fb06cc0f381e50582091c03e466783e63b3c00484051f52103491641f39d9e199c7c980590cce3e4c3fc869f03e63ec4767850700121d5c3ae8fbb1f723ef429387091f1a20447b9921109f23ea42f1802f247e3ed42fd878b0e51199e3fc866703e649a47d848118e120024015921524d603fc3f987fb0582245443c91b7111220444738fb70c12493c7d4886f1f6a177c363864290df1e2c8ea828b022d1fe634f850703e63ec476780091f5a0ea4306805b07ae22544498915122622243f8875d1f7248547b9800909f221bc7d4469f8cce07cc7d88ecf00121d5c3ae8fbb1f721a7c7c9860f00b21fe47c682e9106618ac7d683a902d23dcc8c792148ff300243ab8fbb0eba3ee434f8f9300b21fe490a808d1ee600bc27c8fa88ff3002434f8f930c1e1fec3fc8879118e227441e91f9058220cc3158fad11af0ea4932469f8c5a0b9c419466783e610ee9308fb0877b0b0416791331f2507ce2a0843b1d9e07cc92583bc8ca706cc12381e4877b491c21d869f1f1a07cc76780090fe61fec3fc925d122a21e44638f9311ae2224473883d0366183c0f382c102d23dcc01592211f76002439887511f7a3ee41de84ef1f510ef600483a70bc60ef42dd8643089e194c36286671f6a17ec9065221801218ac86b883308263ee47d485e10e030e9c1df469fa48e10ec1d880090fe61fec3fc891510f2231c46b88e7107a49747c981b30c1e484c0f291f91f760b0431588330e921d2c7dc87010bc2190c92a8fb7048e1a7c7b3922100ea0e9c92683e2a4bb1fcc48a888908760ec4767800900f618bc1f184131f520e9c437c5e324b907ce0048fa1246e3b3c437805900ae01547c98f8d1ece095c0f9486f90de491e9238ece90df3b3c004886f00b2015c02a8f931f1a3d9c12b81f3246d21be21d80090ff2231c41e886f246e18ac004923b24e60b041778fb71f261824924c1b303cd21be21d886f1f19179e0d9860f0bcd21be3fc88c710de20f43fd887911ce0ec4004875f0eb23ee47dd8fbd0c561c2491d927305823edc8fc86091f2601ec1f184131f52178c32186c50d8e3ed42fd9248a4f307ac3148257093149de0bb8f72a4eb09640f9443b88763eb2939c0090ebe3ee47de87090f4f1e9c3a25247a48e0232912c0e7011507ce03b81b905de07ca21dcecf00b649cc046802b08763dca308c2590c21488e76780090032488c9128fd6a47700243af923aa4e73b3c02d87fb10f22274004926d8c1a4682933d267001149869308008a4d7015c90a85b7228549160dc9244a4d300240dc90fb05ce499e3ab8fba81bf037c01252658a160f5a930c7631f4148b67d8922d1f41492e02c924b03723e4a927c3a70bc60efa461c5111173158c45c890d118549362098fa8a497016402b8f931f1a491617290faa4830114012409d813a15c291bc7591f7548d603881a2a45b0024914c75f24f5485e316926c8cb7196c2b8521580560232906c78b0d2547263fd91c90c85478627787511f7146363609144887700241fc83a909e210ec7d4802f249d45fe8c6808ca28703fc0a250ef80f24992271c4e30ae1139e27b84e6a1af0ec403c852707c5425e371864a9f6705e47d84e2d888a15c2438c0d7100b244c40240099f6600241f292728d53249c438832e8b6f206c47987f688fb162423e400b89b20422004cfb30016002403a8f6700de3b3c03c8f8d0c4249fc076917e85bf188493740098016014c7d98fad0d520024035806d1f1a3e4c30d922e80133ecc004800a82af03b404441558e121d12004cfad1d9e1aa4029800900e205c40ab815502d23d9c7d88f7301da00ac04487fb10f222748f085b91f7601f67db92550e9100267d680091f26186c0d98ecf0d520ea4029800f1f1a01f416f8fb10a160f5c44d88c7107a38b47dd82cf0b6d38b630f927d25050b7e7c683a9248e05dc7b980ff246e02240798f2705be3eec287920b059e483216fc1771ee603fc30d81b307520b7c2a0861f10661d2c7dc85c10c9a192421586ef1f523ed42f69275212e0efa16fcf730c3606cc71682c106320b7c8ec826f030e090c0f490ef106d00263548053003601dc039800885c7435c2dc40099ece3e343118ecf1f5a450c94180ed1f1a3b3c7b391431f62188c90a82c103da090c1718008a42b3e349338fbb05ce07b41c6819c87a700ac1e98088a287188c92380ed01121fec1e988790a0e143c44e8fbb0b720b9c7db874b0e9207b42e086b70c911aa63549142a2ef16d48d043d38ff621e444e83a907a5450e7d68053228601dc0388f931f423b3c0fd8f6701da49028a1cecf1f5a3e348bb9142a41f143c1639214a2873eb40c080531f423b3c7c691431f2601cc7b386230036491c04487f11226) (ReplayFast.packedGroup 6 0x45827ddcfbb11253fe62fe83ce870f0e1c1794fd7889a00927dec58703253eee44e880703c93ee636f864e9f6f09647dac62903dd3ece2fa85009f6300e43804fad8722068a7d4c62f07c53e8631083e29f2743740d04f8d8c5a46ca7b9c057232d050e03281429ecf01648fd492783f6465248dc771213d23f63b888fc922b0d648f3491383724462486c3592189044e1d78112920b01cc04b49038c3a425a47fc3af243123761d4920a8a0b019c28248db8ea23fe212ec6e704b923660d891408aab1dc42aa48d38eee455a231c46322a123462c890da8f131dc43c441c9836207220e1c1b10385071e0d881c6831706140c543b9874e0ee21ddc3a707750f061d383c0918f0bfc85a41e9836607a20f0c1b303c10f5e1d483d683cb06cc0f241e38366078a3cfc7730f3d1e963b987a48f431dcc3d0479d8ee61e72462c771218522163b890e88f0b1dc43c243d987520f623c3c7710f0d1e8e3b987a29037100440d486b910a21aa413c885104d2036442880c8ac7234c2b148a991a6234243cc8d311511f8e43c87e2900721e440147fb90f21fea3efc8c70fbd226e463889a914f23fc45348a191fe2282422c8ff1089202e47f880a90bb243442e4843921a210a383c91b0e0d21ce48d88728fbb246c3ee48a592362292430c92710c122c648288b08ffb24543fe47d592261f52383c9030e0d16ee46e85ba9183236c2dd487591b216ea2b1c8c50ac521ce4608562865f21d419747dd90e60cba006c7dd00191f563ea800c8fbf1f7c00647e38fc600322dcc0610b713c9e29e91c09d9f019c92b48f387ee4872473c1b723b907162f581c48f571de43d5489380ce4692444c777229921be1019158906b1de48a747e580f21f9210ec1bb04391ebe3bc87ae8f631de43d841ef837207ba0f6c1b903d9075e0db81d683ab06dc0ea41d1836e07420e9c1b703a507ae0dc81ea8cc31df433047938eee1e4a3c8c7770f211e3e3bb878e87c70ec41f14289837a0a220e7c1b7039d1e5e3bb879690230d6c85943cf875e0f3a1dfc077077d1f5e31590d68d3f01dc92c452380e6148a067c779019d18d603d91028a4f0ebc89041f18b1e4352089c46b079d01f60a48024801300247d681f100ce3e4c089807d02da1a7c7d0400980fa044c408811300121d8c3ab875d1f423eec7dc8527225d044e0898fa100fa3e3400487d700ca18d47d6481780da06e412b81ee8faf07c403e81131f42002431ac635106a3ec231ad261022701f47d9807d0226079c93341139f1a3e4c31a800900c607c403e8113082e3ea41f281731ee603fc40d88871226205c1ed87d700c605023ebc7d71f62018c0f882c1059e3eec315800910661d747dc41138fae3ec403e81731ee6044c03181f100de025a089c07d008600f44378fa902263c9a437c07d0012009c0218fa9107f1004927463580123e8431a8f8d1f263e84004806303e201f441ac2f9246d206e01c924e85f310841d8851d05f120460b78fb090131964349469f80121d8c34f8fb083e301f400481f110123ec43b1923883cf01b40f3480983e205d403e480790f220fa34fc7591f7618b429082ef2475179e0fe85e681ab026406a41f180123eb4306807d03e21a7c1fa816d245e3e323fcc44508f11a7e34f81f08faf05e403e41f383e646823d3c6250f4d1a7e7d9807c8ccf461c321443b8c1a1f5a0f8c1f1087518d63b18fb08c23189432c85da83e33e840048fad03e20fac9148fa883e301f40f8816f1f1916de1d08344877f06e4177911683e33e847b98fad00fa03fc2db8fbb077e3e4c03681f0877f00240fe83be83e33eb431681f08b6f0ea490741f1837207c40f782c10c2207ce0f988988337066c32143bf80120ea42f3875f106e3ee448a84ef11123ea42f18039077d07ce479881b028101f60048ecf00fa081c7d081f300b6492c7d641f380fa3b3c00482071f4207fc7c981f300f6079c7dd863500123b3c03e82071f4205dc0048ecf00fa07fc7c981b903e601ec31781ef04ae3d9c12c8243040e3e8487d82dd058249147c683b11ee603fc2db83e5080a02141f18fa90a0e146c0a284970212206c22688f3004a202402480d701323c9a2dbcecf001201f41038fa103fe3e4c0f992451f1a06e403d862f03de095c7b390fb058203fc01580ed028216dc04443bd8486035a0f9c0091d9e3eb41fc807d03fe3e4c0dc82071f4207cc172807703d6184444b8905100e0024767807d03fe3e4c03b81b9040e3e8417281eb04ae3d9c12180ed01b107ce0048ecf1f5a0fe430683a900fa07fc7c98f8d077a01cc7b381f31f62142c1eb8893122603b43f88143000a02220f9cecf001201f41038fa103e63e321decf8d00123b3c03e81ff1f26081c7d081e71f760ef431ac7571f6111ce222849287a706e40f881ef05ba094a1dececf001201f41038fa103e749dc0048ecf1f5a01f40ff8f93005607cc0398f6707a60ef47dd43d380123b3c03e81ff1f2601cc7b3800f07f20ea4905850f112a0f4c48a80e71112488c79343bd80123b3c1fc807d03fe3e4c0dc82071f420b9c31681ed0c22224c48987f102ad07ce76780ff00123eb41fc83a900fa07fc7c981b9040e3e840f38fbb2416143c44c88f310360514160927903e1079e0dc921680fb3b3c00481f307ca10141fc840d1f523eb47d883af00fa)))) (q (q (ReplayFast.packedGroup 6 0x179e1f285e720f21f8688190888bcf0ff481984ef210e05e43af9008878b13c481940d381a6059c7c742ed80de108c04b40d3814e02a609d819e814f01a40549033008648dc04b9079085a41bc9238069015240cc91b9079078a3d7c0218097082e4134214905d085a41bc0538f8f0a5e142c08580f70b4206245bc8fbd15d1029e0858069014e02a4819923720f20f147af8043012e10a482e842d20de05b4804881501ee16840c48fc50c0a074c118819123822baa054c0a907ca0bb4804880f1fce05cc0bc816d1f0e41bc7c785e7112a1f84446881301a63d7c1e290790846413430d88d68fc30bb480481731f0e05e4837803901520f9440d870120f217c43f08fc48bcf0bb4804816d1f1e05cc7c380a907ca43f489385e701a63d7a40bc88f0e01203e176900900d2095c0f582e505c20682176c0a907ca029c0348eb3102a3f1402087e120f20f1492681fd1ebe3f9c40b82570b7a18bc0f581d303aa4134140823104520d1417683811f1e09dc03284c32342469482e47e1808202a41f283b7086e108c21a85f920de413482e81d303aa08cc1458f5f08fa114c3f08f8702ce3e3c29780f70a162dba3f0c035242e1f8444640a9814e01a404b8027008200fc01e8fc51f0e3d7c2f880a9101e402440ac20303ea41e42918fe6901f05b47c780d322021c02054c069014e025c0208fc5101e41e42918fe703ea40240bc906f07f60fa4054480f84061004804817920dd02a692a905c814f01a405480a72066010c2168096814f02a40538027008200fc01e8fc51f0e3d7c2f8825582f205bc8048f8f0526062407f8815038d02a6034906f120a3e1c12a90790a463f9c91b90330072029c020803d1f8a3d7c2f880a920120a4c0e3882f0fc3204c0c48118815317c401c83a7036605b47c780ff00c6034c40787e110261f54418888d22ce02a41e040a780d2025c1f280a6a46f010c217809684ab41bc03483c51ebe4844804816d1f1e09548198043012e10a420b905d209a14bc07b850b160109564828f87078a3d7c018924d0802178c40d80a721aa224402086c504aa42247e29167074646de10f8278920b01a401f809707ca05cc0539009206610bc3b19078814f01a405390790a463f9c04b8423086a10dc826906f249646cc44385e71f0e059c7c7852f0a1648fc17e82f70586310a2f3c03907761c0422785f1240a08cc7e240a7874e0f142f18f5f006a48dc837817502f205bc7c390091f1e03fc4828fe705ee06cc03185e7106e43f43ec916f014e46dc88c4905a46e41bc1e28905247210cc82e524d8c0e183c40b8fe6a46f0f1491b924ba472417291bd237209a01a420e8096a46f1834925916b11ae3e3c0b69230a36f10cc210905d236e4132908c76320dd467e27790d78ebe421a1e2d0d7242241748cf809b007a01a404b83e5078a3f142f2923720660ebc216841720de4134306864311be45ac8d988d71fce3e3c0dc825702b607aa91bc3c51f8a01a401e809707ca435c908905d233e48dc9268fe70c0e205a1e2c069007a025c1f290d72422417404d82330196074c2de83c5102e40cc91b8fe6a1af026c01e90d71f8a08cc8f680cb018e4966094836724af16440ca50d780d2080c0fc90091fce05b412b90d6a42301a401e9211012d4956243904ca49b00ec2f2864311c243f4416916f22ce113c10f9204a42301a401e83e5083a10a4219904d206641bc92591b31fce205c12b85cb2421492e443881b248f3e1c3b1923f82e640228cfc6cb2106422412f91211fce467c0fe91dca33f01a4365908321121b1404d803d1d6648fc81983af233e0e741d081a121b201f291fc0690d96420c8908fe7092241341f892378c1e48dc1db8097248e48fc85a524791c2237c87e90ab23664134210906f10363e1c0b981672012200c7c7523f893a18cc36286cb210642248cf839d0342124491dc16f087148e624e83b71ebe11f422980f715fd48de020803f007a3f147c38f5f212e13b444886cb04aa420c844886f04be47768ee9008a4631d8c804522f83f207f47e29009245b4524914c75d210d488e1f28413083240cc82e86cb2169488630781ff03c9487643182d4a43301640ff921487371f4c3e4839b0f65485e01c83baa42307ac0dc809b02b6435a131c2630c5244527dac2631f69435e0f583890341056e0ad802489db435c84b44e389da138a0a0c0ff0281235e03288d6a26b18b489a50dba2421262456c03508a622b2457c84d065d22b625b88af115a43f48b590daa41f0a0415a520d8c5a07ba905c4f9056d47f62e3869281b3017406c51fb8e923cc225cc5a1097147e62289160a3ef1b8c8bd51e7848609ca8f0c38b068947761d186e704ed22ce1d182789007018c2f340b3896a02cc40188b283374684365819aa36f223c84b51b3a2d6224a8d2d1f7212f00d484b47a78e121e9a8cbc043232b17dc1e7518f8c3e19328c3c19d07120e340f5517786c206528acc039243d455e1418108a29f1b7c323514d80da025a0aac61f02a945069018502a25f13f42b58476a24301b47db511985862d1a88bc3cf0c0213fa881c6f90c9d43ee0378fa0a1d31124051400da3ea003286ec45322dd436e8bb916ea1af43b485a50d5a16a178c01c88e1218b43f438050c3916212e285ac5e30c8542ce31383e2a13f48c4767509788a6) (ReplayFast.packedGroup 6 0x10c43275189801a03cc78d4089801a3c6c04480f501ce41743fec4871edd02260068f1b00b21ff40444871a1de41ba3fec6210fe21fd440288b10ffa3dbc243905d08a612dc36286488ffb003478d80590132091c06b42e3801a3c6c29191371ede090c02a809901ce022443887f083e7009c007800d1e3607fc3048207040a3f9c8048fc5009e012c02390331f0e3d7c20287fd209a016c0f98f8f05ca07ac12182571ede026407382e283e7003478d805b01fe46247b7825703d60b040f947fd8bc6003478d8405245a3dbc02a80e72501096e86287f284a7420c0068f1b1d66094c7af825b0ffa3f1489e907903fe081c1fc8fe7201248e4826513d87ca003478d864f227a1bec82683f320b91ff60068f1b040a07dc83c8fe70c461ff490bd04d227b003478d9287227a40cc1ff905c8ffb003478d83f307da417481986fb23dd096e0068f1b00523acc90b904d04b63dbc02a80e701121fcc3f887fd100a48c483c81ff040e08147f390091f8a48e603d862f07a648de11882a9039d48c60068f1b01ce026402a92311f8a07dc7f3807b077a44da918c621001a3c6c01485f903a6087c05a844f245e40cc229905d08360512917c415079d096e0068f1b005248b483c825b20ba148c07a8fe703ee01640fd8fc5011240242fc87f303aa43f41569087250e487c819522d80ea003478d81ff1fce095c914c62f03dd485e0068f1b1d66461c82e91891ede096c83c81ff040e08147f390091f8a01cc12b81eb03de0b7417085bd234b07540e982a9233f08a41a2425b801a3c6c75985231fce07dc0fd8fc5201217e40ea81d3046208a4151834504b60e6488e51898052039c89f51878c26016c01480f522cb44048d044b9801a3c6c1f283f307da12e289fc055227d094e0068f1b04a63f140fb8fe7040a41e410090090d3e148c0cf4253801a3c6c8c3900904a63f9c0ff9164a30f003478d820722cb41e48a7c2331031094e759823d847a08cc0e991ed0b7a16fc15183d304a600640f6821d05c20d1289fc5b922034624044423d855208f2876d16f21da190a86dc0390526071a7d9c06305864922481c60303a9225e09890a0829b053408448198bf2074a40bd22920dd179e2f68039102d08f611e81ce8973417481985f702250956243905c828718748a740d3905e204c08b40b38be2459c878870080bb18140ea400d82863f9c036800d00ba036481985e720de10041f49079014f44f4826405d82863f9c03680a720ba095400681431fce01b420383fb20f248dc819400d82863f9c890908300da029c7b7800d209a01842dc8895112e43f48ff88b100ba3d7c04c80d320ba03ac06b8243226e07bc83c85bd0d96425c25b9033089e010c1e7842d016641ba069c1431fce01b405380d304ab41bc0b7918681a7050c7f3806d01b240cc0698f8700ba3d7c01880a71ede4484841800d209a16e444a90fd107e1c0483c85dd0c4610d40a2c6fb0c9503660218429012d01760538f6f02863f9c8909083001a41342dc889521fa01b40698f87007a025c02e8435086610a483c906f103640ca059c0f10971017600680a70286436c7f3400d82863f9c03680d31f0e029c7b7862f226607bc121800d1ebe00f404b84170842108c20e903320de41e482e881b110e20143b1900905ca3e3c07880d8801b050c7f39133058201b40698f87014e3dbc04c8031016610747d480970a0e010c020815920663f147c783a70362017407f800d028902ce053905d02863f9c03680b30b4241bc2108fa90a3e067a059c0d31f0e06240538f6f20ba03ac0a18fe700620264052806d0166114c81984171f52476c7938c00828709540698f87103241e40a1806b246e40cc01c8903086a108c82e904d1126225487e8701077617742f884531f8a3d7c02089058466074a481c14300d609540538f6f012e05b4020803d20123f147af81f501d22bf20a1c81920f2179c7c78143209a01bc3108423227e0f8a0a1c0d31f0e179c83780ff04aa186c28581429033179c837922f0bce41bc40c9230911b3d7c7c3819101d2459240cc0a71ede034c7c382550bce20647e2922d20dd2066307906f00be00dc2f2881910de2364804821f111a237c85581e50486091c139908311af1b9c844488d8c861b1440a82789033183c415882d215623840f2864304861b143b18277201220561d190888fb301040e745e7814e05bc0cf43d98e0240ca12ac5e71f8a095481985f107b205e480481f501a63e1c01c8293038e20ac04880a71ede017c0b78f8f02830b0c0a045e781a63e1c12a903300720e9c1f283d902f240240538f6f00be06cc020809702de01bc7c7904d01fe0b0c1f5814120f220642fc87d903a602641198f5e84ab0f942f3905d07b205e480481d901a63e1c0538f6f04aa3f14293846b02de3d7c7c782f723b60b0c074818915c109560698f8707ca179c82e83d902f240242779087008600dc2f781f5233e41e42fb825502263d7a1ecc3e520de0f6483c83f508024134819880f80de010c04b43d9a0de179c82e83e501a61bec1ec903307d241343108fb30c950f662f3905d0df60f940538f6f00be06cc0698f87008617dc91b81130c9601bc0358f5f0c0e41347c7809900620ea407f850b0fc622741ec45e787ca029c24e85e720de101c1fd9079206617dc8cb890308e1)) (q (ReplayFast.packedGroup 6 0x121c3fbd1a1209909560068f1b00ae08f40698f5f2106000c83c86090112179428d905d04aa41348d58089047a003478d80d31ebe015c014808c8a3700a430480f50d9647240454255801a3c6c0698f5f01e6003478d8057047a034c7af80290112022c3f88805090e03547b7423d84aa08f47c7425581a63d7c0019079001a3c6c205905d07f24134206906f2312420c3f2862f090e3f9c7b78059048e02649009238847b034c7af800d1e364624014808900ae021c0068f1b000641e42029033081a41bc1fc904d0816417475987f12156044411e84e908fe03f2088c00320f2420c0068f1b00f601d4088423d801a3c6c001907907f24134205905d07ca420c7d4848702233f9c91c8f6e81fb146c2b840d3800641e4044800d1e3603f41f2840b07f21034202905d209a41bc819846b23fe149c2ee85bd0c023f1427887e5210e00b47c38f8f053203fc06981c681fb003478d8817209a044402b80591f1e3f9c9229009001a3c6c08880551ede026c02c8fe70372015c7c78053000641e407e8fc50bca205c82683b12106182404482570c6a056c2438049008a41748198f870d9642d489190da8223000c83c80fd1f8a17949188817209a420c3048089001a3c6c04687f3240e43f441688e511b2071c321821f0d8a1b2c82e908911664024149841b0ec63e1c843906f09f2488c2d49033099e113c8b74107a106000c83c86090112003478d92212492090c181810184ea0e8c80440fda46202240068f1b01fa3dbc02a808d01fa08f47b740fd808e205c82683b1036e01d404d802501fa04047c392310112003478d8eb3090e123411991c723b2061c2c88475028e239c083828b1f1e015c046811110261fda0c7c4f9210d04060068f1b008e205c82683b1036e491c7b78075013600940808f8f00ae48c4044825501161fd44588103102e4134001907921063acc243814720ba063c36584b7089e46ba12ad21704a9491e0068f1b00aa48c4044823d248303b4045423d801a3c6c02a8047000641e484187f1215608f47f39239848e4882918c00d1e3600b40178fc5206618141199246a42f003407c8f1aa3ff1044089423d800641e4759823303a608f430190d72011205e841800d1e36016c00190790c1246848ff905d001a3c6c02d8089113a1fec046800320f2003478d802d005e00ac7e290331f0e1814089842509f2205a8ffc00d1e36016c841800320f202240cd91ff0bc617840159033210e13e47c351ff801a3c6c02d9083000641e430480890971066e304819aa36717c48b79167089e087c8e351658bee109c089c04902250f160068f1b08120ffc1e2906ea29f17e489bc2ab03a9106e14a841aa1bb17d43234815801a021c78d47e18be245ba129c6150052039c129441b8bde071a001c7e1226e3f1420d83e5001a3c6c0018f5f00522054044908301ea022c3f990fd21ba459481950dd8be2437289bc00d1e36000c7af913d226e18848a751378bf244dc82e86fb0c9644dc20dd05d227a003478d80031ebe106c8a7d04d01e6420c309800d1e36000c7af80290112462a89bd1372066003478d80031ebe022424e80f508a611f457f5137a27a17e40018f5f0112420c0068f1b226e453c82e80f515fa459620a904d227f184c89f514f8df6109c3255137a27a000c7af8089001a3c6c3038621209a44fc82e8427226d44fe01480f5231544de0068f1b01e62bf2898c6fb0c9d1ff6310864a87a70a0417a4237a1de060a053c7fd2099000e0068f1b0006009c016914f1f89000e00186fb102a0224841800d1e36029c7f3861522621fc404683e507a6413431084870c963dbc2fc82471f8a08dc0f25131a10618540018815011242ac8b581e5048e3dbc243904d07a64682053c0030df620540449083001a3c6c2918f6f1ece02343f8916b0b72029a7b3c3e50c9d20560068f1b00b201547f385231edd12e68d5808c846f003478d802d107a481c046808707a608dc82643d3801a3c6c25c83ed009240ca11bc00d1e36121c0768f6e81af090c7b34003a0ba0224841800d1e3608dc1e98fe70c46148c7b7805501de205404787f30fe243f48b588050b72413403d91370486035c0019131210e487c819841515f944c68b29130907317dc215864c902b003440a8f1a87a70224841800d1e36016430a83d31ede03bc12381e5107220f48ff920701ae000c04343d3a106185404483d2924f0b0c61f43d3801a3c6c07c83d3102b0fcc90b43d3927624e404d800d1e360164804892715fa023c7c787f100e246cc826841f030605249204237902a417489e9083001a3c6c7599231046608dc7e2802d24723f9c311852307a63dbc82680ef227d48e60068f1b20ba44f491882331f8a00b410f80892106016430a9239001a3c6c02c802d0fe61fc441690ab0386492414582c10639491e0068f1b004e00b40e98fc4a47f481c91cc0f9011548c613c91658df242221e9c07b07a50b8e2fb903284b7185402c80ef04a7091c045919303c907ce12d808c8113420c0068f1b1d66094c007802703e641e489e80891ebe012402390331f8a07dc10085f11fce4024311852307a63dbc1cf823700aa0b8c82e80ef25010b8e37d8278811307cc83c8027001e003478d82e31fce07dc7e2804f206646241718fe70bf202248268615001a3c6c02c9164a45b) (q (ReplayFast.packedGroup 6 0x34c80480891fce07ec01581b31ede015404387f103c23d7c04c823d1f8a1ea481983a70faa03fc7c78003102a16fc83c4815801a3c6c0fd802b0c1e101440a918b20991ea6302804f03a50b863af876310e108f63f9882d001a3c6c0158003052621bc0e390790be218748f7903283c31fcc416800d1e3600ac0f08fc5052621bc0e390790be2459481941e18fe6449c0068f1b0056011c0f0903308d6239c066828b030e04620f0c7f3105a43f40068f1b005607842ee85f905c2101483c41e1808e074a0e1c39d0689035606a8f87001a3c6c069900901123f9c0fd802b1ede015410f835f0f52021c3f9882d03863f14119888c81ab3e1c0068f1b01a640240448fe703f600ac7b7805503c216d411e905d01de021c3f987f1105a42ac0f28243100a09d410f80d503863f12402c8d7000503560068f1b1f0e00ac0448fe701a640240fd8f6f00aa03bc04387f1100a08cc06a8f5e83870a4c0e14871a312421a40ac0030c4e1f9490841e183c2417411ecf87107e003478d80d3201202247f381fb00563dbc40a87f1215609dc121823c902b003478d805501da205211ec0891fce003478d81fb1ede015400181e50c3608f241fc6e9000507867c3800d1e36034c80480891fce07ec0158f6f00aa000c0778087240e23940f086c50dc641e4307840b0c85078641f9079001a3c6c7c3802b01123f9c069900903f63dbc02a80ef010e1fc48558277048607940f082c31f1e422430d840910e24132844c0d3201202247f3800d1e3607ec7c3802b1ede015407780870fe21fcc41f9079000618748b590fd11264134380926f206520fe0068f1b1f0e00ac0448fe701a640240fd8f6f00aa03bc04387f121564884080c24304ed034e0068f1b1f0e00ac0448fe71ede0154080907903fe183c069906f081a48643f987f1240e43f485588e5107e4884819824321b6190c36283d5211109c63d48f6e81a7003478d8f6f01da040483c80891fce183c0068f1b03fe00ac7b7805501a6022c3f987f1224e42ac92482c104e203fc85950db8bba17942f08fc52246421a859d089074642cc145831ca167003478d802b022d09c67b7810120f2003478d802b00aa02247f381ff01a6022c3078271209a000c3f990fd1f1e01e428f90b3082647fa841d0f30a2904060448fe7001a3c6c40b8fc503ee00ac7b78055020244f40464f678dc24172080c0030dc63d9c00186e30fe643f40068f1b005604042ee85f707b1205e00187f78bf247da3d4c00d01da3c6a386c04b229d16fe2fc917a8b730d141dec70d05110b8e0068f1b00aa10541f287f685c30b8486d8fc485c3177430283d881a7003478d83f901a64132159c04b0c060acc0ea42dd916e1442138c02b2315034e001800d01a63c6a088c21d068902260018629001a3c6c7598259011207bc0f68019001e04443719079040e08148048fc505c20b7491b83450452197c10e41118006096431481ed001a3c6c08885bf0d860e2c3d7827120f217e47e2820123b909c600182590c5207bc00781ed001a3c6c7598207040a40247e282dd074648dc8cf82708223000c12c862903de003c0f6800d1e363acc0809079040e08148048fc505c20b748d24101a2f6000a044c00304b218a47b7808920f246a4371807b03da413412a81110fe620b48bd80030dc6003478d85dd0b7e17e42fa86c31f8a421c1c5802d22ce071c14a87af043e040212ac00d1e360f941f682e30c9502260018f6f001a3c6c044811108160fe482e823d890a4132088c00d1e3601548d58f5f02223f1401692408223003478d8233008e074c3029033020f00bc04640d38816029e242905c8113003478d8f6f00aa003478d87f122d6000c12c862903de01ec82683f924d9000e0068f1b210602240698f5f047a04447c787a9020e3f9c0018f6f235616e43f8900922d649148e44003814e000c83c9083011208f41de8fc50bca18243d486430d96417440b8254814f420c044800320f208f41de8fc50f52179430486430d9641740068f1b00aa016c05347a9847a034c7af8089001a3c6c47292070f51041e0068f1b2106022402c823d01a63d7c0019079077a3f142f280290c12190c362908904aa1fcc3f8882d215623640e3821f020d16e60019079077a3f142f281111f1e08f40698f5f210602240068f1b00aa46ac28d87f120ba45ac2dc904d0ec618bc3f2906ea35700a402a9224877b08f40068f1b01a63d7c014800320f246ac3f990fd077a47fe9279032877b000c83c83bd20de04447c784ef210e1d7c0b89008877b0ef48d551c98b7241328d5c23d01a63d7c044800d1e361ea6079808e84ab08f40068f1b01a63d7c01480890f51044611e800d1e36034c7af80290112015c046800d1e36015c11e80d31ebe420c001907901121fcc87e811120ba146c84b85e12066421c12a90090ec64626277906e84ab09547e2800320f21fcc87e80d31ebe044482e90972066013c0068f1b2106022411e80570a36178484385dd04a5448e0278252877b448c1de9032a2471fcc87e823d001a3c6c0698f5f0052000c9279078877b000c83c8605009e1d8c3ae9009210e094e15681d482231fc4402916b2156003478d8057047a034c7af80892106205c7b785b90132039c129904d1fce044431783bd03dd205e3f8916b047a420c00190790c12) (ReplayFast.packedGroup 6 0x126a341c58b06d2234a0e8c2ad03a119ee33d86830bb54aee2fe85fb09f54ae6432887ea56f43ac0229288a56b05740b08024a5670e240b181a0a5630e240a8819ca55f054c0cf52ad82a60682955c38902be0672954c36f0b261ddc34384bf088a1e5c8add15b08e94a9e2a09294a54b12fc23852a387060e443e852a1932a06a44a8529fa0423c141f69038a53b0dbc3c9519f8b26467a944c59325113e661a591aa9dab3b547e181ff1f314a3e2c9928ea53704ac8ed524d86ce493294cc07507c515562ba88bd0aa94a5e26287caa5271eec35bc6b72525338e186830719c54a5609584fca5270e3c3d852918b0e42e2947c12925114a362c287b70b614a261b781948fbf16143ef5283872e42543d05281814a042c7de527f89963d7a93ec3850f7e4992913c585244d07b631681eca4f702940c852798aee221293bc213122949ce01f8096a4df12f42d6526b8a9616ba934c36321fd499e1b09090a4cb0d7418d83a4a4c301cc0f5525d842619c40588226a4ab1f5c7d482f2a49f0e143dc83a4a49b04a40c8524b8cda2236252888ca48f17fc0e952278f8a43fa2e4c5c9244d49062bd878690ef1dcc39a827d10ee1e8291bc4f30b5d48c64858810a45f1da440287a0a44b1efc2d8522380ee07aa90fc5ff03a1485e0ed8248a1cf439c14e52118b0e47c2900c58123e147fe2c08422a3df117c2ad85a2a3bb1a8c3cf51c984fa0c0c14e51ab8426089a8d4c58b0f254696339857b0f11467e1b790fea31315ec2aa517f888a11d2460c397064a0a723efc7c123e11a163ef88c08cfb1a1433e85daa09b16648264fff920e1daa47dc2c103b60c247e690871ffd21c644686d30ab621c447d490f9152243a8a7c5970b6941761b6905ca27b18f4184912383b63f3288cc6a30f45443e43091018e6e231a866d0cd0f0943ee33690f3872e42ec3c343c5878a1162871d1b90f41436e31e876aa167161c85950d78f6e16ba859c825032a011405c910ea14709f4804c355201141762c2905ca11307b431a86bd0931421e31481eca0f31cd43d088050ecd41be26285aca0bb1f0446b504d8e661e82819c9171109402614f885d123a1e127f3c63d0dad1e0684e87809f8b43ac2c9823b21fd3ed626a852a9f1f076c1694f8784fa1cd40ed82d310ca24ac2da4f6f8e6a346a7b3c5330ed13d7e2a585ac9e8315142d64f2d82620ae278dc6a311193b2631e90009d6712a448d48e790b2219a46bc68921fd22f649088a90b45223687187a290e3229422f46e18ee61cfc13e86e090df18943a2483fa1ce0a7a40bc9292136221240ac769100b1f9c49545638ac624ba370c8770f4916fe39f87a08b6b0df439a87a089ef09f435444678b0216ba211c53d0b5d10563f3891c87b322f449743c590f22482197c60303a10b8e48e87e70ed90b860268ff884e317ec39485cf0d25098e02581ce84ab02c43398ec91e5a08047a0423d8bf2074211bc587032d07ce1c08319074907862fc804103a5063e21190fa81a701c485140898c360792006c07304c5000e044800309220032047c24f10b20cba006c00301121224826905d01a63f14001808901223f9c30d818f001a3c6c016808f01f2462a0c7c0890006003478d8491209a0fe483c80030c3a003478d83f31ece0952069c0890006003478d80d307ca124482683f907e641e482e861d0bf203fa069c0030112034c248904c828300bc8bf921e81a7034c40b907881a7003478d8003011202447f38059011e063c0a08f8700960acc155908703aa17840694141800602240488fe7001a3c6c02c808f0281063e001808901223f9c0068f1b00b2023c804818f0566435a0c7cf87028300ac92d40d38c0a40cc01781f2814f18142128112811f0224001800d1e3602447f381f7011e3f12048c0731f69023e001800d1e3607fc3fb90788113003478d80891fce024404781f701a6012c7e2408f84e2003478d80a71ede01540479033005e022c3f990fd243e421c380808f206602442f882b31f89029e001800d1e36023c81983ed209a0ffc053408f81220134069808f09e241ba06ac6a9108e089a069c09101123f9c0068f1b03ee07ec0ff8fc52012453c83c408f81a63d7c0488f6f001a3c6c06a907922ca417407783c5011d03560068f1b1ede1034076808f81aa00340478f1a81ab050406a907882831fc48b580d31ebe024402680891fce3acc2fb916520ba0f14449904d08ce48ba06ac0910eba063a069c09101a641e427c908701aa1d7483740d589e20242069cf6f001a3c6c0738029012202247f3805509e241bc069904d0c360fdc06a910105c5035604885f700061874052804d079e13dc06a847901ff1b8432540d58bee02440268445079d034e2fb8091009a48bc22280910bee013427b922f00060294242847881233e1c0068f1b01a640240448fe703f600ac7b7805501aa03fc82e80ef010e1fc4855809103ca090c402827281233dbc0068f1b00aa02247f38f870056034c80481fb01fe4174077808701223e3c3f990fd0b6a186c307904d20f243bc837840903c20f62048c7f1012205020f0c1e120f2003478d8f87005602247f380d3201207ec7b7805501fe417407780870fe245ac449904d082a08dc8048fe71f1e0bdc88c41e181a60b8480440ff801a3c6c7b780ed1f0e20fc06a800d1e36))))) (q (q (q (ReplayFast.packedGroup 6 0x4fbe3de93a4a7ab18749ea533ba6760682438c4a906fe1a8c438414f829e067a9d5c777260e033c31293aaa7db0dec8ee53eb87060e929f4c6290d85028e05c80a2a7cf47440cf53e58ad24bc29f1c7331a594f861f58ef8a7bf0a04178445f8952117a91ad235034104ce1b28133017e06429eec917213216fa8b9d17310214f6e8e8819ca7b3111424d53d7a2f619249eac61f0f653b9e1ed84929db33b6477353d39cca3ab41018e3a80e718b403981ee88cb024423253d1925216fa3d6c64922f6187c3d653cf8c3e1d1a9e6c4af0c761b529e5c37f20994eee351866d0952246c369832311f2068c42993baa7930a049e3c151278e4c127ebd1d1034a125c0a78fd6a75b06849d681a2a78f0bd431681ef00e606729e2c4af21c94f0e31285c90e8d4f0643282d69e2f166488c46358276068224cd0870c6a498424c4ed99db207e478b53bf90c2214c0d181a101a204ec9dec24906560b42489c3911225046608c8d34a16f033c98381a103461a74395813b01a242da9ddc0d1049d4ee61a78784a76f1ad43d953b58aba1e829d9c33905064ec68e881a2a75f162c3cb51dd8e6a47729c2d3850f3d4c7e1b2931f05694eb60a491d0a6ab4d54295465f8cbe027a9d5d0c922954e862c5836927414ea638982bea74f1c940f853a58d6a1ec29d1c68711114e863928796823331cc0ed8cda822b01a4038817c800b04640028114a7371ae49cd539f8aca15ac23d539d82620a0c9c7539b81ca4a929ccc1bd26b54e5e0a9931085970b2c125407d829e01f29cac069012d4e4e337821304494e461c8932aa71f052400551d181c647429c6c86110a6076c182937aa717060c0bf806b012d47ce2a084d523e54e260428641041d4e1e13d86a8a70b0cac12282d2a707426c3c340e184920cac16d40df81c2037a15fc1cb057d42269309088a7033e3c9bfc86b12454df609882b4a6e30c449b8537b9f1e0cac1245379a11a027c24c4137826e0ad29bbc6f304814dd603b81eea1f343e433b537382760b5a9b8c30718894dbe0a89310a6db162499c536b878611f29b4c1310575244e489936780e6068a1c5c38b0f654d961088344a6c70cfc19a82b691a70ecc4695361856e0ae402581d2a6bf27e44fe85da957b2ae455e85daa6bb19bc64e535b8506009299bc131266d4cce3a19332a6b3134428a53578b1211d29aac56b09254d4e315874aa6a30124221534b832a4d2c0cb534f808e20629a6c04723b14d161bb9344a69701140655349832e065402291c6a68f0814004534586ea32d2142c28506894d0e2e085bd0e954d0698f82bca5a70ecc969470f8e1e176a99fc06d03d54cf6195824aa67704ec16a5339878611d204fc09f04394cde1e1854d0a010a8e1518344a66b0e443d953338e82176a992c58926494c5e2c69316a663176c1e184d709f54c76339931ca65f0ba40d052958a9a4a52996c4bb22a54cae06881a2a6530e241a25327909a3e62482c04712094c961e1917ea64719b4254909d248319b492053218262140298fc33f04814c760578226a6031ac435985daa5e30d9c0ca4f1b86fe3c6a83cc37d20f1146e205851a915b0f9c45652e7a6364c720cdc3f103354b5e37992e6a593183c96b52c580b24b12953c3f7259113b61fe84eca2330dfc88c45ef8bde4bc28d0c05b234148e626a92a69f8b0db47e25219881a48628c3c3f3230d1dd602c9238816700ec05947078eea1c1a2dfc37d0b7d497e2c193008fc300ec3f0408980ce02220e8c60303a1493e1b1924ea34b100c92f513586b2469286bc58521ad42f6290913491bb019446e5071869e42f27fdd0710ea21d643ab8ffaa44f0d8c913529d8b264a728cbc42f232d3ea603d8fa88c230e1441a86110f5d4c76067930722aa18943a5531b87064ab298cc197256e032a98bc195032e026c8884135826a06622dfc5990b7d4c5622284bd092d4c4e2c184cb0b554c461c680e5034942ce1b590b2a61f1ef441a4dd99bb215c2986c583097a16aa165d0990f461e7c2ae82cb0d514c2e24b85670b554c261b39090a60f0e443d7530582a20e2417853038d6a033a980c445097a11e297fcbef015a34f297ec7bb098a16aa97dc69111114be625f87f888df46d474a44658722069216cc46508de15c216bc2d9064a0b5a910c05924414bde2c4844522554bd63c592f38b521f22978c299038d066e033819aa18b00ec86246678cce0792977c4bb23d543c62f890f09f77019c7dd50f1807643c2976c03b0be2459a8d3c01d234d43c68b790f122cd3eee30d8fbaa5d7178c8b752e9882211a4293423f808e08fa973c78b25cb0e8c3e552e3809e3dca459c04b0a011bbe37988b284cb121c132464b8dde188c325423f8bfe08fc0e942af8c3e0aba923c78b0a051ff637785f30ff93dce11a924684a7180c12946198c323dca0a2c5f9028946861f691a0a45b1bec91652e1807a025a96fc0d109294b760fb808aa5b701dc17281eaa5b3094c0ea82ab09fd4b5e2ef81ff0c854b562bf835b0f0d48a603d9228a27f0fcc89f464b8be6192a965c5fd008610a496552d38762124a968c03f02fd2c4e5b18ae501622c4a967c6230c91442e8858694a59b016c1eb52cb88d20f3a964c05b258f080404652c583f60232961c2c518694b063018502a57f010c01f84fca57b147417a48d38762) (ReplayFast.packedGroup 6 0x4141a28261247a05a40c8446588ca3b6608c910504ed3b1676c80f701f23b1276ccf3d01e63ba2473c9ab034e29923d6c9af034e29a2232c119070a4994232479183b6093447382d688cb046476d8791260e0d7c1c283a503420ba406787791f5a1194082923d068a4b9c99e82290b8212243d68ed901f24d1c8cd4ec39dba03dc7614791a60e0d7c1c283a503420ba47d680d1019e1a741338c45173a30cc3c8926522ba06141bd8c73187608443b8835b04fa023a99ec16d034145761c28779250a4b9a3c8c3850f5e20d4312835f0ef2068498d92e7225a1c448ae87908e1f43243878570a4eb1c649184465a4ea119299dcbd7034e33ba8dcc77921b2504a082c1051f8946a660e81a71ab9356e6ad81a718353f16388828890af09f41a9818504260dec127808f10aa215c2ab881f109221940c5822305260b5276dc119220a09ca08cc1191db63f14a3d41199db604646cf8c1f034e357c1c1931b06c649940f983a51a0a34dc17e835304fa50c463a863d28f64bec1338d8b19ba5124056857d03b63e3c431886710c2207c42289070316082c14c87669db7046476d8d5f034e307c88981231db704646cf8da11db651ec0628d8b18ea18f499183552612341276dc1191b42307c1c1931b24ca341476d835f04ce07cc1d28cdd18ea34dca2482fd04fa50fca1893809db7046460f838324ca34146d08edb220e367c655866f0afe3374109871928150466883811904ed1e961be873f0f4a46e47c750df8382313a1dec1db06124cf47c7422d83d64cfc03b817a823304641b181f328f61ddc3bf838324ca51cca25822d068a518c86f83bd2351437e00993aca117444c13a5033a84240ca785d2ad0662424208cd107023209da0c9c591024e064a54ac8830b7d1e7e7ab80f31e150a3e85d91748247441c13a4119851e51eca2d812304ce336c1bf86a305fa0e0c18c8d3502321e7c66d832b28b2092a3cfc37f28f9048e147945b28f6099c18c879f28920e0c1af8a951436285c0914a95818a4eec54a8a99024704d409193b08f3f0e0c17e831b26361d243cf8ce5187632bca1881db0d463fa4843908a8f3f1e7c65a8c3319a2166431e871920f11e7ea2490df286209f43cf892b10ca4cea86fcbe721be34b2a3fc859125a4fb2a3ec1a1034604ec06882d111ce0932a2dd47b06be4faaa2cc859125a516aa22c2132889437e86f8f16851f51ec1af828e9f0f0c041bf8f86851f0e0c98d9267183649946808d9d03e634cc86f9458851b0614146828f031551ee8838272a8f318f499141358b1a0dac05f8134a8ef0e0c0d05475865e487c3c847838cde1e0a9dac66f20e1064e0608192a70b42643b993b5270951761a78786a8430d542aed09928ba15742da414fa3a2053c01251818c5646029aec21306a21f723c1c7190f051e261aa87889b134d746c48ca90ce236729aed4210cda4d72a10d421194d4bee1b692faa8e743641b68abea8c72b0ca31836d068951c60b781a0a8df12247d6546d8d6a4cd2a35c5ff0d254eae24493348d030e443bc90d921fe1a049d544f786f613daa34c713275d5136a34944d19dd51a618683031a21519e13e829ca8cb4ab43a454638baa008c14454618b1643fa3d2c5990f49517613e945c828f1ddc2c584d50a82051c295545f807a03223cfc37f0f421e7c2cc86a31b2151763b987352709516e6d08cdb1a6a4fb46ce54599b3e16fc6c854578e121d1aa2ac7170e3616eaa29c6210bb551462c78687088a1fe2a27c7b5260551361838ce4915f426488c428f85260a3c4578222851b0d44146544b8b1649a2a24cee1196a0df466e544784be09d232fc4d909ae0a22130c2610cbd51161bd86a30b321b82146c81d10461aa4426832b051a088aa21c37d0e7e46ec2df47e3821a043c3f154418f7a1ada885c5fb221543468688916a87f433c6824251a01a50d4802424d84a20c9c126543da19e50ee870904ca6d713249b554398dc6033aa1bc14905110176027805ca86b17d439450098afe4022481c047120550ce00f801501914f8ea1893e31a6d50c639a87371b2950be39582d4a85b17940e3542b8696089aa14c749201d509e0108017018d509601e914ca8335064a11c041056950863398d86a31b039498884450d8246349ecc49727b212ec3eb541f8bf217d415d44af8c7e12bc36b45cf8b9e171c3a5510987864422a0ec5fb0d29506e4358910a8330ad49f981d2a82f17fc34a47a58e7e1e920afc15f02b50a163bd8284a82b1624895532d888a4cb297cc58f0d0e4be2a09c58f111219fc9d554118e2a23521ecc3d90a21503e86493b0a81b43849e553f3856a180c15c46b1888a12fc24b86b127e5502e1ac82272813478c3c4532985024ca29b0c2b70bfe4d82a03c58b0d0e1e5aa02c77725ed1a163e193ea85970dfc42982ca83bf077c0ee8684a80704948e8538586f6426443093850d51500609282b8a7df0e149f753ff8426088a3fcc7f908ea01248ec53fd870a1ef493253fb88a21f829fcc37f0d46093a9fbc74b26694fd62229356a63b0e0c995513586b244d48f1931ca7bf18ac3a34ee186f60dfc69b444b8c5a1d1a039c15105024f7c03982f48223027c1a240a18ade028422581109db7307c0558caa9d973b6c76582031dc14fce25f84970d66176c33d860108e94fc62b6856909f9)) (q (ReplayFast.packedGroup 6 0xf0c27787b90f864bdc5728af115da2ba429d87330c7641540aa9050859315e4a478553088a07343bb857305922b6c0f8869122b5154e1bb837915ba463457842c98af2526443d88b5213221f41a581cd0eee523c2ac85530aae15442ce9107291a4bdc56e8af122aa2ba4109839115c21f741838737277e0b2428a549986960e5c1839497a2aa2b82a4ac2ff072d524e2bc948f0b3e073497d868329232b7c56d8ad9243e0704004548da29e413457092b315d1522e35e84928e470c34457468d8d1a1c8c3cb52958b1a4a5297ac6f125e94a9e01692a6a9130d849f5538f823e4e3a9f2c58124d517be01b85eea36700ec8d946e186fa1b8247dc24311f521de1be887682b701c40ad42a385564f941514cb186fa32c2a31c309246150fe28f92aaa8430de41bb8375197550061ac8784829b04740a6520ba4160ad29d9c4ef05714e668c48b10a6f315bc24b52ab80f20f8a92ac019001e031a846c62f0bb5421e02483ce9f27516c7becef128c63c32050c0a12396522a79fcf3f0a053d4e883826e9dbf0da43cb4b8da10e4aac0f740a18dce0282589c3b10ff315bc24941cd8aee15e4577413986ca073415b82bb037a04e49d941cd86ca038c06e81b7039647449cc9400814304942cd80a12912162425f844526121bcc3fc40a1a612038c06e80e5291a0494a45835d0f860e0c0d086f90dfa09b406690b10a6615340509261039a1d240988b8d16263b7ca1f4b13819a3e4c58994210c823df40c48f5296272c4c5b64f93a8962c4c24f864116920c2439a9002962703345898b47164e3e4c761c1db1e752e3676281a9079a42347618b99171a2e3c93b8ba09d87021478281fd1d8542366028bad17fa49dc5e043cd894e12b45fe41cda5a6147c2908493211a4de4318856f050a43649a985db027207341e640a18342038c07282812566028492a8492a91704942cd948aa91f15e42ba8ae6a91b04942cd831b29171f3437993a0a8432b6c5738af128422bbaa44d48704da1f32a43c689274152160248500a907257c24f8958a9030ed42ea85cb0e8e14a2a3ec53b18b9516ea2d902707da4102a39d45b1de2518e1f58efaa8b70fe42029012a8b317fc34c544b96ee127c5b64b978a762e5a91cc1ab16ad3b7e76f923915f951262fa85f9056d50fe5798b09160e2bfca10c5970aa9438e1be90e305b5504e0d48b44a683013c9a054038e6a2f928f0c7e70ed53f5e2c78474981f0e4460781a0829b13640a64f3f8a4e0aea607c391266a4ab48aa91e11e7d1c8629d8d3e879b0f340284283888a4d5c9438492829b0a0c0a644eb80860f3a270c5770af215d4607438b8bee13ea092c6fd02490ac627584e0824b0e440d186b525a60e443bc8fd705624e54021838b092651c4092438b9fae504a158c6b50f7a4c247eb940301c603941c5933507221de4a098493088a1c8429382b109e213bc8d182ba85630ac429d8ed19da22d540d48bee9da306b40d58ae485633b44a1082b08e43068424985670ad6039496981250a4204c48aa81710a061c84137874b0b9a4eb40e58ecb05d70bac57d81a917290bae0d681ab15b10ac657e81a9172d04962b3856b09fa13ec09c812505620baaa10cedf2111504e35a912da66a0e448965403a5a64cd41c893d50c9a171439385f7225a124c2b585671f2a140a896c7d703413f5e35a92d3266a0e44896939d255a455404a8fd723c3175c2e6874aa25b44b48f0933f8a9a11028f0d12d0d6a4b4c99a8391091a15348aa8443267e0f1c2eb93aca25b0e440d086b5266a19148f08493238615ac95681310a9a060c89684fea3c31ad499a848d250e107c8aa933f0e424c82844d03720a20fe4781438ba11248341c54fdd825a01427cbc06f1dd7010404b42a980824e52151c2a905453b4e3bc828123c13b365a281a917bd3b2e7698eeb1d9a07e41028eca9dd73b4c10381fd1d953b3676681ff1f213b4e7698eeb03ea08047654eeb9f9a07dc7754ed39f463e5c0fd8ed29f2b04b4a014edf895a127c57f4ed19fba3b440fc82051dbd3b4676881ff1f293f767df8f0d03ee3f72a05c52103414d061b28049009a4d022a3c1530a8e14aa9ddc0ad17554ec626a912b08fe14aa9c0c5770aea353a9adc36726a743649ad8344a68f076c7e5533f89863b9c9a98492a473129c6294f8f86f63e3a8dcc5650211466e2b5849a9ef316542884f3f82a64eb42ea85cb0e9522be1bc888320991d061c891b884a322bc8d54191a336441441a86bb0d7a0642125cf3f03123de20c8c19102322c0c5968b3d070a1ebc39588350d3a2bac1288b4d060209f41bd81db1f1e218c433909b10b2092c1098b1906be25ac4b39239219e2e0a128c11916062e044b58967167a0e143d787410c7a0c3c139835f063248e459e8b830e32094290fc7a9243e47b423e52398b161e543c95221865e4032457c8af108d466e08c8b03167a466c1809155169947368bd861d2399466e08c8b8522aa441c08c8b3d169a09f41be838316062e0459686a303b651f28c9d11921c24902804c7192011457638987929e7b09f49ae4edb83823e9276cd22123264862419c6030e511c2638487290b7a20ca232c58d24710416082834485d743648e8411982323b62082c2eb0209046608c846506c24fac18d8191a60e0d849f5839103420ba47d680cf0ef2) (q (ReplayFast.packedGroup 6 0x101c6dd84ef0ea2370aa5bd3610c4e3704293844f0f52087ca798dbd25d236fca5b818c91ef06dc3bd877d076253e42ed86270c0e15a42b79181211a53c41fe84050bc60e9c1f28f971b7236c46e28dc1090e369c123805f036652dca0b8dbf0caa1ab447888f72516201c38181e51b8607f44198db2a9f353c41fe8401080a0edc1f2860303d236e4a548e9102f253de3af8e5683d3180c2ff85e3074e121ca7b805300f201ec0378dab1b6236ec6df8dc31b4e183c2428dc10caa091c0f494e51b8907a60d98703059e16ec40381e8a9ef16f41f186031f2e36ec6e1851d29eb1d446e254f1a9e60f94a788f971b7953ce0db85f928a553c61ff8e8b090e4efa90dce5b067a1de41a08e1d257a391c17881fb0586312ca598eab0e66486c62154b38ef61de431594b2a57b44cc95e8fa88dcb1b9474354bfa97e39843ae8e58a9df396c7298e030d9a4352a76c02f23f142363be877b076242329d9c4f1276553ae3ad8e96a9d31484a73c77b0ef218b43a254e3a9c639144198e4d29ca1d4472754e58ef61de4a6d54e387621df42b78569036e1d5c72791810c061d7472653df8ef61de49ef54e187d64562a6fc8331b8553766dc84071b75536e315851d0e8953462f194d0a9b33a0ca6bc75d1cf553563a88e84a9a7101473454d1880a494aa67c7511d7120ce3bd87771065498e3f8916b24c61d02a66c77b0eee3a143a88e8310670ab441954cb8ef61de43a287470a0e0b0484f54c98e663b02671cce31a160c0c67554c78dee3a1a84fd09f0e81514e3be877b0762514aa62c0470466471a21dc3f900b610eaa0bc6f5282d530e3be856f0ad239d473394c187624602a5fc7630ebe3a72a5ec0290056372aa5dc75900054dbe3a8936f09de3982436c7770ef24bcc9b7483b88ae45ba189d271107621b416287770ef20c4c1c98ead0dfa1f2aa0bc77d0eee505aa4ec62726c25272a5cce7b1cd63a6c3139360a96f1df43bb86c50d8e36fca0bc235282d52d62428dc0820f101408354ab80b20ec43be877b0ef206dc9b085db0c0652d4a55874f0a3a1dec3bc856d0e8e14b2a5ad4b50ef61de47558e6d1d521d3c017808d0a3a1fcc74b90fd234952d63bd8779296a3aac736874f0806147474b54b58ef61de420684051cea39aca59c51d0e9d52c61fc84051ccd32ee74b83f91b7532ce65987331975293e73b83ed1b8d29065278733148152bea578dbb1cf60fb473554afa95e36d41fb8e66a95f0fa42018db6a79f1dec3bc93cea95352a473583fd1d1152b672c83f51ca946768ce8e6329571d7c75e519d8eb24672a54c401080e39a2a53ce93294b1d6472b54a38eb2394aa50ce650eb23b02a4fd2bb22f152762428e68a937526c1f883fd1ccd526e73c83eb1cd145e68bc8e58a93352641f583f51cd5526673d84011ccd4d3e2b4856d269d524e19e81a0a9231d8c73d548f9caa019c71e548d8b5a46d29dfc33d03454dbe3ac87571cb14d863be877b036e0ebc30285daa69f180c27d53318eb23ae296ec60d0c1e390295dc7630eae398a8cec7511cc145e63ac8e9ea2b739f473683ed1b7944a62f185e11ce543de0368eeaa14342845c3867316e54286338866f16e9418615591ec8ccf183c333505b88fe44aa823c58323e140f6191824ea05b11148944f11805e17a438043c18be20f02481c2ad12053bde77b8f111e0140961608ece9f130a4c14a8f889e23407420190469def3bdc78883ed20593bde1f483f71ded3b7616090ab1d9d31f601692dc96d308cc3d4490184664d3a444c8b90a311d0630d919c8cff07d476e465b88ae088463e46118c222da424f8b728c2312b42538d688bdb4e5424d43c1a2f20f022cfc4ab09622d8a2cec5810a7a42822abc57f0b4643dc4084553a5761a4c3be865a883f13042d642d985020c5c79642c992164ee20e6c57905b22b8c16481cd0eee523c25f84bb0aa64bdc5768ae515d214ec31d841f27422b7c1a4830d072e21fc3f391550ed61cdc570441f8af20b64571948f0592073425f8aed09762b9431d85530b3e198c34886d715b624043f6949885b315e44998937039a523c2b983630d1a0b6457887b924d21e4c38f861085b30b640e69405291d0ee61b187c327450b662bc8ae90592523c2a884bf15da0b6488c914f15ba4dbc57042d98af20734a4782c9097e2bb425d8ae50c761ccc29b83630b3e15cc495892d0fce1fa43b287130f2e198c36b42c98b3e15e40e68777291e15cc1648ae305b22b6c97d81f10d221ee43e1917f15e22bb41e184ef15ca14ec31d905125ee0554574873320a90b662bc948f039a0b2457183630b3e155c16c83b915e21ee43a043b98eee1a1c57692f715d2087c1b187990e662b64a48863d0d061c9482d874907460a049b042d98af2523c0e6855705922b8c2cf87770ae64bdc57485370b3a0ee426f82d8877315e4a4781cd043e155c343857305922b8c1b1868d22be49541dc86471f42187423943b98ae615e4a4781cd0b3e0b2457185570d0e2ba429b859d06c61a342ba83e52926107c3dc878b15e21ccc33f903d204a41842f683b9110e45ac44992cf1fb519fe2bc82c915c607342b9948f06c61a3430f86488b3b19fc34383630d1a24cc49b90570f721e2c578873320aa187c99886468aaf07342bc82c915c60d8c2cf8777291e15cc8bf88890f2e) (ReplayFast.packedGroup 6 0x3a443be87770bfe1a4c89b8e5724121d7c74552098dd63a5236cc6930db21fe2894cf731bb943de3af8dda9c270f443fc4e0982ee38248948801014e15a42b6850327e2180c70990f71c1944a622884531c1e08fc6e54e138ef2314c633853f18be05543998e12a1ef1df43bb860d120a372c27686c50d9a1a4c70750bd8c3e532a218c75d086105de0bb853311ee05dc29988938ad215b427d44318ec639820bbc177112610c485e875f1cb142f6218889302ee21b6a85886c9cc71ddc3bc86fd0f9121b63af8e648a0b0cf485e443190da10c47558e970ef60cf43bc85050b7a502c3a24e178dd24fa2282c86d08623aac0bb8e971cda224c3be856f0ef615a40db8e170096074c282862d0bb6469c0ba81ef1b7a505c48282691d4a11ec6ed94f108ae2a7a282ce5b014e391c28281751b791416033802f03f64824855850502d6387270bc71329a9224e0bb886d0862029c19e87790682224c7368e971cb63aa475582b31c1a00e470b8ea50bd21c04443916b1cc6543c72381fb0e8236f428395129cc7224c2188e971d521ddc301886d1c2e3a941598e6d0ade0cdc2b489051bb611ec0cc845718ca2e643b28415882a204270bc77925ea3ab2449c7791126178c2ef91291cd639bc97a8e7691270cf473188e111be239487e916b240e53ec4498e731c2e51c46e14e178c1a4682449d16b10da029c0db86030566385c87b8e751c0a224c2198db500b64852449d16b0efa1dec4e685db0c5a224c71f50f7814e1c04000926c850715bc2b4856d282e0a0a731d4fb0c1a05dc053833d21ee0acc70b86430d8a4bcc73b8e1500721c0444887fb1cc642f6a388dc69cc7016c0834e17856618340bb886d014e54447318e531c0600e4380888722d6523c85e94e71c2e141c03283d6a91f18341e880a7067a1de41a0948f1c7a0f5c0ff85071b66544e3a4816f05e1544619e820703fa5444a388db0aa23179c6e2950f8a82539a87bc0a71cc2543c10381fd1b8643dc726550f8c861b149798ebeaa1b3b04a85c6fd25e5541e36292f31d81179e19e947082ef05dc2f355018ef61de431682e70e8d4cbe283932f0e9105de41985690ada05dc28154e1912a43f4a7051b1aa02190a2f3c86d07a2029c3bd87790ada39ac74f88331d3a179c70591370b7a1d148d887468bcf0f443bd856d0ef23e342f38e44a9ab15a42b6850285073a64482828290db5354218950710d9542639d928aaa0f1bf475654d590da10c437e94d4a1ef10cc87b54ff8ea24bcca7f550585e607ec8b455039c8e1cac19e83411cb60bcc0fd82c5188d4fa63be877904b24fa2a80cdc729eb07fc72854d58e5652f441994a090db53d4a7e886d29a9538675f8e7729c2385289bc04b226d53fe4198e9ca9fb1d44a7dc8f71d3953e672e82071b7d53d62188e9725e63ab2436c8330e5621b4a5054d588625352a78c6630ade15a43bb82331bb611ec07986eca9b74bcc75a54d5a5e652f675694af8ea23afa979c7770ef24bca218d131086215b42b488f709f549c60fd927091ef0acc9f846ed92ee19b44af428388ae3762129cc5d18b21a8c61740a787ca094c47b80a70506149ca5794bd29aa1bb452754d5a9aa0fcc1f68e68a9ab36e41f38db4a97b23dc1f282830a4e094c05394af1b6e399c1ff8e7929731bb47434283814e0f94a5c87a926c2187432782d90d16459414154b99976029a376c5a90dd903fe30e80fe997720042b78569282e240423d46ed8eee1de437648018ade15a423b823f08e91bb637b87c885b315bc2b482d90f5211dc376847a85b315bc2b4868b0df611e2053c2d911ee094c1f2915b1b7a39f43d4805d0a4e0fdc1f9821f0516113c65d8e8b014e13c46ed8e0d297a02de0798189016e0014409880085b323dc12983370ef252c402e94b907f2103473d84ef0a823a0c16c874929a952e6a5883370ef236dc1fa8dbb09de15046e182d90e9253d2a58d4b11b6e0fac6da534da69a068a8c1d1831b720fe473c536fa96e149a47bc33d11ee01ae034806b0349126e2b7849a9dd739f473683e71d1523de1f28eea8627101c1f78e7c84a70f941898f9704a50c4e47b94f307ca4dbc7368527062652de2b7856925c62da423c4313a6de53cc47b8e6d076206dc2b4877d0ade18148c08eab211a391c02e94b71d2e0c4c3a98ea886270a2c1568e5b03f60c4aa5bd36f29e623dc736860526c2189c19b81b7076215a43be856f230201741a084f109de0ae41cdc77707363ab29b7c8f70816103433bc3b10efa15bc2b48777036e19dc34e92e90c0a4604a5b87590ea24dbc4198e911d3a0e6c75f54b7876206dc2b4877d0ade18148c0805d066e1ddc1a08e9f1d2613c427782b91d820e6e2d486fd07354ba63bd87791cd62794a6d8e7493cb1d643a88e53106639ca33bc3d1297252741d8877d0ade15a40db8e710c0a46042778eb90ea23ada31cc6550d8e19da129d4f31b7a18e447b8db5076206dc2b4877d0ade18148c08dc529e636f412994f11b71094e12988f71b6a4d841d881b70ad21df42b78605230237148468db107ca181ca798dbd0ef252dc47490ab0c82001c924873513c9094e0db88f71b6a18148468db103664d843138dc1076215a43be856f2302371430383e5009e53cc6de94f11b724ba4a5b8dbf11d6195443a87031b86094c3ac8db2a9e3)))) (q (q (ReplayFast.packedGroup 6 0x29c2b7846f0dce1c047528ddd1c9208cc48294c503fa47b43018df71cba0aaca70823e854705dc40083d10ade1b643d38ddc80c31cec21b81771002018415186d91d4a17a405393e91c8e1b6ca62886f1bb50a8e030817710020f4405382a31ad2153421c42a38e7601849f4817710021b6402583d10ade1b3472481ff03fa36fc72e83bb09290186030873b009605dc40083d10ade1c0444788ad054653146e781ff03fa36941dd8dd085470d0c19e8deb1b9207f41198ded23da0a8c06648ad87a215bc96f488f87a215bc6ed87a7808e08cc8e3849480c31b1439d843702ee0f44053856f0f4e1b9c38080611d4a391c2f4886f911e20ea030c56f07a205dc39d8701086e018484b888721fa45ac47080a70ef61de472887410a0e22b443794a0915b10dc2f1860d02ee0f440538dfd077646c23d3c17701d72004237406180c203ac456472d8466073c85c80cc8db31df43bb946a886f05dc40083d10efa1ddc21b8e6d0bf21cb436c8e6e8e5b10dc73681771cd20f443be856f0ef21cb436286c91ce21cf630e86c304be1252396c72d0e770f440bb87f88e5b10dc73685f902ee39a4400877d0ef606dc30e85db0e5a374c22a86e3153d1cb621b89011cd91b6e1e8856f092910de21b93be8cd3115407584b688df1df43bb85ff0f4d10de025817707a211bc72981fd086d11be319804b02ee0f441dd8db503fe10de71f80910ff10eee0208069012e05e421c423f80c249b2025c23f0776374c2378e05009605dc400823325e90eee11f83bb1cda11bc702804b02ee39a440083d11ee639bc22a86cd18c639dc37387f8877708fc0bb88010efa1ddc2fc83bb1cde10dc349446f82ee08fc40083d10efa1ddc2378e6f0bfe1a4c3fc86db1ced11be0bb823f1cd22004053877708de316c629867308aa30a41198dd288df08fc1dd8e6d0c1a029c0bb8e6907a210f423785bd0c0619a473a872d299638fa396ce731cda042c0f3875f29dd19a611f83bb1cda177c30680a702ee39a4366864311be20041e8856f0eee1de43348e131c7e1c06048849488df0eec11f8e6d08de279473a4669a2d642ac1d481b31d9e1d0439e873f11aa31dc3348c6688df08fc1dd8e6d0bbe05dc734877d0ef606dc23785db0c5a189471f819b1ce111be0bb823f1cd2200423789d2877708fc0bb8801014e1df43bd8777036e17e43808437077639d430f85db13c2274c33689dc8e030f443be877b139a176c332c61d0ff10eee0db8177047e17e4734880107a20eec237c455120a374a21bc3d11cee1b7c3fc43bb8e561df43bd87770ef215b44e98e090bb614a42a192151ced08fe0bb88010752029c3be877b0eee1de40db823f00720eec2f4846f0bf210dc2288c5318ca274c4e78c6722de176c44386070c3a187c3228c630d92199475c872d11a910de23785f9077617a411f8039021605dc05393f10e02221c448916b0ff61cec6dc843702de463c70c88dd1d251cee02d808c88df08fc08585690ada4b041dd85e9047e00e40bb88010752029c3be877b0eee1de40db846f13aa3a2c2288c6513a6273c633916f18c619942ed88870d92181c8558ea711aa46643128e471d561cec76749d588de0eec0bb880113aa11443668c6293ab18341dd85e9047e00e40bb88010752029c3be877b0eee1de40db890513aa375c363845710763a3c63289d3139e319c44386650bb62354312872d1d2511be11f80a70d8a11bc36283bb0bd208fc01c817710020f44053877b036e3a2c2288c5313a645bc21e888b008223ac0e9821f031a4c0475349d58bd2183432188e121fa47e441d8dd6877708fc0bb8801014e1df43bb83bb1d1a17fc34986c524123a2c237c60d21a90eee11f810b27e208fc08581771002029c2b4856d0a06180c41983bb036e1dec2b7877d014e0f44301846f0a7e14f44e68c5318ae176c2528c590d66124a237c8330c060f443be856f0ef60cf43bc834108de1cac4f389d518de1cd462182f32332124a4f3c72b0efa1dec19e877906821ccc39b89e718960bcc8cc87f89c13319c3998c5e88df180c3be877708de1e9e11a869888df1de4752815500050eee3be87770ef2183486a86c50d961a4c75a8e5d1d5e1f243ac8f270f4e000a11fc1771002029c2b487790ada382415984fb08de08fc01a845318a6274c63383bb0a7e152444390fd18be318485588e10e6643dc89490250c1a13b42588afea2531df43bd8777036e17e42ed861f0c8a1a4c00150f7814e43dca0590258ef23aaca738749204a391a11fc46f1c120acc2b6856909f605dc40080a7047e11442a68c52a1ef183436690b4847f08fc89b82ab0bfe098c1198ddc847f0acca389129291e08fc87b8dd0a91f39743af8ea4a8e33ac411f8de0a253012ca0585f9120a44a2a05c5f9014e1df43bd87770ef206dc2288c5313a6319c29f85490bb6317c30f86450e661f24760446f9c120acc2b6856909f605dc40080a7036e11bc74585f928e23a34a058457120a375aa05c77d0ef61ddc3bc8c5313a615242ed8e95242b19143e4446f9c120acc0bb8e910ada15a427d8801014e4854746846f1bae05d4a05446f88ae314c2a4846f1d2a1d7c1d18e56a8e317e43be877724121a4aa05c17710020f440538777120a08cc2fc843d18b6314c3398c28a5eb073c09480cc907700d441d52158566) (q (ReplayFast.packedGroup 6 0x5de0db8145269e42320a2c0b508a2127440080a7020e392c0a28e9b016a127440085690b5a16845b880f101ee37e4a628dde828b108462981fd02f2397a083c33d01ff12440d140d780720ec43be877b036e36f46e086270bb6180c04ccdc30ea21d746e294e51b7500e605a80a70caa1b2401c8dbd1b6a177c3048451013236942769097110e222c47588b10cea035c6d380ff1b62095c91440ff9b6a0e9c0d981fd11aa36cc38a94de81af1b243344099816a1a7424e8801298a4de201ccf970072180c2b68569084213ea01cc0990082074c1198035036e05dc02081d3043e0ec40db85690efa15bc8c085df016a114431c88ed223e425c8fc8de700721d5ca7e81751b95026602080b50d9219540538e6d0bd2114406b81d3120a087c04c8dda81af180c44984211f2d02d601a80b501ae041c07f8e7d04c636f207fc5f929e636dc21a80ff0bda3a02083c0d7016a0a8c01a80a7020e399c73e83a70bd217e40a2870d1066381c7419159110e055c74386f70c91055e303861d0c3e188c7408e851c82195438181b311a9051601a8e55297239ec0a2861f0eb63a120a2c035028a39542fc82a30efa1dec3bb81b70bb6055c4f094c713ba19b425d89d282af06dc3bd877d0bf2176c01a8e6703f6390465d8523120a37c46ea845701ce257a0a2c0a7028a395419e83410c3e188c74295051c81041e06b80b529e639b408382e71cb607ec723862f03d253cc91482571bea01540db908d0c063aa401780a7234a22443fd815685cf02d4a7980d71d5a05063bb87790dfa4b92083c10701ae53cc73680b505460504419889329ca0e6a0a0c02f0bd253cc0538e5b05ce391c02c92c502821fcc75490fd0c060acc41d8fb1120a3c82173d4f3014e06dc914908d04ae180c6fa8ea900aa05020f4ce9708321f9490d4107890a02d206bc035020e035c733949d1ce1035e08380b501ae00d40f482e71b6e39542f3949083d307a4173c263296907a641980351b6e3a0c2f394d681af041c05a803503d23a0406b83bb10660b9c44943bb806a3a0403f8633014e395410383bb087e1b9462c43bb9d020b9e37292f31d0d035e0178035014e1df43bc86c51d0e385c72092dd05ce39543ac8e850c4a035c36142e7806a20cc97994d883d3041c05a82a3014e07a441984851d6e0b9c3628ebb25e61d7474d42e785ce392c39d92c885cf44cc17394ce850707fc02c866683d3041c05a8283090a106431980a7067a0d0472f820703d21f9495e82f11c3e392c61f82c729550a0e08380b5090a3a6c3b18e5e83d318ac9984107816a1b6c3d384330c120a8c36385df014e1ddc0f487f721fa21b40838533083221bc1038c5b18b21bf433b802f10764bac3398c29046637a2083c2a30bbe00d405381b7111e081c32188df11ca42ac90381071ce6180c84694c324e238fa083c5df014e00bc41d92eb020e3a743018282820f029c01792eb089e081c40d92c5020e01541dd8de1298a37ea1ddc1b70c060acc1dd488f9ca63964730881b0566380a436c0b505461e9c36d86c70c1210cc0f487f721fa21b43af8e53234a3962436c0b50db621b2437c2a30bbe029c19e8e53005e20ec9758dd1089e53140d147f78c121b1c32a85df014e238447886432592081c4478e3c83d30a8c2ef80a71b6607a447086430eb21d8ca888dba83d336d415185df014e43f441d8da5120a1d8c0f446db8f4e10cc30482a30d8e19542ef80a70fee238446f90fd215623bc419888f0db636d46e1883b22b236944378da8911f42fc91446db906643f415185df014e1b6c3ba8e3f1c9a20ec8ac8dcf1c0221be11990608db7182436d81ff00b2492416090fd0546029c3ff93df1e2239d23fbc83307620a8c053877d0ade15a40db87ff10de1d743fb918129ca540472292c903d24ba2437cdc31d7a4b24a808e4c8fff20cc31994bd0eae1bf4a7f47f7aa1a3a7a3d3c43305461b1c2ef8035014e399c6db87a70fee43f447092c91c825404a6647f7814e20ec6ea8233120647b474182ab22b2381a3d3c02f0c121b1c2ef80a71caa081c85a88e111ca43f4903883b25d6375422794c51be201540834433806a098c2f684331cf61e9c3b18e548f4f00d48a4875d1d0517b6020869d0ade17b20f4cdbb083207a239dc8e121fa3c4236dc4871bd50eee8468e00854700d415194171cfd0a8ea7982a3282e3a92151d41707760a8a21bceb10ea2539400143bba82e542c75a42a39d321d7447b8eb084c710747cb417793ca530a05ac0351cf253cc745804b006a39e4a798e8b07621df42b78569036e180c8c08833294d01863be877728b1012e74887510eba3a4ca728e88806b05dc400804b086e01841518e8b07a21b6c748846f006a535413182ab29ed00d610f843702ee01841518e8b0bc6029c74680351d1e195436382331bae115c04cd0f9107500d60308177006a08cc6eb403580c205dc746821f086e0a8c74585e300960f44053856f006a115c41d888b0e021ffc72181ff03fa36e472b83bb1be6026407480b48db7178c053856f0c0611bc4828e8d1bae115c41d888b11d61cec10f86391d1e1c0472181ff03fa1b6a39dc60303a607440208e57040e36e236dcdb92292395a151c17707a21fe403081770bf245ec36f8e9480c31cec3fb873b086e018422884530546012c0bb880107a2) (ReplayFast.packedGroup 6 0x13c05b80310a6600d49b083b701de19dc31840ef805e0174156804f016e00c406b950b1ca202dc01886e9005e109405381ff18b21ffca8340d7806a461205bc02f085648b49b74031805e01743d48b690c0a44dc01a828b043e3a2c7068ddb084a179c01885271b7a113c05b404f805e00d49b0861f009e3a2ca858eac809f00bc97193610c4a187c315804f2a16394475d81b3005e1094293805d055a4d8430387a9043e035c0178425014e1ddc62d81ff0a09035e2278e871d7e3ad41d485e10caa18e4a0888e8809f00bc9b7842d267d00d6017849d009e00d4216936e806b00bc9b080350c5612740ab408b9d3200e63b18e5c806b00d401c92bb006a45e401cc04f005e18142b4856d2292035a01ac04f005e00e4217803525c63a92027c02f011600d402792e31cfd013e077849d005e4dbc209804e81df022c01a802f0c0a0ebc3be856f0ad206dc9718e7f1cba53cc8c080ee811700d4017936116d24b8c6df8ddd0116397407f8eaf227e53e40fd8ea50c46392207fce5d0c3a1894077d4bb1d49022e01a802f16d24b8c6ee80f5005212749b793610c0e029c027842b1d4a022c75786291c9207fc8c5408b805e4b8c01a8b69230e3772030c7f11dba498a01ac49d005e4d8401a94f30cc900d6017849d26de15a434d802f093a00d49b780ef020e013c04593610eee1de43e480610c4a03fa083c7770ef210b43e48dc681df00bc24e936f0a9a00bc3d4826d01161274331856f0ad2041c38080ee820f1274017808b26c2041c0abc6250ff105162b4948c820f00bc04593610c0a0ebc3bd81b7260218c207fd4a11d59022e017849d26de00d430283af0efa15bc2b481b72302104c20b8dbb009e4aec6de40358cc6127401793610f5215a403f808b006a4dbc13686450882189c077d48d0dfd03ae6ed8de70eb2374201ac08b00fe1274017936126de013c01a86c901d6110431380b481d7187430f8eb91d361d6c72f4035811600bc24e804f26de00d49b08605075e06dc07594f30c3a0182075c07f0efa15bc2b48441211a4604a818eaa806b127401a8633011601fc24e802f26c20f74220404f805e181402785690ada4b6206bd13709fd022e24e802f26c21ddc3bc80390856022c31480d716d252dc2a487c901de03aca7a8eac81df1b3475640eb98c611546f440d7805e022c30283af0ef606dc98040b58d9a1b24753408b805e00e42098061893a1fe201cc49d006b4dbc017c0b5093a00d4017922900f60a8a017c061006a53cc01c80b5014e035c7368e47005e17a4228805922de222c44888b10ff603ac04581fb1cb61ddc3bc84b5096e166c3628ead07461f3a075c03529e600e405a849d100203bc07a8df5298a376a06bc061007202d424e8801014e1df43bc86cd0bbe035c71f81ff25920a0c46f8243215603ac22a8dd3120a53142de8def0eea39c436186e71ced03ae01a94f3007201fc05a849d1002029c62984430a664ba206bc0b500c21b3401a8039014e53b487e88e12592035c10394e31c79035e053803900c202d436694ed21fa23849648451093a200463190b50c1239443738e4a80c300d4a7983b1007202d424e8801014e1df43bd81b700c203ac7378ea5005e114c6ee804701ae3abc31385db0c063ac407f8e4903fe0164a6282331bee073c077808b0fe643f48ac875f1c1e0aac72e40ff81d600d406b8eaf00f63eda06bc0eb016a00d406b8e4924521a7424e826281af03ac05a80611cde114c6ee803529e63a9401c802f093a200405381ff04b653146fb4061816a1274400806108de39ba030c03529e602d424e880101ae00e4017807f006a53cc05a849d00c2110c400877922c2221c85580ff18ce03ac07f80350072041c724860f00b2492416087352966000a083c035036e4234301843681ff00d401c80b5093a2004103846f1cba20cc21b4061806a53cc01c80b5093a2004053856f18a611bc75281ff1c9248a403d8fb704ae125a01ac0b5093a200401a806108de39fa030c0351cce018473e85e3016a127401c807f087a0e9c40080a70ade1ddc22894ed1ad629ec6298887040e07fc72a8e4110661c047418e810caa1824a084061807200d4733802f016a127440080a7036e17e40308e7f0bd211448b7888b11d6041c10f81451d0203fc362917a828b1b240c64107806a399c05a80611cfe114401c802f014e17a48b78887215617e41d3877d0ef606dc11e8819002e176c30f862302ae3a147208e8324e20ab472a40ff8efa1dec30e85db153e1b7c7434061806a53cc05a849d10021b643758e86807300e401a94f31b6e078410f8e670bf202d424e8801014e1df42b78779036e11bc4828e7f1baa17a4228883b111623ac03086c50d921cf474040618efa1dec0c68e810c3a1b8c54f85da807302d401a80a70072399c6db8e7d01d639fc22886cd00c2375484b888b116203dc25b4061808202d424e88010ad21cb201cc0b5093a200401c80ff00c211bc6df40eb816a127407540618bce0ec405a849d10021dec0db88f7020e1d743ab8eb11d7a1b64030862b0cf9041e1d8877d0ade15a40db8e991d3a17fc3a891811d3d03fe01c80b5093a200406bc46f1d4900e601c80d701fe041c75340ff867a051407f8e70828b0cf41a08145226607a40bb42a39f6e098e12b937883d30be40b7817905e9))) (q (ReplayFast.packedGroup 6 0x2af4324863d0746099c7d181c113f9142e28589da8aa71cdc7e9450b83a6154c18d81312636142c0bd4553803a005c04b81d307620ed4098831b0a9a05fc2a3850b82a22abc52384b70e6e0c247bd45058e52133227ac5c30baa4c249448728899b163428142b986ba0ae225cc5cb0b860ec41d783e50c82193478a903107da412a25bc5cb0baa1d2c3a3846d87224ab2234c58b0ae110d6920866d123e229c22e42d98b16140a0e9c1d3086a042c4b582d908d205c417e8a690a661eb49448ac30516170c2ea83af076a1ca438c846d059215cc281446d8e560ec41da81a122aa14c41c89431148d11a6234896a85b325ac0e982d908d328cc233d3090f590b664b581d3021629a4186828b0b96170c2ea87ad25122b0c3948719201a1f341c892ad22aa2abc523874b0e6e11a20ebc7d10231074e16c810b0b86005c23384b70632075c1ae8281056a09b40e941d785b2119c25b83191586170c00b85d514661ca438c826d13fa075c23689da896f2b0c2e185d5096e28cc39487191466291c2e585c3003a005c135826d143644544fe81d713b607040ed8f9a896f291c2e5801d0baa0c6c1ae8383074a1ef41358ac90e8e286c88a89db096b1cd4237c30903b63f4a236c30f1db5119e16c810b0b96007494483630f860ee413581f3143644545238a99135e10d42e580170baa00844b580c9015a1504557874b0e6e3cec0ed89da85b325ac08c9267135e17542e185cb0ba22af42338ac30f920d6c3bc8385219206848aa82d90d3a3acc2c48a9888d32b0c2e185d514661ca438c83032015119e3bb85d90046005c23383810b16503a233c46712d604643dc8ac90baa170c2e585d1157a10d40858a47075e0ed42a685412742162c2818a87155e28cc389863b0b320c0c83c446792d6046408583af076a1e349234437869e433221ac435076a05dc54383af252a10da21ac177150e0ebc1da929512d6042c2e185d5075e1eb418d8434886f10dc23344358a0210d439444678f5a25aa21bc9af0216172c00e80170baa008498d817f155e276c0a88a470e96494439b83091fa606240ed8f431436099c0634435875e0ed42c584fc85730a0418a82b888670a0418a842f87020bc2216c4b112bd10ae0b581a0884f1ba40674425a28e168a01cc5810b5a131401c85cb0b86191c1ddc4c1238100e601c85850eee432201cc177084a256401c8a55034e26742c381e1077510961d883af098210e21ddc1770b860ec41d985d5076a256452a8a8f034e26748aa94812522161c51f8749150628ac39485710e6e1c6475e403982ee172c2e1801d002e0eec01c87c704da09ac2d981d303de13344e680971d9500e623380390547160c9374039a3820a8c3e283bb098200e2210c421153e19cc50044218cda19bc4fa40398ba2170c349817715162a3c53f866d1d3200e475243bba3820e8c21084c102ee005c2628a8b239616bc2c285870b060eec54791af133a29fc33680ad1ec110860bb84c112b10eee2e885c308da0eea208c5870b5d05de00b801d07ca025c1d783b1082210641f285cb0b86191c1d783b1082205dc20c86f71ded1066a2d83f7081a100c80a441182ee104421286f708321082212c3af07623bda20cc3b1075e10641cdc3e907ea3bca0bbc17707350f0601d83c088430ec41d78f7c8823170c2e583e508220ebc1d894730c8e3c32208c5c30b960f941d8842107d21042210c3af07620f942e585c31dda3bc41fa86471de51066776841388023bf2208c4010c8e3bf21ddc5850d250e6e1d883af07363bc477d83e71e050e6e1d883af07360fcc1ff901287370ec41d7901f07da40da173c779219226bc4da89bb135214dc2ca8573266a1a742c489a305ce19b425285a31196233c84d87e922e21d4436742e7936a26ec2e885c313461a4c336800285b3172c2ea815327ed0ace1c681a285470ecc1da85a70ae105de0bb83b1075e0a8a156c40527c10a8e1518eed07de3bba151c3fb07d23be20bbc40302ed0a0e2bf83c525a9096e1d883b3098607a2103c5a5219107a635a849283c31de4864417787620ebc20483f72021041e01e9350814f10d4898408781ce021a02bc057014d035e2f28642814f00b4963406186b219bc2bb878680bb4554a32404fa22e13f201ac46909ea1394378878b0aa500c60188c710c76315a018c63d0c8235ca017c62b11fd00ae018803500563a24017936100ba018472b82ad1d221d743a9804e80c31d6c3b1804f9d26187c745402b805e0174302804f055a00ac08380610a4e044c73180ef05b2193a030c02f009e00ac02e82ad05664d840538429084e1044030802f084e041c0158e6301ad055e2858e22820f00bc02e8031009e0acc15684bd0a4e10a40c140618ef2380c72d8db31caa4aec3168e3d243207fc03040ef9cca035e3b18eac8057035c25e802a81af00c406b402b809e0acc0188e0b005e01741568e5926c2181c05385270852109c2088dbb1d2e39ec015820700b612e206bce631d45013e0178031009e181489b85690ada13fa05bc75f08623a72027c02f00ba0cdc1a08f2c806300c4017805d066e0d049d94031806a00bc9b0805d055a013c3168031230a00bca859361009e18b476087ff006300bc9b0804f0c4600c2027c04f005e017415680b70062035ca8580ef01ff05e46e340ef805e) (q (ReplayFast.packedGroup 6 0xac71d8e5103ea010c21c8ea307de0bb474344398bee39940158e3b066e0cf41a084f109de05bc8c782b51f12388c17a8ec1058e30d2210cead07e2101c7438ea305f252821d8ce95067a0d0489083b11d5a0fc42038e871d4605bc95e43b18ade148c24b433f805638ec19f8e65040207d46e38e51007e453219fc02b1c7605cc6e3820503ee3ab419ace510d3e524a173ceb51d2a00ac71d83430ade0cdc2b484791bd2090422a8221192d040e08190cb066206520eac7770689074e19f8335056900e634b85fd08ed008e3bb87790f95008601080231ea211447a4402388aa115c80f4021a0a63d6c2299028802f0b9c01080170072074c25b81ad126d00861738017133212dc0ea401d8fa24bea00bc469003a008400b8023181e25f2011c01d076210842e885c30d26008c4a289710dda00e401087990871008e133802287630ec4210801d12e2008c01c81d3018a0734323931b12fa099c31c8965128a4464216c92f115214dc2d143b1884200e40e9802107621274239842c803b499c00e44398f921a8c842442b862a3fda17bc5972231007601182670856172c00e81ef0e564c6c32382f70cc910ae21585cb0baa4c6c32387448857008c01c81d304ce133401c81d30842172c2e186490856191c21c863d0c9910e6010907d03521a8c4e0442b884200e40e981a9136910861368022876b10948a741778f7220d2011d1550c8e172c2ea931b0e9e19940bb85d9002e008c1c1940f087200e40e985d10b8600741da9267205a162c3268699000610ac21081a90986267404b84b88c9b24ec0d4898285ef0c640a882f68c8f008400b8c0e8c73165c2ca8ab68c0b15dc27ac8850a6e22f221ec917270e0d121d9c577117a01821d7c6711e3505de01083b10ff21ddc3bc8039087a0ebc0bb81d30766127425d89ef151e2a4454585970cde3c6c8838a1287671ddc3bc8039087a17442e1869508420eca21ec4c3097e0ebc0bb8777151e27bc2e885c30d3229fc33986388857257c4bb867312810ece3e48eb4875f13d421e85690eee0ecc1d7860508f610aca1346058ba2170c37a869488570cdc19e85690856065227ac4f5087a1ddc2e885c30762005c1d786990c0a18e437d84c3272a193453f89ef0ce62a3a31cc6fd1d6918162e887770b861a6421094da89eb0084469443d80422c4a21cc02125a5081e870918883c31f1c9004021804207560e980398a9600e2010c69d040e008421c81d503c206b40ea82e7096e2662173c2e7025613d20f0c597075e0ed44af89550aea0de43d181ab125e24dc45485a30a6605dc94a895883ab078435c84390042165c103869d24ce07548aa843d0f4624bc45485a30a6605dc3028638899b25140d4898a887b0dfc1be8a0c8873191c10384cd087219a421e89548cd30ebc1da81ab252a24da323c207094e191c0d68a5a8c8f081c2668605887210f61c181a103c20ec41d786e3247610f2266d483094e12b453f41e989e60ad2010c1e103d2133453c8207155210e400b80210dce09b44be8a090196129c0578f56899b07840f481ad12f910e637481e085cf0ebc1da812b09990b6684d87870cc64d5a103c1e107660ebc10384bf26ad081e36e81e18c8e0b9c323843903c21de416c41e183c2081c24e83b3075e4d5c21681d283c3191c2e885c30d2616240f0442188422b3c503867115450b9e2c081e0840f191c302820684b74a742799288840f191c21c82070c8e074c12d82e7096f06a40d5895485cf1a7421c86470d82096c0e985cb0b8600741c281a91f5a06844a2848902de054c8aa84b72346259488a894f0e6e3f6c784893b0c9207fc47d425b84b619a498d9155096e0b9a334c5d50f724b9a12dc1d3126e06b44cc42078ef2081c12d466594821cd439b8ab685b30ecc1d783b509c60ac416c464da962456a323c5d10b96191a21cc5cb0ba210e4323d1070d8510b62168971094e2a7a21ccfad0c8e12242e585c307620ebc32484388c8f00e40e9817703c2163431cc99d03522562216c4a5085918461a792408b3f1844252859e8c630fe477741e983d218162c681e085930c3438c872b059107a60f481ad035624da301c125274917fe3da85e986da1a24a30425ba60e455425b41e98d6a4c3c12d8a5502ee14cc0f484bf14b615d42f4839126061ed40928a731452221449088a90b4616549568a608bdb1a1c8cf45e9893a07a2282c315074907a61d883b303d107562bc85751345074e0e98a6903aa499c4d74467a6121ca21e9c38902a20f4a0e9c1d314660e4c233896a83a711a456187190a0a26bc2348ac30afe074c1869009064a10da282c4690516170c2ea83af076a04ac28245e7a53a1bcc3cb45e386da235a285c689263107562f385e31436142c51981870b96170c00e8017073e0e8c2f6826d13b607540f7896b284e27f40e080ab1e46076c2f445ed8bce0e8c28581908bd307cc52345e78bce2b0c234c77707660ed423445e78a16170c2ea877f0e5228cc38c857f06a6074c44289210fd6062c2858a330ba2172c2e185d50bd227f41368abd13b619241878ec88bc7142c519835303a6178c56485e70f722b0c2bf90cf12421fac0c5896b0156099c4fe45e9815625aa2f1c5e30bcf142c13581908bc7142c3cc85e304d61f222f1ca3313b60c3c2e1801703aa17442e585d50f86) (ReplayFast.packedGroup 6 0x1ac74380831d460fd402987792a023944a6585bd01661d2416082e902ae427a059c06b1d0e02cc75d80831d460fd40158e3b0c1a014c2b685070a561d040b680ef005a371a059c06b1d0e020c751877b0ef215b40598e511f1a020c0448ea2816702240158e3b03f20fd41d84083810605d46e3408380a602cca808e51010601ac743860d005638ec19e8779005a0fe4a6585bd0c4a3aec077932f259903be0158e3b0efa1ddc44a889b105a239446c80d7043e1b1436386951d6902ce041806b1d0e15b476081751b8e0fe40598e230a62143c62a40b380d63a1c0ba8dc707f200ac71d802d1d82020c30685e50c660ea40d887770ef203bc728843b01ae52f407a86c5058202cc767909f1d6a20dc40387330e5e20b42dd8d7d0cd6236207ac06b1d0e0fe40158e3b005a18342f2877901ea0b1c39b81e9259a45b48b342c7a13e1ccc69141e9843e18cca5e83f9005638ec016860d0bca0ea40d887770e6e1cc49668895113620b494588e5038e19ac06b828b1d6a1b1488540f58eee1de46be87351a4102ce0158e3b0efa1ddca0e821f09de02cc73b40ef80d63a1c029877905ca0fe462e8735187d020e029802b1c76081407f406b80a600ac71d856d00d6020c0778ead03f208147288dc71f5249140bc852c81df020c19f85690ada188490185030ad215b441c84fe81071df43bd80831d4603bc07a8ead0c4217dc8d385411f410696300908c81eb020c75180ef00d63b0427794ae81df0cf40778487034503be74a81a51b8e03bc73b806b1d821df43bb80f51bd20b1c62984511d6a08ec34c87fd03d10b1e07781a51b8e03d46f4802b1c7639dc2f8803b00d63b043be856f0ad21ddc227847504761ff4756860b21da1d44362941d1d7d07a62fd94bc81eb3a5473b856f0ad2029407a845308ee2d8a0d2c0831d4605d60bc805281df39dc0418ea300a603bc756840501fd03be73b80831d4603bc6e383ff02cb48b474a40ef8c42020c75185690ada05d48a0408380d63b0419e83410ada14cc0418e7701de388c296850d1f52394417d82cf1a3610042018ead031e371a077c0831cee014c077840302ab05b46e340ef802e01ac76087571d5a18843be877b01de272c2ed40ef8bea1d4c75f40898eae3b02041c06b1d824a1c3ab8eac80f74a1c90184fa80d71f5ca49405380a6399403593cf1d821d543ad8ebf03d23a8a035ce6500561dec19b87770ef20d0475680ef0ebe52847518ebf0e8e16f41c5405380f6020c7438fa900a63ab407794a10a3a3a8a029c07b0372020c743908d0c5e014c732802b1c7601ac6e38201005a0cf41a085f50bee3afc73b841b1062447c8d28ea3227650fc17a4083802e01ec0dc877d0ef6022475686230106176a044c3d100f639940158e3b00d6371c100802d0ef60cf43bc83410ada0fe42f280891c460bd402b87f3105a3e3417c81c6811301ec17794a080f70b04732802b1c7601ac6e38201005a0cf43bc83411ca20bcc17887d71d0e3b3c41b883d105a481c20d92a71d7e3a8c17c8521038e05542f28eac80a739940158e3b00d6371c100802d067a1de41a08053058201ec0448e5105e2059403c8e871d9e20dc41e882d240e106c9538ebf1d46055417c942d1d59022619e9366810739940158e3b00d6371c1008337068217d42fb94491d7e293c14a8c3680f70cf41a082f300ee0bd2029ce65005638ec0358dc7040215b4029807b00ee3a1c71180831d8214c4163850f1885020e3bd87790895014e0298ec101064f7c743408380a63b047288e65005638ec0358dc704021df42b7877907a2186c041883d01123ecc1218e2300e237f41238ebb0c4a1b0c37484948107394430d80531d8239940158e3b00d6371c100802d0ef61de4903911f254e3a8c0418ebf083620ac85580891f66388c03885211bfa1d3c12386251d75020e27793cf1cee534475640539ca2014c732802b1c7601ac6e38201005a0b141528837107a20b444d841b1d7e069403c8e870842020a0d2ce65005638ec0358dc7040200b47288053054a20dc416841b1d7e20f444d92071c46015c21081a51d0d10866e388f3149e13bc75141a5867a01d40d241e980561dec19b8777068207a4a1a438b83d2475a17cc02b1c760a541498ebf09e63852173c01703721df43bd83f507d23ab473b86230bee176a04bc02b1c760fbc1fa83e91d2a3ab473b9165259637a40e28eb480d70cf403582e71cca00ac71d83370ad20d0497080971bd200fc70a82b503320a4c0c48b9085cf0b9c732802b1c760d0c2b783370ad20d0419f93d303ea385415a8e5105265094036864b1bd2036475a824108f6196c73b42ed8b7a1d12173ce6500560bb41c593d31d5a528400b8e950efa1dec17c8e5103725094890862d0bb637a41738ebb0bfa182436584ed1ced0be617c87631d450be60158e3b0bca0be4743819b1d760ec631294ca8717005c1768e65005638ec3be877b0ad215b42108e5103ea272c21c83b11d82187c2ed85f507150ec67288e6507623a1c21c90bd1d8110e619e83410e560bcc8b44421a84a192c17343b19cca0cf41a090ef05f2388c17a8ec1058e30fa176ce951cca00ac71d856f067a15a41a083b11ca207d421082ed1cee0fec1f38ea31d0e43bc17c87fd1c460bd47608eb508ea0b1c2288c4085db3a541d884211cca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcf43bc8341001a36f4100802d0066391c02c80390046012c75582f3058a0a944e38c4b106e20b420d8ea900c6176c3138ea700ce3a2c37e95030d460994616406788120ffc74b84ef1cd9018e3bb8c49005638c401685dd0c0217ec8b38e6d1d4a0ffc3378e8b0dfa311a025c77b067a1de41a087d70c560bc43a3403980a6000400680331c8e00ac72d8e311b7a080419e834108723aac01c87d71c3a0bc449340398002396c029800d0066391c0158e311b7a080402c802d24b639f2019c33d0342396c01987d71f52147ca758eaa806700ac7188dbd005a396c1008e7d00b6008c04687f321fa20b420d8ea9006639b42f89252806700ac3bd83370eee0d0427c8601056a1ca2011ce7d1b7a0fdc03d950b1d2d00360298001001a3a2c0158e311cb60cdc19e85690682524c0b3816f056a38340ca8e970b5a0a4c2d08cf717ae0c4c0c487d71bb63aaca128e4705e60b14672400d8dfa4bcc0158e311cb60cdc2b483410ada524c0b382b51c1a065414984fd1c1a00ac7188343066e010c96580671d4a11ac6ed8241031208845d340078ade15a42b68dd90802374a000c0530282014c0158779004600042f285df01124b5c71940018002014c00680970096008c0598039000e0164160802b00c600cc46f88e522d6481c07a80d51c7103d602c802b0ef24f7c3a485070e8238ac06ac02d011900ce30787770ef200cc3214063801a012c0118001016600e43bc873518b9001e16080b300561ddc3bc8e271c86392c0d885e5005a1b2c03186090746035c003805b11c2238c720882d11624f7c46c8e4f043e1cc494586551c921bcc34b87cf089e166c25940b3805607fc1028e2680730004011804b00a6003404b802b0eee1de401c8e351c960e8c3078059249242ac3e588df0d8a035a01cc0010046012c029802b0eee1de430480b300b2492401c90ab0012237c1d186cb25921f2c3798e32816700347218001009603e457e40638056389c01686090d96035c91f88e48073182492490ab11be1ddc3bc80d700671b149724001802e02cc011804b00a6003404b82fd00561dbc6dc8db11b8236b46d183a30366183c36585e503f2035c0cd88e111be36dc87e882d215623bc0778da700ea00cc052809b0072001c0008063038e23646d58351043e1f5c6e280d503c6091407a824304ea058c37983e31b7e17349fd815b009236d207ac76f0ef2348c685879b0d4a0e5c945887b0e0a1aa206ac351000e06cc0ee82cd04fa0354a8486aa81ab195c32a80d4807300ac6d681f90c1e035c46f90ab24920b049ef8dc5242636ac1d18569236a05c42d64033805636b43be856f0ad21ddc6d28033038a23646df821f0de600e434a40ef848e017c33340b3867a4cf2011c0651d16014c0068e4700960e8c0a283a3005638c401191b50d8a166c0bc8dbd01f2016463e90c30fe9012e032800d0056012c7188e8b1c8e02cc0bc807b1b7a53940fb80f9005a3aac30c81711c3902ce7458e9707f610241898e6d101e36f2025c05300960e8c0a2404b82f2012c27780998132102c1fe8db48133534c6dc404ba3060264205804a812f0e8c3738022811300ac2f285e11c6d01aea6e840b081a3a22006c06b067a068c19e800d05ca0682041d49b1dd501ae03587f880f7460c7458dbd07e639f2035c2632451019e2b4856d222d019603286210ad215b403d90ef29250196029864f0dbe1bdc3fc40538112014c19f806527e1014e04480831d5a014c0158e3b02ea371c0fb833480cb02240418ead00a600ac71d80651072188c72881f701fd019600b806b1d0e020c756808900a617dc8c78ec10c2e0cfc70a802b1c761df43bd856d1d4614a4284809700ca2a0444c85db23ea188c72881f700ce371c0b68e23059e450a04bcea301063ab40358e8707ee0fbc6e380a71d29022604480831d5a01ac74387790ada025c07780b31d460fdc1f78dc71d2a465c157864f28fa132c29485391b2902ce0418ead00d63a1c04480ef0bee1de42b6918f1d8202cc71185310a1e31ba077ce7707ce0fa474a922d1d45025e04480831d5a01ac74380530ada025c30f93cf01de0ba40ab852a812f02240418ead00d63a1c2b680970a5214c4059c16f1b8e0fcc0b2409780a601ac74380831d5a02240598ec1012e03d4751833d06821cd462182fb0c46055e41c815681eb388c760833d06820b9c72882fb059e310a04bc08901063ab40358e8700a61a7c72887351d9e20dc41680f51d460fdc04b8dc681eb02240358e8700a603d40abc179149d03d601580f51c7502ce0418ead0a0e03bc0598ec081eb13bc2788ebf0bde3852077c77b0ef2187c3a240b380d63a1c02985090a1e3a8c0b88e2281131de4044850701663944a7394c918b902ce00b80831d5a02cc75d861d0112141c0358e87005638ec3be877b0ef2272c62e85db0bba17dc73b90c5106e3b3c160873f0e9e3b02059c0831d5a01ac743869d01de3eea044c0831d5a01ac743805318aa02cc75d861300ca227440380891ca2019c0f280ef848615bc3bc82530df6124a044c56d011101963a083d71ca2019434f8e228167005c62a80831d5a01ac7438053005638ec3be877b0ada18744e585db0bba17dc73b90c5112a1d0472880898d3e5404298408381063a8c0448053005638ec05981f9040a39440f38dc68167) (ReplayFast.packedGroup 6 0x2b2a157c9730e32251a152c38306c643620b2c58302c90a562e985c5037606dca1986930481099648f8923109a1fb4a158327072d098e84a917484b30a8c4cf4257837206f41c34253936e19bc4c24247837206f4217423f930a02bc4cf421b8eee0dbc86c40cb802a007c0639257019507f62e285d703fa1ddc23341fd8b8a00540dd801b037a007c05b834506de475a0f7c7d121fd07a64f487191405079e33c87b106620cec87f85670cc10796392889683c702bc0568bb883bb2e1439a8b4c838f428458a8b1b0cda2c720e2c8a910d106c61cd8eec8193006400780c8834b0f6c9774163826216720a0c1411a66058c68981ad169d066e1c88fad00f611148654197871a005a0a0c1631a264a446738349028234ec2a5858714920c342d787cb25124adc08d88af1a5e054c04b41418a96435c69c8b4f14920e447d681a1246a05240318c872536026c01181931a5249dc0a0417586921c8a017c02f0f5d059625e85b082b70d842c3823702b606520b1c38306c229240afc1a3246a019a0add47701ea472a0acc3db0a55055e22293d8829f122406741458f7e0e143d740178346005c0d04141a20e32da09cc7b706d21e4a07fc5850f5e00bc3d840258d7a1aec0124093812a024c01140f58136011400b40ef83460cc40cb40878b0a0dbc0ca8237256e068c0d0809b002d00be31290ff0cb200ba02ac6590c4e0092014c0550052021a069c74b1da61d1200bc01701a5037e00b813881af005c7ca40d5802e4d4a05bc01726b502ce00b815e8133005c0a7407d802e01f204bc01727cd023600b86b08117005c9804089802e4f6a041c017275901ee00b91d080df005c06f406b802e4cca033c017262d018e00b90b280b3005c95a4057802e4432029c0170cf5012e00b91108077005c10d4039802e1e52019c01708c500be00b914a804b005c2ed4023802e0092006c7c90231001e021806f082e0f8c97b83ce8003014c000800d000e00bc019950b00ca00ac19b833d0ef20d0401c803b0fae147c179816f013213c415a84ef004630d40258c3d1872102c39f8e92807700e419e834105e252cc01d84ef00ae3a4c1fe8e7480af015c1fe94a480af13bca51403b80720cf41a082f12966467201cc341230618cc04184ef067a05bc178919d0ef215043a44033800200340178065000e0cf40d0854b02d615a419b819522f900be0008033005e00340038039292653a48ce403980560d0419b82b50ef60cf43bb87290b7a4dd40d0403380020034003802f09e60cf491a920d233900be0008007005e096412b849a805f0d0419e862f287e4af2003c00d00021df401981b9000e527ca5f802f00cd00d690682f503d5001e0038033037200340008053005600e47178e591cd6019c846803b0fe6527c3eb8e1b00ae00d46dd403b805638bc01d8e59040617943bb90fd105a1f8497681c700c617ec74c91f90ce219cc02c8e88807300cc00680010072019e3bd87790ada3e34a4f40598dfa35e201cc00d000200ac01c87631c5100e60198007001a000402981b9211a00d43b185dd1ca636cc01d82050072016437986fd0dce397472b8e5f08a218248764059807600e42ee87771af24fa472f86090eba42d48768e6111c217ec4168e5d0ce64bb201cc6c527d2397c363875d1cba17ec73040078002003401980070e2652fa003c1b9000e3964a568e61080242343008e52800f1d8c00340359f5244cc0ac92d12299001e01c8035037200ac7178e9d04060164a5494990c5e423424285fb1d363a6430486c70caa019c478882d038a5094003406780da1ab412181ee80b3005c0dc877d0ef618042ed862d293d00e60dc840d07f2101474e8e7b034a39aa01ac1b91b76370c1fa84011b6e06946da4033801a0004029802b06860cdc1a0806500ce00cc035805900f600e40458dad1b76370c2008db50c0213e401a8113056a36a46df8da504820222045c02b068615bc19b8569068215b420684051c5e3a74735860109f200d408982b51c163a641208dd901130a4c1108c2680f739642068db280b336c42068e44807300ac1a083370e260adc032833d007236b46dd829507ea012c6db87d705e236ac1618c34807300ac1a083370e260adc032840d07f238bc73d802d00c6106c01c882b0fae42ac4018e1a80670034000802b00ce0194029807b011a1b1437986fd0dce022c2ef80331cb238a46d98e3d1cae397c218808900b24b2428d84f91bda23846e88e5321fa20b402291b28067022c2b78569016e1d8c27c8e891cd611d4019408d80a61ddc3bc87c9001a00040328c5900f61ddc62d877d0ad216b425e8c530cda022c34982e10bf6224a03dc00d000200ac032807a8113183c06b88df22d642ac2f2805f01de492472f82c5058608fc75c8e1f0fae3a02032c02b0112019471440898056080c0fe8e2680f70cdc1a082b5186e02240114067801a000401583370ad21ddc1a0856d00ce524c0b382b500f6527a044c77b0ad21ddc2b687290c0213f203dd1d509f9019e00094bf0019019610181f91c79018e72c82951d3900e61a0833d05e6396472280391d3d012e6e2802b1b5a36cc19e83411b620bcc01cc1f525850036032800c8067114462940238056008c7148e37052e37fa011ce11052a0a64701400d802e00ac71880011cb6014c3be83430ef6)) (q (ReplayFast.packedGroup 6 0x75406a80b7037a06dc24a8137092a25442e285d7128e1ca415781bb061a398420d41bb928e25cc2ce93b50af610ec49e40b784b225b40ea897301aa25442e985c5002a06ec00d801f06620cdc0fd8695127a09d43378495016e251c0fe894b06ea41c20fec94712a225cc12b9071072a07f4157900683f7075406a836b0929035612c896d03aa098c1d0839d01aa251c49c81fb04ce250c185849b12f10c2e2e985cd03721e6436186a321b2091e2878e5f03ea392a0fdc96d12e6174c2e28695127a19bc0e0851b21b103561ce83a112da07544b985d30b8a06e400a81bb0036007c0fd8695127a19bc06a851b1cba39240fa893883f70e741d0896d0ba6173400a81bb0036007c1338943093625e436186a303f6397c06a41fb928624e40de81b7056a25b42e985cd0f321a8c361830b03b607d40fd894b1dae059c123430b837200540dd801b003e392c06a426384c60d749f542639272251c12c896d0b9a1714324863d061e401212cc1d504b209b449c893d04c60c2c4a381c1128e17142eb81b70e520abc1878fa486170964152c35d067d098e12c826d127a24e4135894303720e641cf83a304c607044a383151296076c72890d884c7143486c40cb86ce04a4065924c84b307541858943127225cc4a8849504b2259c2bb82a506ea098a12cc951062225cc1a7929312f222bc12c89608b3b25cc4a382af08ab0c3421b430b83aa12544a88377048625cc49c826f018a256c2bd82a592e60c4421b9309055d0a7e0dd81b706d60902131d155129507560ea829f127200540db801f04c60a944a8859d06da0da41b7893d018e251c499830b03823c940d580b112ce256c3e084548b3b1ddc86c829f054a25440ea8939071a0b3c1c489431296076c4a589790b9a06e42eb83110e8e1cd47e941d5837606f42ce8363073207522cec2630fbe0a7c4b389510356424c499456d8f5222ca2b3c58f0f2d14c62a185ac8a5b135c81642e5a5120b9427990d68a5315dc38c890b1109148e18c87488a3f042c0c544fb86f64e32166c589059907962a081e487370fdc1cd42ad87fa0ab210dc09109f5079e3da81e6810f086c043442b870210aa28ec58f0d1905060a08be88a3700ac719450f805638d2286c02b1c750a361bd90b683bf0d5c14641b38366077a1dec37b0779142e1bd938481c30dec070450986a2511227fc5990dc113ee3148b8c89db0d443c144cd86b24e4a25cc36d0d0112de1b18385005d056626a853f02b100be3dc802f02ed12ce2bb8b070aee15e45d081ad24ce314207fc7b701fd11a61818468892b254449982e70929126e0dd81bd0ef20e141a2438f871e0d12234c27d2885098e14f826312f2424c1528951126611a43db84958356259a234c951126606ac9f2896684c70a7c8498933054a25444b6846906f20d3414f838d0712250c4a5830704c64772234c29f054a25448498933069a4ab48aa89611296118e18388ae887703144ad429f88d2086c1c4843b054a125453284690436118c512829f12520e341c88a0f14ea0bdc53592a90965118e9848468853f216c24d871308761254234821b053e118c951919e88c710ec152849514ca11a410d866308c50a7e1528a3b04fa11a4944810b096603144f5835106060a7a259c28b054a28ec21d8a6508d20dbc2c981b9003e295c9a584a704d21a24507919f0dfa272418e8303268d126e234836f0b26007c3cb849b280e142a24dc4690b260dbc3cb866308760a9424a8a650436118e53584b1071a0e44231449588d2086c1b9843b035a0e341c48391251e28bc50b8a43158a0d2417f827d22ea21ec39a938488d30a9421d846791ce06b4950446394ea283c53584578b2e3c6a179c36f0b26179a11fc2f3047d11562c2868709964c4c23e84ef0f1d114e0578f9888a329ac50786a314e910ee21d87c50fbe112e88382768877161493542a58eee0a9221cd2890b0a48dc94e4431930e26c435189bc885f0d341cb442185ce2afa19fc31b067d106e1b990d887631314793438b861a0c1c51142fb8dea0902179c0ab015a27c2173c2fb05ce15141c985cd0bae45540a987470a5a159417943878f9647fa17dc46d05cf0bec17387bb07150b9e1d88007034e0e1c2e985c50d2a17342eb91550e960b9c49e896d12c21cdc337800287af152c8e043b1800e0bec0d38387059e0e448aa81a106ca04ec1738961055e251c39b881126fe231a1c5c5cd0bae45543a59306870f001c0d389728687152c15143418fda45d217dd15505f50cfe0de81b726f90cd61a688ae85f70bec18382e685f7001c0d38979000e069c1bc82fb209a2582189c54f07c50bee003834d06f2220a17cc58105eb152c179c5af05e34a5c2d642599e4e4a5c8ff41638f764c0a003c00702c626ac0d6893282c7152c2c091550b9a175c3a5839327ca16b494b85810b5a4eac7d6400782a626dc8aa8163135615dc178898f037a06dc12c871302620af419b85410b9a17147da8501000e05f212cc577060e0dd421b4163936e15140b1857b04b1058e8aa898f060e26dc1ba82f102c61c4c21b42f1a2aa263c18389b706ea2634161843685df150c2d942e79296069c4c742cb8ee6084c35182ca85cb1edc94e42cf8ef20e4486c42cd89924ce2163c7351495094e0d48252858b1f1c82342c38e3226da15bca350e32) (q (ReplayFast.packedGroup 6 0x12844ab4283874e0eac141443b8b0a1f2a218c58706d6209407a819488430d3c2bd83c4883b0eb41d4841c87b30f64826441d8e6641342cc83d8878b0e9c1d584a90cda0f14920441b84ba22dc2894417a31219cc1f2c91f114e11821ccca59071629b21cac15b137d0e2e1d383ab09520a0a19fc5870b610c4e3e283630b0a0e0ca3b83a502e216ba185c3ad07521ccc28c42e7a126265a16fc3ad07521cfc28c42cf920e1da2163c583098d0b0e09589b2856f0f6c4d342af8892015a152c57f0af6268214fc66d25a90a0e3368282852b0e9c1d4841d0852404a132c10b02f9098e3df85ae80971634025850284bf0dec90b425d87560eb44394259878615342c4812b252a06ec89784d909ae014c05d80930c8a110a12bc0751f41095630f864923ee1d1c37c87b0816702cc0d0425386960e5a123c577102e453a081c1030ae1001e1c283630b1e001a017c4bd23d5001e003802e847f001c25b40f5800e03d2049c007012501560038054804b001c012419b800e066a0cbc007032d005e003801681ff001c07f415f800e057a0adc00702b508e6003945283fb001c38740d7800e035a0fdc007298102ce00380b28133001c04c407d800e01f204bc007012d0236003808c8117001c0454089800e0222041c007010507a6003940e80f7001c03d406f800e01ba035c00700d5019e003806680b3001c02c4057800e015a029c00700a5012e003804a80c7001c0314039800e00e2019c0070065008e003802283770b342b5910883730cc40d041b786fe42a209bc4c5238103ae092930281971be4a1c40c79daa031c7f181f71e25031e10281f91dc502de27681bb2502099205ac21327f1007e33991e52311005635a92a4800f007c00380b504da032c1d0839d0de6005486c85690ade0004166934a802b001c06586fd0de61b9c05a87bd073a0e8437c83a304da02dc2e680150bae007c06390d90ad215bc00084791dce08fc3a280ea819702d41c18007016e17342eb81b727de068406581a9026e06e44bf89bd2636455493289a50e9e263c4c6873f03ab07047e341b987060d84a4490d90ad205a40ca4137816e032c0d48007016a09b41c189c3130a0d840fd94888197001c05a826d0ba617342e285d7019648049af40cb816a0e0c00380cb06c2484409b9488819702d41c181d5000e09b40d093ef0ba6171400a81b7003e031c0658ad5158a278c4de84c502ca16cc552869902de468c12a40cb800e02d41368015003e031c0ea80b704d606dc0dc835d019627144c38a0b0156070479941b9870643641d2856923e204de09b89d6819709b42e285d7036e0e7c1ae80cb135625fc4c681650e520704161823f1e5d032e05580cb03724f9451741b984260dfc3b981df1e89032e2b9857f23e22afa05ac0b7016a119c78580b7019606b48838a0f000e07a49818a7522aa28ec2e681b90bae29743a7873f1fd2076c4e440cb816a07f44fc81e9000e02dc2e685d7036e119c0658a2f04721adc1c689d7158a4ab40e0874515561ccc7e3423984de07f605a80b72226119a0f4c0b503aa001c37387cd0b9a175c236933522aa1d2a0dec5870b5a1bf420840b5800e01962c0801ba7ca152c37e85ac800f02dc0ea85c50bae001c565801b14d606b40d38ab91362161c9489155056e1ca4524838b06ea10dc2bd929b0256152c54d850108d616b200dc1d5000e2b2c05b85d700362ae493389b128ee45540a98a49156248cc0a28ad10b7e24a484d8811054a0ada00dc1a924ce26c2003c00703aa006c05b806514de06b4889842080cb048c00dc00726360e0c8aa910703aa292c4ef85cd0372175c50f827303b60d7c24d90d915aa1d141638e4e800f07a405a8065016e075400d81a7000e0dac16787ca803702d403280b703aa174c2e29107141e006c1b580c50d26295c14f866d0af6029443882cf14e9006e0329107141e07a405a80b703aa119c4ca835b037a006c4ca857f22aa0a5452b83310cda02b443892ad03fa29d200dc5cd0036160c25e82a308e63d0418941bd8ba617340de869d0d8609747598779059e295c91e823924bd07f62e685d727ed07a603280b703aa07a423382e7132a0d6c88382470d3a07f2123c0cf08a207f6759816514ad07a688980b483770c341a7907122c60c9441f40b58246019605b81d50ba6171403283a106c20d7c34a9107016a3eb4067848903760464258825320bd06ee2c09224816b0d7c00a801f06c2031c1ae85c50ba61a540dd80b5023106ee2e285d702ca1ca411f8f631ec219bc0f440b58ba6173436185c50d2a094c84281a90861019688382730706436400085d30b9a441c24d86c3016e07542e2821f00ca278c4e286a3016a3abc349823b0976377c07b8e8e816b143c1f2856f0cda43c44e88e710976124c74782df01690196883838321b2126c000856f0ad2174c2e686c303aa06e40fd8065048e07f40dd866d0d92095c55286a31429095e2b785690976124c23a82df1d1507f62e985c5037206dc349823b097611dc24982df082e3b2a0fdc3a3026d06ee28d8e4903ea39720aac4c123d103562a7841e816f02dc06a895107320e7c1d18939026f06e486c8e510a1a06840fb815481ab02dc12c81d501aa0dd41bb83791296250c4bc8fad2486097c174914481ab25b41c98495261206ea05bc25912da) (ReplayFast.packedGroup 6 0x5c47104295824a0b2449a4199802e066211fd155132106060928935024a005c4d68577137215d44d08595075a0ea41648997030204ec28990f51256001c0a889bf229e26420c0c125002e26b42bb89b90592265c2ba89a1077226cc2588507074e0eb41d4823f1ef222ec45082e7133615341e1901f2056001c14a8523030108fe00b89ad0aee26e42b98733047e26fa164c017024a06660d689ac824b064c84983c5076204ac93381990b2a103c4a9895d07ca12944b79155129a00bc4bd9303072204949db82c912910f961d383ab0b46155446583e5127d103e2ca83b1074e0eac0d68a59094e168c2aa88cb13da0f96452836b24f6116a0ccd26702560f141d8801712d22a5c00b8a670b1a06641ec8673222627ea1ecc3a707560f94a2e4199802e0294057819906d627ea017c599075a0ea401743c592ea2a84095801715820f1447a81ad14e10f1600b8ac10aea165425383a7075a0ea41d580a508b6228c45a8513027606b4a3b8a708763005c2bb857b152d0e661d383ab082d064e84881930662020a0ced267002e0e9c1d4909103264a6c199833101764e3c03e80232486067403a80690f9a4074780846b01f240fa1c3c38301050a0e141902c867f1c4c0f8415f86de057a141c4d900f509962c5823e82bf0e0c0af425b83b60b5a0ded24321d64a2407a8fac82ab0cfc194841c805f0df439f83d8802f005c12d8265132e00bc53b81bd14be055452991132522152c84989ed144e10448e08a710f761274536853905ce13b484d889e84cb00bc00b825b14ee06f40aa854b21ae12541518a710732254a12dc02f04b60e544df85811ebe152c1d8854b093a4f941c3828304c90e562c087bf0b620c2c8a842dd875a0ea416e430b8912472a12dc02f030e096c3df839484b7161c2d7858704b616c42c3917709e213cc98483a707520a9451c8ad70e3239cc80c847f09c50a962c391770ef2454424084e2805f00bc1e282a5037a51dc0ad813b134e0c2c87a892b220e4f2c4c443c5802e0f141be915514790f1600b81bd14be055423b8a52854b06f42cc815b134d00be0c2801702aa0eb41d4841b08ca166439982a514a6103c52c85390afe144453890f512561f7c5369119005e2842152c465030e0614a3b813b078a152c2b985ad097a0a92232c41b037a0d0c549441b837a06142be840f083616042a585ad058616bc24e8ab50f8e0a0c559441b881e0f1409d9476881f06f400b815514a6297c29c833e878b1dcc1d683ab0b3222e4185433f8ee60eb41d483ab0b321ccc46142e7874e0ea420741bd8a7a06f2172c583099616b2132c2a3154d06f6132815b002e254c151801714b209949488a27037a29b41738a710af60b92173c01704ca061c17342e586aa0f12132c2a3002e05541d383ab054a0b9420d931b132e294c52c84a3015a116c0a992ad255e228c455838d01a2214c406882714220cfc9fc80fb064601fc132818a8837005c98d846d14ed0ec61618ad6870f1f1c3df8ad2867f0ec453642e5802e4c6c4a942c38b0a1f142d742a58ae616bc00b82a50f8a265c2be8a58854b0a944dc857d1541044e1d683a90835005e00b84b6816f14f41514017816e126c00b839302261b141618aa706f211dc5499093070d0b0e089815500021b1405b83930546059422287cb09c64a22089c587016e005c0898ad324fe2a9a089c49b05861dfc00b815506f2152c23b91bd05ca132c54991f308ca4a6c300811285cb02dc1c987cb23fe2aca161c18705ca0cfc56682c325110cfe05b849b09960cfc3e08ad706f211e219fc4cb067d0b9600b8a9d15421f0490840b7802e0d0c25b80b705ca2a8205bc4b70686005c27e8343002e140c4f984b7261228b438c834f098e19bc05b4503a22612da27ec4431539131e25b8343002e0c349488a2c896f0d0c00b89a1034e2572250cfad092244b224dc155002e0d0c53e446180ae008c1e584fc805f11142c1931101ca4c5401786bf2556149422ec0010ae111660c983910105005e00b854b08c2019422e91bd093a0e9c1d590d7159a15ec9488a37110a247c453845908b619cc052882513fd117600b806508b912563dd86b50f56131498585ab238618ac94c44618a96005c230849b15a61f0424a85b28937005c0aa8379092a019454484771e4e2aca24ac4c5002e11844b781a7212626ca23ccf27156a11de29c841c88cf4abc0a984d50fb5118600b8065159a25bc0d389b3220e287493b911313fd114e2c2845288bb26cc0d3896e88a71f042d742dd84ba0b720a3c719061a051a221c7bb2421051e2bd8436802f005c0a381550886266c250814f137e441c4c486a30c761b5447c909927da3c5c4c892b3134d114631d90e527d9053e0a78fac8887424c00b4421a1d64adc94480b9032f046c04c40178842051c4dc801702aa2a342508197222628120cbc3a70ce211740578974802f10840a389b9114622ac84c8851002e281433891071442114c4ba40178b0e0dac41280b9032a02fc0cb801714420e441c48ad727da2932210c155074e0eac336857b069e4904210891f114e110c22c4147834e051c2288fad050625d40a7c7b7029e4a320a3c1a712f6069c2be818502aa0eb41d5877312ae12848aa8283129a25d40a389630b32158c2df4147a55e054c0a3440f8c76103a228c1550887)))) (q (q (ReplayFast.packedGroup 6 0x7c05c87c328f502e600f838306c62c5c3cc83a503e649942918b4b16762c04a3a873503a9007e0cc8b59003e2de405c817116fd02e60cc879901721f2c00f82b88173007c9f28b78803f06645ac801f16fa042405c8b7e8333007c1c1835f04ce2c045958199239651dc068813b067a2dfc8a881450f7e1a7439583a505fa0ba219ed1cb003e099c5958b0107061e6419e83a322aa01745a5926109690cf69f28198865b076c7f44199803e099c5958b0104da2dec1c1821f16fa2de419683a303322dfc31e91551696244c18481db049b3f349ea86490be617d42fb85f91f9e3f447e48f910cda1c641e0419996f20cb41d1801f04da2dec5be826716562c0417b86a306fe24a4495892d0332426c432885916de031457488110e260cf459d91551696076c180827d049a0b44068813b23590cf61c182bf01050cb600f826716562c041af8383074a0bf41968b7f24863eb406793070276034434e872b05d30ba43c88b4a865b0e0c00f835f04ce2cac580859703e649945a58f87167506662cb924a803f2df40cc8123003e0ae60328b78803f2d6458b8577021206ac5bf8ae906f2007c59d825d8e32115200fc359003e084c12e4199962e2df419e8b7b0332472c0ad80d115d2231448b891f10a61fa415c8b7f22a21efc34e832c857302d412e4199962e2df419e8b7b16f2018448b891f2132214c430884d05722dfc9218fad027603440cc83a1074645545a591071656084c1bd824f07161a7459d9335060609f4a17438b84260d641c5801f15d10e2e0c283590ee2084c266837b037e1aa413d80d7056906665be8b1706b20cf45bd866f00c2245c84c82b916fe3eb448f87e9109a033c882869d16561b4c8d5849d094a12ac052848f03322dba19ecb7d162e0d641358b2b04260cf40ad82c515d22dbc33980b1044e213448f92d4867b0cf41c583a322aa1e64580826b16562d2c3a4873507330c240ed80771fa50e2e5bc826b16fa0e0c9328b3b048e2d2c18c81f306664f1a03bd26103d601dc8d6433da7de2dfa196c66f11fa1b4424e863b0b66153c5b242a58b0e1efc91282a508210c2e9f6825c85670e3415981a1029201ba059c8c52176094a022c587046e065402283890e9a02ca094d28901ea43aa084d1551696441c59581ab15d20d3c8898b170426007c59d82ff22ea4a6c22c887d014a2dbc42486731f31007e9269259014a007c5b740b983562ba404c830b1675026609990b9249a04a42b280b900fa068419c810901310ca60d5842115d10c2e123915516950b9e1b680fe85bf1f7c5bd42dd8b1e07c422286910ae244e49cf42c98ef214b42c480250d1e0f24185917e85730bdc12e42b78d121ddc0f88445097e44e47eb425da20e2caa12cc7bf2209073e0e7832f0ad906668a98b6482e3441c59591551696053c5be83070a9605c40b18b7a82e30d3c8ba887d213649041518b6e82ab140426b9434805f21844298375005d046e3da85e2805f076c9de4017805e005c0d581a912a6046c017801703520e0c4bd802f002e06a40aa92ad12c5055601780170af214dc0aa411ba48604ec0178017035206ac2bc818512a6455498d894d12c61cdc29b859503320b744ba87b9249e05c475040398b1600e43c74017802e25a400b811b14ce069c017411b802e00bc12e857f158215f454b811b280a2ab208dc01704b2005c12e811b158e15442df892b21ea0ae212ec01702362b1c3b9802f030a0adc12e88b726360ae4556403587060c64958815103e605ec199826b00d200d498242b9802e046c56383830342455409d82df14890ade00b811b158e166498d8aac8237005c08d8ac104ca0ada0f3c6af03cd055e1e483cb004a0a0c04481572669046e00b811b056f299c01781a712d1046e00b811b12d109668aa8a448237005c2368aad005e45549218a4502761cdc9f79107157628641c5837b152e046c51890cf047f09f418190d08237005c2368aad22aa29149f78abb0636046a0ccc02f0afe1dc40c283ad07520eac444411ba48604ec7d680d1005e005c8c68a190236245c40888c50e26037c4fd411b8e6e005c429886101c2076c4ec402f8236005c4d6926714ce0964560802f152e0ec494d9113014a0662017c259002e046c4d6802f047e2ab49338539150a06044b482958fa6046212cc0170236424c4d6423f8236005c78589ac834b12ec9b6411b823600bc29d85371336269c15b84d50a8d030626a81a5088a442407a9152817702ec0608022833b0f84295411b805e3c2c29b811a8303132412c411b92c606b40c0411587ba014a077c09b02fa045401e8022813b13542c6819f034603bc02c833d0139044e10981b6805f00bc089823f02363c2c0ce8a930aee444c94d80a5073227da0cec77f033a258a147c7130571046e08d8113005e0a3c0959289263629c2147d0931569046e11f8113005e06b44b192af02364a244ba411b824e046a11fc113005e005c7858aac8237046c03d419987b219cc4fd4181a4ce297a0aec7af0f661ad43e94125851e4622090c4dd02ba04848ab4113926a044c0cc8996822700bc98d89a6805f005c1d683a9024a26b42ca802f137e490c8aa813b1322144c08988bf06520cb4435873705aa0c244c0402f824a00bc11f4113824a0a544cb8181002e26b42ca81130ee226e43dc924f1d42) (q (ReplayFast.packedGroup 6 0x310c39a8c6e816b06b40d38c1280c704dc03280630206328c6cb81771aae05146cd8199239645540688d3128fe02d20a2c06302ee355c0818ca3003e05c460b8137028a096466a414581564e4493e8cff028a1cac8a8869d28ee455409d88571a6105de0318171182e069c00f4171a4ce018c0818ca3026e4a4467f83511b2e355c8aa8d3106ea0bfc0b88d9b04a621ec88382cb19a905c69488cff22aa34c417f827d06ea3eb492180d10276094c43d885310c20b5439593350d3a477c0cc413780c601fe6c9801f026e499c03f410382e209b40b8826700c6365c00f810302e205dc6cd8cd528ee455409d8d3118da4fb439a81db061206569e0892a82ef0d7c3bc838522a21efc0a282a504da099c0f9934303da305c6cb8cd518da47dc69892330c7a076c3888165247a360c0568f3882e3018c6ab801f020600640d38c1680ff018c6c9807f003d040e031801f0206364c05f81378352305a081cd9300ff06b46ab4063a20e05c41a18063026e05c41c191cb22aa0e5402e807f19a634bc6cc873524c231ac18481db1fd20e8c7e9407f82e204dc1c18177030e0e5402e91550afe007c03f82f30d2e040c00183e107ba49dc4388ca480ff007c0b8813702ee0e541ad8195032e0d7c03f83a327c901fe09b838302e2472c0bb80dd01a248d48aa801f0b02152c02b80d50b5a060c000849d090601fc06c85710a02197c38983451022084448b891f10a6202c9fc80fb015a33320cbc35f239603448aa838306b60c6c9329261032a065c04180d7057e072c38981d31022247c3f482b9048200f40c18ecb0a9e440a15cc6630b02152c2d6849d1fcd065e618832918bd06566c2947918dd05de8838171026e05dc0ad82c522aa2f1460a8be5067a3064351840f27da24ac496886510b20ef45cd417782e204dc00f815b18120ba418f8c14826f441c09b406380ca05c200cc587026a0dac03181950032065a09bc1710a9605c409b908b02e2007c0bb82b9034e305215cc01f06860d3c0d38bc5181249048aa892317ca1fb411fc30722e905de0b8801f1aaa422c5f98177068635220bbc35b264618f4626417182ee0e4c883817082ef441c11f8411003e069c6098cd12226328493b8176847f10440d6801e83ab0e4409a8082831b0f0c0c641b383660b4a0abc779205a1364296839102ad05c600f841102e233449338c130afe0d6c0ea8ca1042602ac15c82c91b2a49dc6bf9155097e34b43a49431083633f4181823e883734b4668831b18d2126423742c9870645549218fad1a5a04ec06887bd261e4994983869d19fa1cac42b42b9815636444628255a3c624320eac26d03a908fe13e88850a16245a0eac1d5001a007a0ead26718260d6c668801f04da45546c8891303aa35fc8aa8d2d06f61de41af838306b615fc0c28771047e33f413e88850572245a11fc38301064554696826d1b221de418d82bf059214b4393933518d2095489e41d5a64618f46344177832635fa0b8c01f0aee06a49338bc5070605dc5d88213047e05c460c915503462f94068914f125a21640ea4171870645547d687bd17ca4c3c068926506f61a7448c8170847f2ec460a84b100c219bc48f87e91fce2e6a0bbc26d07062f142bb8c15047e30643e482f724ca05dc494423f803e305425885770ef23eb411f8383246a15dc04180dd0186015c2c4902d0796457c9cf84bb0cc62ffc31d87810e261c642808bd52346037a11fcbc522aa2f941bd8fad01a2490c09d8c15181219b4185869d266a1cac20d8bd5047e05c220dc31b01be1c4c5cd863d0f01105e253866d08ad104600f8d53198206a45f98417191e49dc208419b8b221de40cd4417803e354c0d4911317e510460c98d48881f500c60c43e58c7a0c3c3b642b9a05a0ae43544231845208c41a243e199ae1cd465943dd9b0a1cd469242f385e602bc0568bb085e7326c0558c08817f0e0c05f8082820719b43378c9a817f049c05f88f4817711142c1800105e6040c0ca8fbd0176038c8e943c391d60f0a1e2c3c5105501ae0359306802f005ca2a43d9802e1f8a0d9c01703650f1600b87d48787005c43a43c1802e16ea1d8c01711a90eb627d887a87570f1c28040a981a202a2022c36b00890ea626f902c874f3dbc6b8438b8cda117a174c26d176249dc174433d8f7e059218fd1cb01a20c7c60c82e906531a8c185431fa39603448a887bf0d3a0c2c8828bc4861719b4254891b0da60c8c18f90a485e7111427182a28147113405142e9a20e2f1216fc27d1f1d0ae632f936485431d943639170841b0a1406941d584be2e6a0ccd10719a905de84d8171910a2f52094c845041902e642c825e803f007c05c8b7f24863eb40948ae9029e2de40b881ab16b105c605c8b7f04ca007a084c3910eee0d8c0bb87b925ce098494293068173007c05c831316b20de4084905d16f645545a58307061624c43f68397069a0d24574928f1675042600f80b906262d641bc8b17069645545a58307072e21ec84c830b05bd02e600f8b79017204241948b58821302e45bc826d04ce2dec5808b2b0c7a1a8c17b892d0fd21b54368849d094a12ac3318b6f264a2d9205ccb79003e02e45ac81ab15d24a3c59d830d003e02e45ac81ab15d24a24085928f16762c5c1a58379072e21f442d81090e260bcc091410986960a840e08b008173) (ReplayFast.packedGroup 6 0x2fe42c78563049207ba0acc44506fe15dc0ac835917ee12fc9ce80c101162fcc2a7904d07960b6449443d381f203c478f92051ee109262b48bf683b30dfc14092b107a64c14068872b03b21e84853824888b7116c68645698cc60c422a8c537084a4f2a02ac6630b2e2d7458886a304263c6c0db849d01a201522a7c07b25490566337831081834bdc00084bb0182056222ac5370e6612021e4c5970d4619c4446408b8d661114235808b00a60f249ab434b85ee05042df8c14811b163c0469406824b04941a581ad16410d2e0d6812503564c2456e428d8b1e1a4415b81ee824b06b41468125069606f4210915516862c3422a8b34869706ac56f4125851a06b40d58adf1682064c8aa8b39166a0c1c092911316190a360d6828d07260d2ca43827682e31ddc0b8434ba51e07341bb83930a9e06ac8aa8adb15da2b841a58551060e115411f80b515e221ec43f88810b2a14dc39b8fad10a61f9c454876b01a2477c36585a28a9f4a3c07581ab22aa153c56d45658a6e02d22b1c58f06d24e8c97c9407014202342aec03d23b10a36984828c8aa311b4959854f95e21154570428d835a15441a781ab22aa2b842a7806700c60c1c1c9859b115e2bc407587d30519153e0d5915515c22b6c22a854f15e115460d58aee8a9f0e441c9860304e904163bc8391019e4c1c7d681052485151e13e837b26ba4872230c58908c10896a048224820b0984082453f8dba1bcc067453b9e0a42241fa8ef8809b01341e741ff9e1e41940ff8fde850f198ca34411f84fa140a01cc6870071002e143811f0015140e3ee88630265079e1a8850308a100e63da81e7260e033c31280388a6330ec13e8c448a5f0c5414094490c924b3c30f842a8a5b0d5c92e447199ba34dc0ed8c74821304247d6405588e201548f541ef86d207ba292c81520991486399881527950f660bd852103050f060e08c4484ff0e249e3401787b20f0400b827f05390586351816127d9146e1bc8a94805f00bc182887b22e9144e43088c68a230d2c3388f99109221f4186917487b713041ed450f860640ca27fc21309fd0f6e1ed91c30a61081e103904c864719cc19191888a1b4f748c44323a64e247a146d17510f6214c430828c81530c1c9f689310fda24b442c892b10ca1cd48ba832306424fe405482d48a17123c99a44fd895213f207fc36901fd03a62bd866d065203a44384161925a2164495886502c10b260eb82c90231125e12b84968a0b19040428ec68a07157443d422f815e19c4117825089fb3c6c117c55110e106c67c984190361074e11781d289db4ae446344e38e6e14a226ec1db1e69136e18a920e899b129445e42298452074a265c32b0535089e3bb8593256e089c94444c99192232c84c909b0b7e2c3c8c48b50898f441c5df44b7a7322d7a25ac3570162126e33884a5092a213c8d544958aea22a443c91ee875f12941d744818b2e10943ce447986fe1dcc79e4477970e462458d41e383c62bc40588b1e855f0abca2542a586fa0a92017c305005d030629f80c0871715ec1c540558b920152235c77b0a590a361c8828c88cb0db4344879688bf15e42ba8bc288b734548c48c8288af02c45884455860e453c84a8451869645d2092c34f02491136a238fac876b165c1da442796e62ddc3518b2880ab473c02a441186fa104220ecffb20cd106e1c0850488230dfc59143e1971212945bb43dd81864cb2100c2010a5d0f0e2e086508403136c3a341f78012080477481f71f950806100867e877b00241de820303ea3f621decff303f23f2a1c7c5bd23f9070e015835f0452070a1c2c1db01c10dae873878883cb162c0f2433f86ca431a19ec37506ee2c8a18fcb47093e2d22188c4b108ad0ba625884a718190b7637e842685a7111425f8492817b0f1c21f403b80863fe2011c07b007602f401142198ef208641c742cb894a2d5a164c1bd0fa500ee01d8022855b4a7c156863120210ae61bc837f19610abe25684a71ad900ee01d90e884a70cec91a803a848f0cfc57341618e6a0ef2099c3091f1d04861238ae08147453c39a830310290276187863d05c5019e129809d06d6038c033409d826a027202cc1210266025c03d816100b200ec0514253a20e094a152c7352376453a129d31b255e034423682eb2566094c0d681a917f62f7c5df8735229e0c24495892d10ca216412ccf8f0656097a129d2b326364abc068846d05d6094c0d58add15c22bc41888735229e13ec495887b10ca45d41908f8e84a711b495780d1255a0dcc9598b45164a2d8439a914f0612076c495892d10ca21649bd4241a20e018c05a87c30f721f140cb801f0482364466891551b2a1a8c696943127da24ac496886510b20ef463442418f861ee40d48c19182a2f145cd86a305ee12c43f74227a37e07a205ac0b500c6089c3ef8122844f02d4031801f044e41743bb824103e2111415882a28483441c2c28253034e30546048bc50952053c8aa80d518322f941208bfe84a7441c2c28d551a923304254814f22aa03546ac8d0f1a7e09063518450844f1084031416b82d6067a0ddc78b0a01021e1c68086816b007c0dd8d53032e02d20ddc01f035a06a40cb8bf2811b1114385808c83334dac16681bb24aa0aba0cbd09300c505de0578671044d05c606182dc828b356439a8d0e826f366439a8d2e8207))) (q (ReplayFast.packedGroup 6 0x1de4716412583b60c2431e824c80c3084c12a80608133084c90b4021884a16fa003c021024a001c590809903522eea04cc1250042001c9338cac800f001c04c824e83ab4ea41c340998706499498d82410636166c0ec809904da4f2422f81d503ca165492781a9165e2cc45948537099a0a7a0eac45f03aa2b7492782e90a6e0a345e641d98706499498d82410636076414282a1279206a45988b0b16662ca4208820685430a140ec85790706499498d82410f8645540d48b2f16662c8c5948537094a0ed2142c383093107661c192652636090414281d9179a117c56e8bc3094e14dc14642858706499498d82410636493c3de93090509093e59281a926122efa003c24f0706499498d8241063649642cd800705421f2437c93c90e920b4c0d48b2315ea2ccc29b873306123ff4801854d0c822c9a169cadd179a2f2c5c78bbd0a6e1ccc2bb8309076a3ff4256854d17810a861dc93a704e50a361da91551779001e1c192652636090418d800722aa1ef4139925903aa3eb414681a916462bd429b8737061248c406fc71301bd0a360d48b3083ab165456e8bc917962e3c5de84b10a6e1cdc2bb863d06120752142c59515ba2f245d283b31795093e592925903522efa0eac5a3121e1daa089c537076902fe351811280430084092824f00ce02fc59b801f15ee07548aa924304da2cd409d8b3f04c314dc14641d5804202fc1278125166e2bdc033801f16860754130892b125a219442c838322aa06840d18b350276034439f838483ab008405f8125166e09b412740bf849e008405f81d505420b4c19640bf804202fc1428021049e02fc15082d306fe165c39987a1125a06a43f48bd9172212c435190d28543019c0d48bd4817f093c0928021017e0a82169c24f0042049413682a1a2260a82127c021024a0b4c59b8383161a084c18b8b3f082a1de48aa8fad2486042459a80d102922d041bd8061122e214c127869d266a20d47e2847381d616da20ac021062e0b4c59f8125166e4c6c00f859507062c341098b430d464cac0db431785a600840928b3727de0b4c0108125166e4c6c00f8595161a2d0c1bf9267039a2b7c29b8733279624a4497909b1152168c18b8b4107721f0c1b18b39019a4fac05885231ec90c5e24e8b0d15be4c6c00f820725aa2ce43318589070e0f2c8bf42d3804204941698317082a0a8498d810900c606a42ca8ba717b22f6c1d9c53709620eca196cfad01a245540d48bd9179e2e4416cc53705b10c5e01082d3062e04949f782a0862f0b4c0108125037a4fbc6798c7b24ee064c67642d384e60b4c98d8021082a0c5c3e1836303524fac0f98bdd17aa2f3c291807717221ccc196431785a60e0c01084152636018c0d180d122aa06a418b4415a4ce0b4a18bcba717ba2e445e782db842616fc853825e85a700840928c7b04260b4c6768915035233cc8498bd085a7064c15041a5888a06920cdc36111a2066a150c1a917a10a160d48bdc84c32d0c17b8b3e843748a410d82d282b30aec2778fdc81d73eb41c8809f04c2423c99a402180420e44236831706ca03ac18d915524ca09b47d69243249e0264120813b0b2a05641c380d7057e08a43898727050a009499a872b041a18ac29b82a105b611cc31e82490eca10545a84473960e155c24e84a508e62bfa16dcb87160a518c5a742cf922e218416d42a195da2b841468ad882b30e4493282411f5a03448aa891306360264927826d06ca0e1c06b82bf04521c4c142872727ae009499a872b035214dc0e58595059e12c4150863d1d96056401e8beb263e15dc3318780854312cc5c98ba10b460dec46488cb119a214c84d87e70f0a0a8481e42cf82822e7c18484ab059d03ae075827689571cdc12c431780420e4418b8499a4ca1ef4139448183123dfa18bc0eb04e90b6631e815881d703ac010428d8c7a092639b830904b6506c3b541598e6e0c2412c8ffe828b0c2486d40a18a6e1c8202ac73302890086092802100aa06a4050815883df1cdc5a941598706499498d824106362c249e4807716a61d2412440a18706499418d859b01421f241c38725057e09ca050c38324ca4c6c120831b27921d241c380a1025a00f40d0816f0a6e1ccc7ae81891f01015601085790b360a343e8815916c22d74351805500ce02d43998537090212ac8aa8b550e921534839405596c22d7417b892921360dfc2cd8b11079201845ab8b5f00aa163c0f7428d804215e40ac8b610b2e09bc03380b50e6614dc9e5892f1152168c24e91550e922d1457d84990612076c7e98fe91fc205e4050425990c2214c184825882b306a4010407387124ac418b8072804300840ac42498612076c2a940218706499418d859b004208d613681e58f921c949d0823526d100861c1926500421f0c139402183b20e0c932931b0636166c3e486f30df21bf49e480770e920e1c05081a1012a05bc0218041007a11f40f280210b420ef45cb41e595ce0f347f841d9870649942cd928f24b2493404c87c9239648140504159a6122b8c5fd859702b22fc42ba84a703b2019c2a88bf283b3129c2ba85971756084c93b8bf903b22f7c1da853703ca2fca0ecc31703b10566984859b02b2019c1468bfb17e64f2c49788a90e6614dc2cb859b17f21f342bb85a3093a45545ca849917be1d24196415997f62b8c2cd8bab02b2) (q (ReplayFast.packedGroup 6 0x6e42a6812083730a9418f4115817a0184010808b019a48e4058849f0a0e1684768854d0e6645543a48f5c817b01840d48061030a104c5a184150706455488381a116a604ec15840618042022c066841300c202f408a83cd070e15340978121812a0f1c028818303a2140208ac38315ce2b7c24f8ae522aa0e1c2a681a115c204bc04a813b04fa060c17e9442817b022c01080bd094e06b45f840bd81160084030841315be05d4571406195e2129c60840218022104c03080210af202f409081150352165429b84f5076a2c7458787c30a9d04860d48b1e822b06a45864061811603340088595004215e40d480bd00c20e6c08a81210a6e168c8aa84c88243165427a8b74822b06142c5826b0f860d8c93481f30dea04540588f5680c303342ca8413168602fc27a8061171502f601084150af202f2010c08b0022008409081b9045e138412885bf22aa15b2128c4e10b2a10b2117c5070b161f0c1b1926903e61bd4399874920c506e613580068243008404580cd0022104c608825103c601862c587c31eae1bd493440218116018420a81ad17e214dc2ba802080c32bc40308ae2822b2d2422d8b28814745545a2408b824206a404581210022028c24e84ad045e2eb2051c413174e16540d68bab07722edc15084f4811704840d4834b0022028c1dc8121075e12b40dc8351022a15dc24e83830b12165439985a1088a022c249838703420f441e5813b22fe145c3319383116d045624e808b02290ebe1a580a30022165420983af0c0a0ee41c1915517d618d415243af87722f6c2bb8537076a45545e7434b8022028c1dc8121082606a4128cbdd184a117c8aa8bec8147048400880a3035212b424e81ad045e2fba08ac49d180a11142358114845f1114235808b022b124c08a819883734e6c00340a382421654209822f0c0a00440908413045e10540d481ad08ea455429b841317be15bc051813b037108be0d48478824300442098121161a2b6c58f821d07722c7429b87330a520c3c579421d83562c42090c1cd0022104c10e83b9045e04840c282510736117c442891721324f2c8aa9107164509465a09155220e0942090cadf22aa0482169c1cd0b2a2b7c27a8aee84a32d4422d8b30845f0ee45a18b8b08be45545a9421d8826004420a821d15c62cdc0c2939b22aa2c9422d8446833315340cc421d882606ac0ba8ade8227441c56e40bd8a6e0082030c1cd0b2a0de4216904c8023104c2cd80110226424c93386970f9e018405e821d045e06b4649422f8d2e087411784a720be06b43398d60845f06b46a6421d8962417c0d6821d191a19b464a421d8962417c338821c817b4244198812b2126133c041854d078e02540d192950a02121c26b943501790876258905f035a19bc6a7406182264a6c052926721260044030821d16e62c6c5c38b5d0646441c597421da12642441a38595043a2c5458e9193220e2c2a10ed093038e4a6c0529091068e499c2ca8251220e45540038b2509c62c8a030d093253602945c48b1f171601840dbd1071665044e08981a9220e001c8aa811300220334283821d0ee606dc6068bb51792050488d835106f60d2c109873f04fa24a43ee87491bc506de10e801102260ba4883800722aa06dc2ba822f174a14dc126422f86a219c4057822f177a16fc4978537092906de0038595175e2f0c5f186a3042615540db931d17e10876883800700222ee46118c11179a0d440f185370935044e0088595220e4554003821d030a0d4c16983af02262c6c597845b169d044e88391550822073425284190792044c587441982262c8a1d7cb15084e2ca427f8b4885a7165410e8b7717122c7c5998537096908765788aed15b62b9c1d78adc817f078c5bb4011832600442ca8419043a0e0c883915503460b4c06881a9161e2d3c05f8b22888f06aca0944198022165410e8383220e45540d18bed175205045de80d1017d08760089155083100460088185220e001c10e8383034204ec0d482a5056108760d5821c85632ccc2b08b1e843b061420a81a916ba2c442848b2480230b042c48413220e1114235800704ea0e0c1c381a30342004400983cb02760a242c7877706c60d1410e85c70cba111c0d2856708f6121c86e82b1007a06c41528c068b1f117c1528c248adf11e415284148adb165427a8bea8ac30dec13e8595060614dc39b854705aa15848414569a81a49e22b1cc8d26ba32fa152c30304fa0a92289c13b0a25155e18087a48aab0d242714553894e13d22a8c0b50212018a2a7c36303e514ae5fd85bf17bd00868aa8020838b168c0e282d488bf14dc22f44e385fe146a266c7330e6e2fb224cd10f10f504860908aee8147501c38980a288f32b7c0d68bd088eb2fe40d68aee88bf0c0c271445b88f24f42146c5a31196426c464909908b6117c2aa828c88bf0ed46b2441b825a02540c140218b2a008420ccecd035606b45704415882a2bc40d58b60882b06a40d68bfa832b06542df441385160e6a1d9cc2303522e221cdd107000d0e165878b51040e2d22196c4d903b10c5e2588c22851b0a346a442d396a606a45f642a18aee15e45db405b80b648ac8d0416f82de490a146cd510b7e3432142c733189506c67c981b108320e6c20942558f5211d2127c3f320810806100852a849b165425884251e2d07961ae841a83b3) (ReplayFast.packedGroup 6 0x4403380630aee2efc20b8311049a2fc433180898a6a01f60d28ed0803b0074012807d04622fe203ec01d002209b4008808d003a009403e801517e101f6044801100ce02d403e80250b2e008c2ba84a70b46232484c91550a5502360338564803b01f400e802517f20044133931b00c62e846108bcb000e1a8c0ce915517d50076044807d003a0514883801102360044033859705d202345e48c15181a4f2c29b8575084902360088067000e0e0c8aa81a102760a945de8be5011a2f8a0a2c15f00390236351857508a900760128bf70022007404684c6803b15d400e8bf0811b022403e86a30022019c05a84b108a902260468231011102360128aef00fa0094044801104ce2bb456e82f712561f9c351801100ce007c0e68ad90a6e1ccc22a863d094a091c3b24089804a2b8a03ec02300fa0094118841480fb008c03e8025184901f6011807d082a0ecc04680110236008c20a931b183214dc2ca8ba30112168c46687e722aa2fb42668144811b008c18b8af0802b0adc00a91d3011904d61aa837f1192232c84c909b0f461e843c287870d4e1a9439c871d03190076011859b0039046e0b883868113008c2bc8575182101f604483832396068406e807d026a0042044c0231aca1084008402380460e6a03ccb510c222d22012d1130021008e01281b922aa11b492180b50276008c0d681ab061a2b8413e83750e6e0b54432887f0095008e0dc802508da02d429b8595248604ec128801122aa3b3413e87370606162c08d80231d9a441c044857903522d5c5ae8b25094a01e2044cae317e22efc253857500f30dec0e24025837a0942011c1f10e3e0db428e83910ef2052c816817105060094011808900f2466a128c1b90022019c12880b5222606e48aa8265035a06ac22f8ae084cb117c7664251802209940dc81ab04a109960dc8b5f0352094688984748373441c132801122264fbc00391552636018c2ca825103720a24258860503522f2a144c09d166109469f7800722aa3eb4068924302764c6c031859504c209440d484b10c0a2fac16c8ba084a3094404ec53708be027457c426184c206a4610845f028109865c3845f169d09465a88261160d027693c8719013908c61368010845f4eec646421d8eee162c9d8421b899a103a0fecdaf0fb238920f4c30105bd079e39987371a2d076631e830f23c106560ed819483a30ae4663837b1a2d06e666f845f196d06de389936883670d3c87d419d84fa155a0cac73f0329011e0e0804680ab1e6402a416f86ba14ba0abc30d03cd012e1a4804a81330dec04c4155a736086a015c02b0461052e2c4832c8257001c6574121843e004208ac37b036504462a08466820f165427a40db910a2b7a050c641061e0b8a029c1c1061e3e9a01cc351038200e2028c4cb0445012e1ba94948093424c5af4047861e4e2201cc30128cd005625f94508017052c00540118826004400a803924ce4fbc1c380cd008e012c2cf8048809704bc0284049802a004401c93ef220e499c1c3812f263615442cd8413019a3eb402381070212036c029800722aa01241d080a08093138429b905503521cdc2b640478072441c00893ef01d6001c1c3812f00264c6c2a8801524ce03347d691550212104c2cd816f0a9a133c2cf80db008e02841d0879e808f166c26784a10b3e16547d684e107221de42099307266a0e8424783450cbe0a242b885c109d2050c15684f50352301201cc01500220e443bc84130246513c9db872b02223c2c2c6812b032e45548838fad248648d494d8083241a423c2ca934301ba04ec90280470092475c025850109a215ac29991a30a2a07f40fd90f527aa522c4668ecb093a00e2088c0110722048c9db944f08260dc47d680e501430e4495683910ef2490c8aa81490141041e07180dd00ae133c028c095078e1404197805081b71a5c066841305a6071c2408f5480a714dc82b4015802a0044235918d25ce0e443bc841322aa16240ec865f08e500e625985a2802b064c060858900220e44209859b231a055c0ec846b09b200e41b8815d04ea1de400a84bf014245fc3a18052807300448c6803904e902f606d80928143173c7e2811081170544a1b40218b1215c4224846080230044010808b24ce4c6c066801f00c60904179836303e61d240d4840f1ec9022e00880b50a8213540a9819d08264abc06e80572566018618e817e804300440608063016a0ee4a3d40118b36141c010909324ce424494d858d02560ccc1988337271e01840838011220e45540f48007008e1f343a485370e663e2c04582931f8d00460838061017a008494d926721260044283859b0f9a45543a480a10e660f4a050c5070e92166c3e68595035a4e04399828d20c6130c050410780c202f401090910662499c849910722aa0e6c0d082b9020e04ec1c2827d05fe510a083cb57096e4f745a240618042424c05e811525364244199938f066e0cc4095858d24ce104c88381e9000e0124030849d055e153494a8155020d01860d68060822b02f4010929b014a499c8498b1f16ee2e2c5b08323036d02f60c9802081171ccc29481ad192901862ca86051ac90086045802100c202f408a84a703522eba08ac0cd08262c3456d8121043902f658f84a7193d018603081a9017a008404580cd022a0e6c090d15507060e1c0d0812f0276))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6ae43b5800e352a1d9c0071a810ebe0038c7e8737001c67d4385800e2cf21bbc00719dd0dc60038d0086c3001c681434b800e341219bc00716310cbe0038c84865b001c6544323800e327218fc00719210c5e0038ca68623001c61d42f7800e30ca17ac00718550bce0038c4485d7001c62742e9800e31ca171c00717650b7e0038bf485b3001c60f42d3800e3002165c00718150b260038bd68573001c57542b7800e31d2158c00717390abe0038c60855b001c63842a5800e2c0a150c00718ad0a560038b828527001c667428d800e2f1a144c00719a10a1e0038cd88507001c6614265800e361a130c007183509760038d3284a3001c6ba424d800e357a123c0071b3d08c60038d8a844f001c6d04201800e2e120f8c00719b907be0038caa83b3001c6bb41cd800e359a0e2c00716cd06e60038cf6835b001c66441ab800e32620d4c58124d6001c680854b0b0216b408880071a02455467385810a9616b4120801917b206a467887bf28ee472c6838733027616642df892b21ea0354241800119f215c429c93588353069c59f41a584021acc9aa419b8906117204dc09b28bd032606492e08327001c1eb8d5c83230444793418d8862490a0bbc0071986069c5e34171800e2f9c0d38d1082d7001c99d415f800e46a20aec0071ab5056e0038c1f034e357a07ec48d01f9052e2c392f0828f001c642873f1941051609a841d1ff640043ad907e826b1c4c46d8ffb20d21d848014127800e32446ae8d4b24ee330a083c0191e16065a06dc0071922437c677409d800e32445ad8cef189e352c0e084a30011019e00382948097001c6228c750a1a318200cd1070031008e1aa857b0ce644d4195836a80231f4c008401b89da012a00cd2670032008c033809c8033036c00d802300ce45549488019212634246748c8108c5006600c802281b7008c00d9291212633ca03ed3dd0f09008e00d8023261204aa011d309000e008c00d8b3d222631fc93b819319f5008e003801b22aa141c01180890e9201f41c180db251e0c6ca3b8d35244611bc63940db800e089c681407da22609ba011c007003606f49848d028037006c011807d013b161c0ad877f05e901f60ad806782c6422a02dc3ed00b5008e003802324ce330c8aa93450036064c0a38cce8093001c69392771909008e003801b0efe0a2c2838023072601243e691550e920224a26831d201d0126011801b000e490c09d839305164554a26839106ee0d543bf917510f621840c9815d0e56231c0a38d268047006c0119267000e357c889837f1922081c06d4023800e008c00d828b22aa490c9f78d11027651341bd827d0e6e0b54431909b0ee222142ac857b2226064c2b140238036008c1bb809c8047001c00d877f0516008c00687c903222d6a011c00700361dfc145877922aa490c1c8814900fa019c0cd83610046444c0758d890d2e0d147e287370005008e0038d2724ee444c642401b8046056c8aa801b212632e4662873706920bfc1ba8175072e338443d85132485008e003801b2126336a00dc0490b0e006c024815b0046424c3e593e4804701240b18023009204d40c992431f5a10c40a4813b037a455403d81271f7a02940838d39191214446954135a4863eb421880d1027606f40ad91551a2a32541bd827d06061cdc1a8821305aa218c433884910b2477c34e80cf0f7635840bb84591a9d036e0c98d4a8093001c02480db212605d46d040db800e0d241c9828b22aa06f49218d35289a04ec39b88c710ca21fc8ba4067800e0b22024c0072126499c6ae402381b6161c024813500ce0dbc944802320ba114c9a4816a826b036c00c815b04e9048609d81078932012a024c0db02b6012206dc00721262e0a04ec00707261dfc3e9811917024ed412e8b190af603145b8408d8e6607ba012c0070049022600393e280fb001c9338b5a80cf110c0ba8b8a804b0f0464240238f8217b200ec00703210046003811916b5001e8838007003a06b40088067003e05d4008801d035a06ac011911315e10076883801d002209b403e401da20e004403e835f000e00740d48067003e00943bf81870046166c3e481f3013a098203ec01d03520044033801f004a001c0c38023082a15a459240258736441c00e8011004a09b40d4807d0022019c00f859522aa02245a78b2f1f0e2c12044c0110706019c00f91550822068409d85370022019c00f8733209a0a9449581d915f101f6008835f0352061c0118b8b07662c2403e811b07c101f631e81a90022019c00f85370b2a15e42d188cf119a1fa43f386d7050e0f92012c01d03522d7c008801d03522c94012818700461054033801f0a6e162c23287130a420c3c1754025804600740c3841503522d74351801d03522d740118187082a0044033801f0af2166c3e8845525f60b2a00ed10700fa004400e8025011209b4008808d095a12c41748c0307ba0e1a046c0110aee1dfc0338063020e001a044c01d004a001c1458577011224a484d80da8113008c578877f0022019c03185bf292d01f6883808d004a2b8c008814517e21a2c04484ad00f902260468011003a00940a28bf10d162efc0118bfb0efe019c0318595132615dc3628121000e04d404485a2828b00743bf802515c6001c008806700c616542bb8552811b441c00e802515c62fdc0118bfb0efe) (ReplayFast.packedGroup 6 0x118c02c8177034e056c0b8809f0e6a0eb422842ef81de112415c82a508aa07741a683ad072d055e210844908aa080419b81570709016602c80ec85cb4d0c9eb42e38b7e1a8c87242c785e60c4400390d1219d02461df80910f650a9e14983f11e190a4e144824f080e0fbc77e424f8816102412742898a76422420683f720710a167bb81891e71040e0818737050909962a48526843b18f415341e784ca0a240d49291043a099414481a9252230348aa81e685130a240a58107034e3032144cd4d2636353414491551a510a266c0827d060609942a5858128ee16bc09d87bf2886363a10ecd4d181a069c0a541e79a52099418d927d06ba363c9f5931b0f8a36043a48d8d06b615fc144414b885a052c5c381e723820a4c00f815304390a4e216814b170e079c1618b5d058e0b8c14988af17110b8e216814b170e079c1618b5d069a0d24576930903510b1e1839155169d0a4e0f3842d0296435c5c341e78a9610b20a5c14b27ca10b20a5c14b16ba0d3c3bf842d0f961de47d68391248604ec0f38b4f06ea0c1c1498b73058e06a4236801f0e6e0524098854b072e4c24576857b02962d741ba877f10f621f4430909b05aa4ee496a847704f61c4c3318365068a14049a08252858f2dcc2bd813b02962d742168885122e16044309101118e007c39584d50a164642149c3430859079e0a5877f0f960544921414ba4ce2bb41ad857f085a0e0c98d9155003e2d3c0f381a902960c6c5c4805d051301f4389854b07ae42c4053814483cf10b48aa8b4f2636007c9338aed06b615fc38c93e50f7e01f45c441398b0a04e20a5d27d085903d61b3823702963eb407a924280ab01540f38d58840f16cc21d85ac8247048c04f820717720b8c8aa8ba905124e5c5d28293176e0b1c5da82e5175e15ec28742c785124c6c5d5915517524e5c5d2820717720b061be80a885270a2498d8bab272e2e941038bb905c645545d4837d0246114c0548bb485132ec404f9155175209f41038bb90526510c09d947702ea2eaa091c2e3024616a41eb4123a7ca0b8a04fd107013e0b045db409f974a048c1038bb905122eac1bc8ba705c61ddc1b487c1176a02a45d4838926520dc404f81a285830a24091820705c61dfc03287ca82470a24091920105c50a2614482e3174e0b1c1038bb917621ccc1c982c10e9206bc2a5831b07ae04c441490b1224e029c0028f7b1f020b363b18f84858f0b8c8e582c70337160426a819b1e4d0b1e17192b31752081c5dc83130a862edc1638baf059a1f1c5da86970e6a19b4001910727860f6a166c2e309820bba149c303051345545d4420785c60e545d582e3040e053c5db420785c645545d4830706ea0d3c2a593e50f762ed41cb82e310fa426c3088baf238212f417141d58afe16fc03e89290e26207c28f82ba835b0c24197412fa4ce0ac2011d107004501464118821109a21740284023a4ce04bc011817b87064992011c449025e04641368023083200e60f98319066609fa011c44708920a34055812b26360a2417b81c102320b0439b802308860d8c1dc9475021203348fd402384fa0c3c22381c1051a0d5c224857f0e3200e41b5802310be198c14988450332011c0d6412f85ee0e8c103844704da0a1c933828d025e4c6c03982890832075431e83090e6e1d9c48389092132426c2df881103e21ee4221412f8746499c103844704da04ac0978387051a0a1c17b817b012a00f40d6863f0c9e0c3c12542a7a13a4b520bdd31b051205ec0c1813b02a214cc20c830104fa510c0f887b908861c648b9412f825e0e1a103c3a3073a0bdc10f82730df21bcc3e187bd088607c4224931b00c6081c3998293088a06840a884190e920c2416690030c8206b2103c915064e081a12cc1e301563042102c1c7244e107419b867108590696136811881f308c40f79277044d03be077915508b103be175830922aa103a076d15504d205dc0b88463067e03bc07687370e6a02d4236815a81db076c8aa826901f2067c911816d1ed203b477240f983b64554134926101f24e7403d40f986ca072c7ce80f91dca4cf401e833b034903e607c82051fb644747f241a585f63cec07b8fda81df45540b88463061209a40bb813106ca1cac1538749029a4abc0a992ad00f6034419c833b0396096415e89070e26515c1ef80ef05f615040d240ef9ece03ba153c33f22aa05c4231830904d205dc0ed813106ca1de49818fad0722490c0688083234604ec0e582d710ce216412f8211068a4ddc1539484867f118c8aa817104d205dc0988365045a08a423283d90e924c0c29f80cb1f5a0e4404181cb067e4ddc04d8eca87b3053495792ad07b201ec19c942288cb51b4237873502b5118e17581a70561118614181db081d117e1a790f286e31ddc1b493290cba4e820d4c1a906e1001e003853088bb001c238400d800e00320eec00703b9075e00381d68063001c0184119800e046222dc0071dc11166003937088ab001c5a64449800e2cb2223c00718f1110e0038cda885b001c5c04427800e3672212c007183910860038b5a883b001c5b84419800e32d220bc00717cd10560038ce48827001c6934411800e3472207c0071a210fb60038d3487cb001c69b43e1800e32821e9c0071add0f460038c12879b001c6a943cb800e36420d7c007035d0f260038a628783)) (q (ReplayFast.packedGroup 6 0x1ae210845506ea10ba029d155003a108422a837505720d34077820103ba054200ec01d00a609b419b405381360ae4035838506a60074057857f110a1c6448e885d00a61ef410082a5061e070414e8325263650f400f4053870a1c6410f8385054a0c3c9108052815f026c00e829506c61a1204dc2b900d60e141a9801d004609b41d1839f066e041415282010382026c494884921364ffc86780b107720a52035c01d015e0314a20930f0f7a112435782a500d61154489830903b60c6c7ea406b86ba0a0418a93f300d5031600e826b06360804224809b1252426c057835d003a0e0c15c83a50f860a54075857f06b60a3c3c240af818a02bc092801c81374f2c04d412584d64554075c2a5089211540ee807708de015c3a440c5815e0804062810b003a1b1415c8315055611540ee812706fa1e842bf835b1252207c84d818b25aa0e8c152845504d609b42248077066e076c1108f9e815f4fbc00e407f86ba136a00ec2b900fe02bc14a924f0f720c6c00e40afa48604ec8aa84552636007c0068383015e0e141ae831b0046090c1bd891301d6087c09282a481d7090c1ad87710ef2061419b80eb042610f446240af8e6e09f418190cf122e218416a837b004501fe03f915508a901fe0068023040205841524071882e076c1464015a48601c47d6400b80fe049c0068015001609b40938015001a01fc0ab800b222605ac006812700fe0054005911308c609a40b880af0bfe056c0bdc2df0213015c2aa80b4815f444c0d38177289e015c12680b50e7e07a4432892b0b7d002e0ab817b06220bd4157800b0f86008c0578187025d02be17a8363055e02bc17980cd056206149f5931b0706042417e80890e92379431a854682f7041c0ab80cd017a05ec040800b026704cc18f417b8f860d8c135802328ea4fac98d8077020a148c0448f3b1e62076c012841482bb088c27b884682af055c3e1817a82af4a3c0768f52802b003400a807e8267069c0914015820e0052040c3b5034e0b2a03fc2e9024e003403f808127fa09ac03b83ed044e1cd4221831b08de4c6c3a44081801a049c03f826d0265005e1a9827d0612519c14d820b04121c6c31b8081002d04ce1f6836102ae089c39a827d00fe0ba419683510382057422181330156499c212415d84d601fa0abd3ef00fd04ce09993ff109a219a03fc15f003201fa093c295001a049c13683b9066e055c135928f06360334058845508920a940ed924f03ba0c2479a81ed1e85055e19b83b906c61f0c22a838524ce0d4405882a50382162c93487930cc61c4c8e4885f109a46ac1358448824f1154006842106ea03bc09387b50402077408382b9069a05460629282824f041c00685e908420ae41a680ef001a1a0ca27820102ae0e3495680db915e02d2062c599013502f603d80b1064501fe02b807e8137015c00f408fa4ce048a033c05701690036033814b011e0f2c00c800d03520c6c0ae400d8296023c1e5801902ba0034213915504ba023c1e5827d0296046403382fd0f720ab4123859928863e1c09d91ad01ca0a1a006c08f0796455412e8737003209841a9827d0296019c17e877f0e32433c0068917123a218442e87e7055a0a743b381f926e6490a047d31b0179019e0a580db22aa097408c8127084e019c1ce80230486023c0f39277062e0ab418481db2636499c03b8fad0796098439b80ad08de3cd49a1823301364f5c765408f818a036c093806700460c5c109842706b204648aa825d06f6090c1d0839d0ee21de493380eb24863eb41308345029203440c2857f015609ec04786a90d3a211c48b933504461e147e281bf036d031606d8119024e019c0118243073a109c8aa825d018a0ab4130830903b60d6c2bf931b00ee3eb41e580d10e6e12ac7e989172686433c3c293d703521c4c7e693370061049e08c80db0f7202f206dc0570796052c00c80db0046057206dc057079600640a5815d0486091c02b83cb22aa097439f874907320ab205ec14b020e0572023c0110ae60f04210858d05be015c1e69155081e03bc39b8589008e02f438c80ed06ed02f6175840f06b601f4408824d122e490c430813b04b609a414140a185120a4c12782a71df5027e2e082ec813b1c640508784808f441c093400b820e05ac02381070016069c15881c106a202bc9ff809e808f212443e884b10ba041c077800b034e0ac40e083511182212c421810701de002c0d3844f043e033405781070562070410f80470e320b4c212854d0b16073c7928f2904f208bc3778f328017113c10f8107019a02bc175800b039e1f6411e854d0a0a0eca005c21f089e041c06680db015e09bc0778f2505be15f4028810b236e0bac18e800b0766027432086fb1e55002e005854d02a24ac405e817c845f1c4c3ae878f0df23caa028c35100a2062a058c22f083a02c415c422f815e02ac16540bf843e096405f41d78c2a194a0c8c07b045e02ac5f84153898200020a6c5812255038e62e8afd18b2316c617832918a502a60dc871904a1027e883828c80f702b4057812280c3441c22440578a82064402b4059980e2f040548c0280af4abc06e80e300ae4acc02c81532636018202cc05902a64abc06b817c80b34abc0a6846d272e4c6c068807b007a493404f842103ae0164137409fa55a0dcc959931b051603bc9cb82ef03ae) (q (ReplayFast.packedGroup 6 0x245c84c85b5003b4554010400d803a00349f2401d808a0074006805d0d8a00d4028c77f06c607cc005403580c2011400280ab001a01741c1926503720d5c0c282510ee215fc011821305420c3c0e0805127fe042c423803509ee008202ec04502320072006c00d0f8a001c3e18015a3ce008a006c045000a455400687c70d8a002c2bf835b0f7a0764030800700424c6c1e9850d00fa073438980a906361bf437984450b1209549b4400da2aa008400682511af21efc8e58d7d01a20f5c25e910719960584071400da636018c8aa8021008a00141ad857f001a1efc00a837d209a50f403e89292136017467c829f07ae12f467a405d86361efc1c1805d0c9e152c09a400d808a00141ad800d00c219bc4628053123e02ac42691ab0045018600381aa808b499c02c83b301760164030808724ce34f46a181631a8e131488387df032632f42bd8b5524ee322c02280210a1e4c24675406180c2021e02c92670765018693380591a7a01846a28059012201645aa80e924ee351c645818d1f5901861b78237014a016403087c50f6e351c69e809b010e32f427e8b548137018404d87c500b234f433891131915026e933808b80b234f43368d4480c3016421c806101160cc411b80a524ce34f46a38d4516aa19b404ac4fd0123441c65e408ba4ce10e403080591a7a351c6a28b55034603440728329197901862c383910b6251bc3d8405980b24554010830706ea01840838005069a069c0a78b6b0afe0f5c9f284bd0f762d8c87d814a80c3015c8aa8021020e00140d38b6d060e0d341c980da80b307140d38107000900c68378d42802b00c40ec81e122aa00846bd8c5d0e92193c00a83090c7a400c1d19080806300c40028d47034e2db2018c0191ae100161698005180a161418980590062033c0b184b9089900c6169915500420014602858500b2108c5ff87370b5e14cc1898bef060e0dd46038599006248bc1a3915c80b30b4c0028c0506262fbc8aa8021060e0dd43db87c1180e01649cb838d17fe068428d813b0642510a002c06117de0b4c0488bd30706022c5ff915524fa0c6c02e84cd035e20a489380050a960f5c09890b11f023dec05382cc812301845f794770276022c5ff8091180e45542348020812301845f7839505a5022e0308bef05a6066c8e5406180ae2ffc169915500420dd43bf90c100c2301c0b18c03060e0e5c43e854b21360a8c3088bfc80c34554010877f21820c1c018d1550a36008620883430062347c0108d0b08222d1c9338be10626348468c84a90cda087461f40318042342c0f0841080432d1c0d3810717c100561d387330e6e348a009c0230892041c0bb40078126499c030801305620c4498d8241000e45543dc924305e60ba409d873706060b1c1bd910705ed001e883801305ee0adc049831122aa001c1bf80612636090417985bf1256219439f8383034204ec18182d480274554018809b220e008400a803100c24c6c120838324ce014c049835f070e004c0d081a302760344045827d06020274a21823103e20b6422e80ad0afa0dec1a982d110c6219c40f88590316097c08582110a9a0f1c28093f10b71022e030931b0482499c20b83e508320dfc045943d0015022e1f28061263609042cc9119125a1fa435186c524ce014c3e490d3023612a42094021802a00c4933805300c21ef43dc800d00420e1c20b83ed012a0d4c187863d013a4c8c2094021802a0c047d680610f7a490c018838301260e1c04a802102923f1404587b30b82124424493d7267d0086018926700a601841c1877906be0d141158383070e02549218fad01221ef498d802109121ecc9a193d70746070c765409d8976030c010c3a31d89005601880610706024c933805306be0b2404e8779002a1ef43dc9243001a0d840a4863d06b64c8c1cd854d0042197c1a283dd04a50276049841500c24c6c1208383069616fc39f892b125a219442c809d220e04aa04ec1db0342068c09d80d101c100c6030931b04820e0c049809d22aa1054883812b0342068c0ed813b01a200c41a585990b7e1cfc871892d065602e2018c1b90f7a00c429c8248813b018498d82410706499c0299155220e01dc0d0813b00460274136800c813b1b14057864f00621ee404e83a30161027604e841081630c04891409d87da105c1aa857f0a720272057c0b1060210441f2863f015d02c6058863f082206540ec40b188b602bc1f2845d03b209f416880850252219a057c6a3033a3c5c9e284108127024c00783868127099c039931d015e499c029826d001a0e0c13381eb063601843dc8fad2486052406f80c5082e0bcc1f680b10c7a0d6c48f93230fd2104c1c380d701ba072c061931f1d96198c04984af08210316933805300460dec7d680610f7209b4006931b04820e0c18d835f0e6e031415882e9030a1dc41ad80eb070e035c0e582bf056a1c4c13d8811122e247c35487e9048a4f3418582a1055e106c04a80c302b103ae93380610f720ba4158802306f6490c09d8fad06360d7c1c380d703960afc15a871304f60b3c40840dfa7ae035ca0f40c583b618f4184846f05ca3f32058c41707da204406f8fac815f0c6c11a8060813702541c3406b87ca07c423782b680c3444c0d2805380a600748aa82a508aa03bc21082b900d621ec236801f0e6e3eb406884fb00c1) (ReplayFast.packedGroup 6 0xe698d802500fe00241aa8771004609b401c832f00a20dec08f4039a4ce009400e807f00120d543b8802304d600e4038841706f609f418084f726ba2104423885504124ffc07380988073008c01c93ef08b500e61368031001201fc1aa8771003a02ac1118847109e1fac2bf818b1096210c01281df0d520a440418663010e0214050820e804b007403f800906aa1dc4011826d05ea084c8aa812f05e60614055815c803b008c136801d05ea084c03f800906aa1dc48aa812f004a06142bf80ab09ee207448b818b0532500200ec00900fe008c01883b904da09ac98d8063003a455401c40518e56051ca3681ee80731c64145830f00ee00940ed87371fa21c24237401d8382023c2bf828b00460e8c1cf8319020a009428781ee8013499c136802300620ee40048311075e0e0c98d8063003a03c49f7834b05b642bc20a401d806209b400484bf243e0c44135801d06961ef408280cb22aa244c1cf83bc803b00c4004826d075e12fc16480ab0f3209b490f83b92636018c1c18311004605548aa81a3082a076c39f8f371fb6157429181f680130e0c9fe831b00fe09b4080802300620ee413592650dfa1be43798051042600240df8039003a0c6c1ae81010ee24c6c8aa81a100c602243a4845b00ee01ac765859902ce1e8415d82b512521c4c13d909b0fba15643c2401d86360ac400e82b726360bcc0ea8062807303dc11080ab20b23fd410182b0801300e405280f708fa1ea4004405186360bd498d915500ee02243a4846f065d00e608082130446211c4269099026200e42bf82d9279603041e84039923e04043c2871305761ea49a6847c80630784136803100a20784011926700ca09b413580bd00721ef407c927706fe023c1d7943d021100e603d80cd00464c6c01c807702160e7c08280fe821749dc17a832f035a137205ec1e100ff1b1403f405183c21b143e1805080cb019413681e100620c8c157839b042607041a893ef04621dcc93380bd05964ffc0c2884709ee4554209406580ca008a084c05707c104061ad8359024503b614281f5049503ae2fb8142802303f4008404f8086160402740979f7e3ebc05b8faa802305cc0bc816d0022067c04b817302f205b400881a106620ce4921804101d60af42c093e50e4a0bc2075d1550639025e9ca81a10672107c8dc80968023455401080fd1ea603f4075801101fa0c72008c0270022444c07640ff8a4602247b240fd82da51da075c3930042041c0b88021072605b4921815b02120e4c010815b034e0bf4164802702be0d3c4578066800b100c00240e98c7e0012072c4050009038e2008004810b021400240e187fe001206fc3fd00090376204800481b714e400240d787f20012067c3f7000903161fa800481870fcc00240bf87e2001205dc3ef000902e61f58004816f0fa400240b187ce0012057c40d000902b620580048153101c00240a18c82001204ec63b000901be0f1806e8137198c102405f80be075a04ad42103a1024e09c8026812303fc013405d80ba3b7a045c37b0a05021e0c0819881070d6411240818bee0132019c0b50066018a02cc3fb0009012e2809197030501263e887cd0d8a0162018d309009204cc0248031004e01240af92770101012618d8083004e4c6c03180230486005436293fd00fe01cc03b80490e920224237804a810702f406680230486009c98d806304e6008c121931b27fa07bc03982f500ee1ccc19787491d8501fe8aa800a80df02fc64f40618c4203f41f1405d8b0a009a02dc08d003d01663bf800a80a711040508004808b0224a14403583620012013d155004e008c0138021251e00c68838176804f1dfc00580270d8a0402013c2430efe002c362809304e500860838052803b01fc140811d025a09fc03792b0801b0cbc17a81e9075d00160068059076600141a18d3c800b003402c801d1a8e01141d980350f76350c2368d3f22aa008439b800516aa490c09d8fad01a20e440188d4506b60a7c254866d015a245c48f8435220e020c45a880b114e1fa465e802707163f9c185855b0abe1a8407d805b0a3100d602c800d076600d40b28d3c806b003402c801d1a8e033c34e8fad01a200c46a29105260632f45aa830b1a8500c602c800d076600740a78d46803b016400683b300620a8c006805916aa01140028061191602ac00e8ceb00ba4e8433180351a86025469e406180b2003400e8ceb00ba4e8433180351a862d5402293a71a7a4bfc04a405d80b2003401a8d4300620ecc6a282a300b900d600680590766131402c800d07664704018c059001a152c1d9401d801a016402283b30a9616042d681111a7e455401085bf12562194494881f0ee600141a9818506fa09f43ee873f051600745aa82a319c61c6c38b8d3d25fe510c2be9107027a062c65e810f042e085408a401d80b200341d9858116aa29440228005030a00746a2854b0b5a455422982a3093a04440108d431a7a4bfc69f85bf0afa441c2cc8929197a207c424885b02c23c6c171852d0cc64e846758ce306a609f443b818b2392510c10a810f021a236409f83c4803b00c402c800d0766007405b8d3e803b0114002857f06b601f400e403180b200341d9805d006214f401a85991a7d017602c8045001a2d5497f8d3d0efe022c04a403180b200341d98581006100d602280051022)))) (q (q (ReplayFast.packedGroup 6 0x940748102817300c405c87632089025e04b80c50062412a062c4cd01da040a05bc03f02ce0114008938b006e4afa01fc011008a05fc01f9395033d02c605b80b0817f4554011c02300b5013e32786f90df6013a05ccfef1fd6038c7f640b7816e02a405c40b7816e02ec02c9014816f408405b9038817302c406280e3202102c6058901f202602fc81340b1816240dc05c9050816302c406f9040800f053c003401d803a001a060c263000d02f68e280068167053400340ab8626001a04dc207000d024e06a800681230b0c003408ba382001a040c41f000d01fe986800680fb4a340034075a1ae001a039d1e9000d01b62a5800680d7160400340538982001a028c4bd000d013e2d98006809316bc00340478b5a001a022c5a9000d00de2d38006806b169400340338b0a001a017c583000d00ae1eb8006804f037483240218546001a00bc153000d004e2628006801710fc01a40099f42003c8ca40078042002c004800680173d4c02b800701de002c984915502e2009c0af802f06b6069c3b8846304d2004c23083cd0e6e005c1c880490e9200ac7f440178016001c984915502e200bc0d383cd0e6e03bc013815f06b61dc42318269002600442308047002e51b40248fe925b6068200bc7490b9e4d0c7d680cb05ba468c029848d03f5004e8aa846105060d9410f83c9261200bc0c28131051608a41168f7503123cd411d82331f9e4da47c882b50bd61c4c01b81c904f60ce4415882f255a204c1e681170e6e134c09e825b08de022c431820d042e1c1c30383b08017005c8aa8107063a0bac00580ef0026015c0224013a606001a005c377081e09f400386c5001600bc0778049219e11b448b9107079a218400987371f1d00ae93092db033d00561bd8ed8800f112c0038014802f041c0d3802e801b008400b8b5706262dd49338ae70afe0d6c8aa807326362d245bb801f00562ce418d800d00fa1c4c2a59320805700848aa8b49002e2d5c0398b7706fa4c6c00f831316ea499ca1e8ae6802f005c5bb839300ae02d40158b3922aa15545a4402b802e2ddc0109155169200cc027801f0a8a4e5c229802a809f00848aa8b49002e2ddc1839291066a2b9a015c02b165100ce010929115ce0d348aa8b49002e2ddc1838057115e018a00bc0510722008403a804f162a0b9c5ba92430276005c59c92ad0066433c9bf9100809f01ac0a58391009e2ce4048806c80eb00845738163248603d40a58fad08622ce40278b14802f024c5ba806d00e6005c5ab4073872a0082036c02100da0e545ab406d87224ab401c8ae716ea45545a4837500d6052c18380b280d7058c010404f80d6013c573806d16ea02cc17f805080db053c010406b86ea01468aa8b48809f06f49da8b7480570b040a5400381361a5c001400d804200342c0854909e2137c2778f3e801b0084006858104c600ac27c804f009a0204028404f87760082015c0210b0200ac15d818309ca013c21485ac8057149c0108265077500369598281062a0d74015807f001900ae0158315004207940358549030501ae18a835d241e0a040e19418801b00840f2802b01560c541ae920f001a1f141408073038601ac010402b804207943e2800d05020c541ae80bd00ea01cc03f802b00d71a5c0e3806a805701cc03a800105020e0418a835d068a00ac9b184f3006a49cc0b3806d086501fe293920a80d701ac2d4807e80e73ea403940bd8042160406a8020815700340b7407f80fe02ac82480b120b102ae06f80b9207501fe8179017017e408a035c0ab00d601fc0629016815740a483280b92085029689292aa8143121c8e540938e4a024a04ccf0f0186410a047c733209a20143b240898112023c06280d71e1d023e77f80af208502267899065019e4122043c0851e1e3bd40718f12810b021481480af205d0216072800520c9020e07080dd205101fe035902e804b009409b4075801a193a039c4330fae10aa038c09d01b61daa017c07505be00bc164807108da455492183d10242105a038c07f05b201d40bd402f80ea0b7c8838027084a0ac4039834f082e0c140388075220e01cc20b82df004e10941a782b1051a490c7d6813b01a200ba03fd155082d01c616c851b00e101d603a8007024501d6883800d043e09ca038c05707a101ae07180b720910056006801480c301d40304065802200f49c5405580aa3d647a780b71e95015602a8f4901723d3202ac0c501c63d1a028c3c3028900e600c8196806300c406280b7206100c683480b92055009639b87331a75008e02a81a70435007698a80eb2619005e00b81a70afe0d3c00e839322aa1604098854b16920dd4183802324863eb423692fd0276034405a802515fe00bc594843705661c4c1d54025a2aa2d2439b81e7060e036c04e91070ed62ca41a0891080471dfc17c4017802e041c8aa8be2802f0c1c1ba801706ca0d3c1c9930900ae02d439b802324863eb409d80d1072e21ec43082d504f608645e1802f1731008e183834f115e304200ec017003a444c165401d834e008200bcb15034e041c091400d801a0784010400d80120b14018400984da008c004828b003a009401c81b50426085410b931b22aa023c028832f001a076c431886710b6211400b4039a2aa009400e8009051609b4135926700ee00e40c2807103fa389407991ed1b99) (q (ReplayFast.packedGroup 5 0xc8aa874880070074005848700d24c6c01c80c90052000c07e803d04ce036493982a9001e455403b8024807b01ec03781e70e6600da00bc00b2396120c243931b00720324014801701fa015402183cf22720102001c029012200848aa931b0016007c00e814b0e92016c0018267007a00d401b403d831e029c8e680bc806f027401b402980d60302005c029001601ac0508046801701ac010803d00164c6c06080490746060c02684f90083027c0a2403d805200c201ac05300e500c600e864e805f01ac0368081005d0096012810301d2025a017c06d004200b600e844b00da01ac024803b063642c41c3831b02620074020803d263e51ea00ac57f219e0c0c13e8719122e247448f90a3246221843f3880b03120b5c16a8767002a03ea014c06b0101009e22b8ae2803b004c015400f8062019480d80e3209500260368020800b0014004801d0186033c0369052800b0074002800920760374007401d800a002477f8f070176003e03680988013001400491310112011483d80d7209d0026002800922620222004c0451e3900160048005076e01b40434005a262002400e800f000a3c1c02c8f0f006a3c72002c009003a003c00280e120a600d482f401d9b7e0384746400f808e43bc030819e801300a40078027001200bc0288445005a01fc00e912b1f72125a016c05107524fd2004c0290012009e7528e6f0bee08e2004c02900be11fc04180b30116149c24384851f520024063802d004d020e02f80130052193c817405f80be003c811806d0105017e007802900be02cc004806b20b215c406e84df20c9017e293800f0052123424580571f52002482c80c701ba419427784f1004f3f0c7b690751fc641dc7c1805f215a17ba00ec02720b1003e0148ef51e2617dc00e83cf001e015c7d0401d9b7e111481684df282a095c00e402980523bd46df806d1e1e02a478380851e32022e23f9138810b01b43ae8f0e805b11fc2734029810a02b4057863300da414c0458fa903fe3f7c2438051090a3dac293906d00723f043ba8837107a20b4016920711b200a410f80cd1eb5022e05780ad00da414c74c806b20b502163198085015a408c022903480cb00c4822403f807202fa01dc06d000300ec000808a80771bc4045403781b641a2000c001008a441c01b82e107aa060a01bc05722aa193c022800b0942121c3a4819f23961f2c3c5850102d20512000c03b006e0114000803f02ce019405281bb071d019605b856b008a004401f816727160104032803b220e015c8aa922304821404327804523b600dc2fd878b0e1609c434b838f10120d940e982b501a60ce43d980970172) (ReplayFast.packedGroup 4 0x64571800b000e2d7ca1d829e800f00740058009001a003c033801915c615f4003806d000a052c01980490e66014c01d80db013a4134047892912561c4c40f87e7275e0174038834706da2cdc14b80210315002e002800f06fa028a003c01d00da00143cc809a800b000c0078b61000e001401a80db00cd001600e800f16be052c004800d0cda01b401a809d003e00ec017800520ca2494008800b0049007e00e864f20d5003e1c98067001e0de4826802f12621fb4007837900720d340138396801f455400791070679003e00e800922aa041c0a5801f16a6001c03c89230fda00bc013800e803f007c1c98067003a01b41c9809b060e00e41a69155029602348838b33047e21fc3f38040803f0074183814b000e490c236813b003e1cdc01e802f1682231c430890700d6024c038404180a601c201ec01d060e002400680390afa06cc0a54039803a45540838009001a052c5708375007a2bc40038aef0cda00e201ec01d020e4554570814b0582044a01cc009001a15ec183845e8053014c06d4027860e0c348aa8b34801f003c1cb402580da012a010c191004e0032009c0ab0026069c6894017802e000c009844a802f01b4058400f869e0d345f5400b82ce4c44001801d04ed000e036802b0122014c02780212636018c01491cb002e))) (q (ReplayFast.packedGroup 3 0x6c0124001820e01b48aa8003001200dc0118029000e02d401c800101b6441c04a800d005a0db400f93af0e26041c0018005003205d4008400580da4554001801d001e001401983030a4900e6036800300a6007201bc00322aa01b408380230e92007405a805300da00c401b4029800645543a480b5007e01b4001801d005241ca013cf59004e3c32009c03300fa002a002c0130009005600a8004803b007404d4033803a358a013c0f30009009600e814080430074689401f803a06a200cc01d17ed004600e8c22801f069c002400d803a09d2005c01d1ac1001e00e87ca800b000c00e8005001e0024006814b00ce) (q (ReplayFast.packedGroup 2 0x163d984890055000e0019155001201b40028001016a4d0c01a80db013a12840188017210e13ac0134005a2aa000c000924302761e64005802f003e0014003800f093a0084009830324e9002e00180b5006a036a003c06d22aa000c7d680d1248604ec03a8005001e008400a800a800b000c08391550032) (ReplayFast.packedGroup 0 0x15c00083911f5a000c3958004800700047d683910006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36878 : (runProg 6 (evenMask 217) (s36878,get4 s36878 0) p36878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h64 h72 h76 h79 h80 h84 h88 h103 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s36878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3376,Z7720,(R u1 Z3 1)⟩,⟨Z1003,Z4356,Z1003,Z1003⟩,⟨Z1832,Z5152,Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z6184,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z147,Z3618,(R Z7842 u64 64),Z147⟩,⟨(R u93 Z1281 93),Z4566,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2006 103),Z5441,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2769,Z6588,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z434 65),Z3832,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1415,(R (R Z4793 u72 72) u84 84),Z1415,Z1415⟩,⟨(R u106 Z2186 106),Z5643,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2893,(R Z6855 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4127 u84 84),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1580 93),(R Z4894 u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5803,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3179 u64 64),Z7276,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3454,Z7742,(R u65 Z30 65)⟩,⟨Z1114,Z4415,Z1114,Z1114⟩,⟨Z1853,Z5188,Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R Z6291 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3656,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1333,Z4615,Z1333,Z1333⟩,⟨Z2042,Z5494,Z2042,Z2042⟩,⟨Z2794,(R Z6651 u64 64),Z2794,Z2794⟩⟩,⟨⟨Z491,Z3878,Z491,Z491⟩,⟨(R u29 Z1469 29),(R Z4813 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2225,Z5670,Z2225,Z2225⟩,⟨(R u106 Z2982 106),Z6911,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4155,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u88 Z1647 88),(R Z5086 u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u16 Z2453 16),Z5868,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R Z3234 u64 64),Z7514,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3508,Z7776,(R u65 Z64 65)⟩,⟨Z1146,Z4492,Z1146,Z1146⟩,⟨Z1869,(R Z5354 u84 84),Z1869,Z1869⟩,⟨(R u60 Z2648 60),Z6416,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z291,Z3735,Z291,Z291⟩,⟨Z1360,Z4703,Z1360,Z1360⟩,⟨(R u103 Z2061 103),Z5536,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2833 103),(R Z6712 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z3992 u72 72),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u93 Z1495 93),(R Z4836 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z5712,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3038,Z6987,Z3038,Z3038⟩⟩,⟨⟨Z894,Z4188,Z894,Z894⟩,⟨(R Z1737 u42 42),Z5105,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2508 113),Z6016,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3304,Z7547,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,Z7815,(R u1 Z101 1)⟩,⟨Z1190,Z4532,Z1190,Z1190⟩,⟨Z1949,(R Z5385 u84 84),Z1949,Z1949⟩,⟨Z2731,Z6524,Z2731,Z2731⟩⟩,⟨⟨(R u79 Z343 79),Z3794,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1391,(R Z4756 u72 72),Z1391,Z1391⟩,⟨(R u106 Z2165 106),Z5586,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2872,Z6812,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z556 79),(R Z4026 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1529 93),(R Z4858 u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2307 45),Z5748,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u60 Z3068 60),(R Z7030 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z957,(R Z4308 u84 84),Z957,Z957⟩,⟨(R u103 Z1809 103),Z5128,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2524 49),Z6092,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z7616,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3386,Z7725,(R u1 Z12 1)⟩,⟨(R Z1010 u24 24),Z4368,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1836,Z5159,Z1836,Z1836⟩,⟨(R u49 Z2576 49),Z6204,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3633,(R Z7848 u64 64),(R Z163 u12 12)⟩,⟨Z1304,Z4575,Z1304,Z1304⟩,⟨(R u103 Z2013 103),Z5452,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2775,Z6604,Z2775,Z2775⟩⟩,⟨⟨(R Z455 u77 77),Z3859,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u60 Z1422 60),(R (R Z4798 u72 72) u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2197,Z5652,Z2197,Z2197⟩,⟨(R u113 Z2921 113),Z6861,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4135,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z4900 u72 72),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5809,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3183,(R Z7291 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3470,Z7749,(R u1 Z36 1)⟩,⟨(R u88 Z1122 88),Z4428,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1857,(R Z5317 u84 84),Z1857,Z1857⟩,⟨(R u113 Z2614 113),Z6360,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z257,Z3677,Z257,Z257⟩,⟨Z1344,Z4620,Z1344,Z1344⟩,⟨Z2046,Z5501,Z2046,Z2046⟩,⟨(R Z2808 u39 39),Z6664,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u76 Z497 76),Z3882,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1475 29),(R Z4817 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2236 u111 111),Z5676,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z2994 u124 124),Z6952,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z792 16),Z4168,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5090,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2478,Z5964,Z2478,Z2478⟩,⟨Z3246,Z7523,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,Z7782,(R u65 Z68 65)⟩,⟨(R Z1169 u24 24),Z4498,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z1906 109),(R Z5361 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6432,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z295 u72 72),Z3758,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1374,Z4708,Z1374,Z1374⟩,⟨Z2068,Z5546,Z2068,Z2068⟩,⟨Z2843,Z6726,Z2843,Z2843⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z3999 u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u29 Z1501 29),(R Z4840 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u106 Z2279 106),Z5719,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3048 u124 124),Z6994,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z908,(R Z4270 u84 84),Z908,Z908⟩,⟨(R u106 Z1755 106),Z5111,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2512 113),Z6032,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3311 u124 124),Z7578,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,Z7821,(R u65 Z115 65)⟩,⟨(R u88 Z1231 88),Z4536,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1962,(R Z5403 u84 84),Z1962,Z1962⟩,⟨Z2742,Z6540,Z2742,Z2742⟩⟩,⟨⟨(R u16 Z355 16),Z3810,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1396,(R Z4762 u72 72),Z1396,Z1396⟩,⟨(R u106 Z2173 106),Z5596,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u88 Z2876 88),Z6831,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4031 u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1533 93),(R Z4864 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2316 109),Z5757,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7105,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z962,Z4318,Z962,Z962⟩,⟨Z1820,Z5134,Z1820,Z1820⟩,⟨(R u49 Z2528 49),(R Z6100 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3335,(R Z7632 u64 64),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,Z7733,(R u65 Z20 65)⟩,⟨Z1042,Z4379,Z1042,Z1042⟩,⟨Z1845,Z5164,Z1845,Z1845⟩,⟨(R u49 Z2586 49),Z6224,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3641,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1317,Z4588,Z1317,Z1317⟩,⟨(R u103 Z2022 103),Z5459,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2780,Z6620,Z2780,Z2780⟩⟩,⟨⟨(R Z480 u12 12),Z3864,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u60 Z1431 60),(R Z4802 u72 72),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2210,Z5658,Z2210,Z2210⟩,⟨(R u113 Z2934 113),(R Z6868 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4143,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5075 u84 84),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2364 109),Z5853,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3206,Z7490,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,Z7757,(R u1 Z40 1)⟩,⟨(R u88 Z1132 88),Z4451,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1861,(R Z5334 u84 84),Z1861,Z1861⟩,⟨Z2626,Z6380,Z2626,Z2626⟩⟩,⟨⟨Z267,Z3691,Z267,Z267⟩,⟨Z1352,Z4678,Z1352,Z1352⟩,⟨Z2050,Z5521,Z2050,Z2050⟩,⟨(R u103 Z2816 103),Z6680,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3886,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨(R u93 Z1484 93),(R Z4824 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2241 u111 111),Z5696,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u60 Z3003 60),Z6957,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4174,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5096,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2485 u80 80) u111 111),Z5980,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨(R Z3261 u111 111),Z7539,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨Z87,Z3534,Z7797,Z87⟩,⟨(R Z1173 u24 24),Z4513,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1936,(R Z5371 u84 84),Z1936,Z1936⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6448 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨Z1381,Z4718,Z1381,Z1381⟩,⟨Z2083,Z5572,Z2083,Z2083⟩,⟨(R (R Z2862 u24 24) u64 64),Z6799,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4006 u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u29 Z1505 29),(R Z4847 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2297 45),Z5724,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3054 60),Z7009,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4278 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1765,Z5116,Z1765,Z1765⟩,⟨(R u113 Z2516 113),Z6060,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3315 u124 124),Z7585,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,Z7830,(R u65 Z125 65)⟩,⟨(R u88 (R Z1249 u84 84) 88),Z4547,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z1968,(R Z5408 u84 84),Z1968,Z1968⟩,⟨Z2750,Z6556,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z362 16),Z3820,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1407,(R Z4767 u72 72),Z1407,Z1407⟩,⟨(R u106 Z2177 106),Z5604,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2880,Z6841,Z2880,Z2880⟩⟩,⟨⟨(R u76 Z601 76),(R Z4036 u72 72),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1552,(R Z4871 u72 72),Z1552,Z1552⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z5778,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7172 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z986 u84 84),Z4334,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1824,Z5139,Z1824,Z1824⟩,⟨(R u49 Z2532 49),Z6136,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,Z7705,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3424,Z7738,(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),Z4403,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1849,Z5182,Z1849,Z1849⟩,⟨(R u49 Z2590 49),Z6264,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3647,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,Z4604,Z1327,Z1327⟩,⟨(R (R u103 Z2028 103) u111 111),Z5468,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2785,Z6636,Z2785,Z2785⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3874,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u76 Z1445 76),(R Z4808 u72 72),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2215,Z5663,Z2215,Z2215⟩,⟨(R u60 Z2959 60),Z6875,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z722 u77 77),Z4148,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u88 Z1637 88),(R Z5079 u84 84),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2394 45),Z5859,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,Z7496,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3501,Z7770,(R u1 Z44 1)⟩,⟨(R u88 Z1136 88),Z4467,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1865,(R Z5346 u84 84),Z1865,Z1865⟩,⟨(R u60 Z2642 60),Z6396,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z281,Z3719,Z281,Z281⟩,⟨Z1356,Z4694,Z1356,Z1356⟩,⟨(R Z2055 u39 39),Z5530,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2823 103),Z6696,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z3986 u72 72) u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1489 93),(R Z4829 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2250 60),Z5703,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3011,Z6965,Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4183,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1733 u42 42),Z5101,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2494 49),Z6000,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3294,Z7543,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,Z7803,(R u1 Z91 1)⟩,⟨(R u88 Z1181 88),Z4519,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1945,(R Z5378 u84 84),Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z6508,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3769,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1385,(R (R Z4752 u72 72) u84 84),Z1385,Z1385⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5577,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2867,(R Z6805 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z548 76),(R Z4012 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1509 29),(R Z4853 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2301 45),Z5742,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3061 60),Z7016,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z936,(R Z4295 u84 84),Z936,Z936⟩,⟨(R Z1791 u39 39),Z5123,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2520 113),Z6076,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3319,Z7606,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z7835,(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z4552,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1974,Z5426,Z1974,Z1974⟩,⟨Z2762,Z6572,Z2762,Z2762⟩⟩,⟨⟨(R u16 Z371 16),Z3826,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1411,(R (R Z4787 u72 72) u84 84),Z1411,Z1411⟩,⟨(R u106 Z2182 106),Z5613,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u88 Z2884 88),Z6848,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4046 u72 72),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1557 29),(R Z4889 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2333 45),Z5784,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7242,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z993,Z4350,Z993,Z993⟩,⟨Z1828,Z5146,Z1828,Z1828⟩,⟨(R u113 Z2552 113),Z6156,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3357,Z7712,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,Z7721,(R u1 Z4 1)⟩,⟨Z1004,Z4362,Z1004,Z1004⟩,⟨Z1833,Z5153,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6192,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z153,Z3619,Z7844,Z153⟩,⟨(R u93 Z1286 93),Z4568,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2007 103),Z5443,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2772,Z6592,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z441 65),Z3835,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1417 60),(R (R Z4794 u72 72) u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2187 106),Z5645,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u49 Z2895 49),Z6856,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4128 u84 84),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z4896 u72 72),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2357 109),Z5805,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3180 u64 64),Z7278,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,Z7743,(R u65 Z32 65)⟩,⟨(R Z1116 u24 24),Z4422,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1854,Z5189,Z1854,Z1854⟩,⟨(R u113 Z2605 113),(R Z6292 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3671,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1335,Z4616,Z1335,Z1335⟩,⟨Z2043,Z5497,Z2043,Z2043⟩,⟨Z2796,(R Z6652 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u106 Z492 106),Z3879,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1470 29),(R Z4814 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2229,Z5671,Z2229,Z2229⟩,⟨(R u106 Z2989 106),Z6946,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4156,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u88 Z1650 88),(R Z5087 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2456 u64 64),Z5874,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3235 u64 64),Z7516,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3510,Z7777,(R u65 Z65 65)⟩,⟨Z1148,Z4494,Z1148,Z1148⟩,⟨Z1870,(R Z5357 u84 84),Z1870,Z1870⟩,⟨Z2651,Z6420,Z2651,Z2651⟩⟩,⟨⟨Z292,Z3737,Z292,Z292⟩,⟨Z1368,Z4704,Z1368,Z1368⟩,⟨(R u103 Z2062 103),Z5537,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2835,Z6718,Z2835,Z2835⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z3994 u72 72),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1497 93),(R Z4837 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2273,Z5713,Z2273,Z2273⟩,⟨Z3043,Z6990,Z3043,Z3043⟩⟩,⟨⟨Z904,(R Z4254 u84 84),Z904,Z904⟩,⟨(R u106 Z1749 106),Z5106,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2509 113),Z6020,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3305,Z7552,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3574,(R Z7817 u64 64),(R u1 Z102 1)⟩,⟨Z1193,Z4533,Z1193,Z1193⟩,⟨Z1950,(R Z5386 u84 84),Z1950,Z1950⟩,⟨Z2734,Z6528,Z2734,Z2734⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3795,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1393,(R Z4757 u72 72),Z1393,Z1393⟩,⟨(R u106 Z2166 106),Z5588,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u88 Z2873 88),Z6813,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4027 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1530 93),(R Z4859 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2312 45),Z5749,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3072 60),(R Z7035 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z958,(R Z4310 u84 84),Z958,Z958⟩,⟨Z1815,Z5129,Z1815,Z1815⟩,⟨(R u49 Z2525 49),Z6093,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3327,Z7618,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3395,Z7730,(R u1 Z15 1)⟩,⟨(R Z1011 u24 24),Z4370,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1837,Z5160,Z1837,Z1837⟩,⟨(R u49 Z2577 49),Z6208,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z164,Z3635,(R Z7851 u64 64),Z164⟩,⟨Z1307,Z4576,Z1307,Z1307⟩,⟨(R u103 Z2015 103),Z5454,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2776,Z6608,Z2776,Z2776⟩⟩,⟨⟨Z459,Z3860,Z459,Z459⟩,⟨Z1424,(R Z4799 u72 72),Z1424,Z1424⟩,⟨Z2198,Z5653,Z2198,Z2198⟩,⟨(R u113 Z2927 113),(R Z6862 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z696,Z4136,Z696,Z696⟩,⟨(R u93 Z1592 93),(R Z4903 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5810,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3195,(R Z7292 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,Z7752,(R u1 Z37 1)⟩,⟨(R u88 Z1124 88),Z4432,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1858,(R Z5322 u84 84),Z1858,Z1858⟩,⟨(R u113 Z2615 113),Z6368,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z261,Z3679,Z261,Z261⟩,⟨Z1347,Z4674,Z1347,Z1347⟩,⟨Z2047,Z5502,Z2047,Z2047⟩,⟨Z2809,Z6668,Z2809,Z2809⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3883,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u29 Z1477 29),(R Z4820 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2237 u111 111),Z5678,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2999,Z6953,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z793 16),Z4170,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5091,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2482 u111 111),Z5968,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R Z3258 u111 111),Z7525,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3530,Z7785,(R u65 Z69 65)⟩,⟨(R Z1170 u24 24),Z4506,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5362 u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2677 u84 84),Z6436,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z296 u72 72),Z3759,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1375,Z4714,Z1375,Z1375⟩,⟨Z2070,Z5549,Z2070,Z2070⟩,⟨Z2846,Z6793,Z2846,Z2846⟩⟩,⟨⟨(R u76 Z541 76),(R Z4002 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1502 29),(R Z4843 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z5720,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R Z3049 u124 124),Z6995,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z926,(R Z4274 u84 84),Z926,Z926⟩,⟨(R u106 Z1756 106),Z5113,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2513 113),Z6036,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3312 u124 124),Z7580,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,(R Z7822 u64 64),(R u65 Z116 65)⟩,⟨(R u88 Z1236 88),Z4538,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1963,(R Z5404 u84 84),Z1963,Z1963⟩,⟨Z2743,Z6544,Z2743,Z2743⟩⟩,⟨⟨Z357,Z3813,Z357,Z357⟩,⟨Z1402,(R Z4763 u72 72),Z1402,Z1402⟩,⟨(R u106 Z2174 106),Z5598,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2877,Z6833,Z2877,Z2877⟩⟩,⟨⟨(R u76 Z595 76),(R Z4032 u72 72),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1534 93),(R Z4866 u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2322 109),Z5759,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7153,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z983 u84 84),Z4326,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1821,Z5136,Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z6120,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3337,Z7688,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z7734,(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z4384,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,Z5178,Z1846,Z1846⟩,⟨(R u49 Z2587 49),Z6228,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3642,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1321,Z4599,Z1321,Z1321⟩,⟨(R (R u103 Z2024 103) u111 111),Z5460,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2781,Z6624,Z2781,Z2781⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3866,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R Z1434 u12 12),(R Z4803 u72 72),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2211,Z5659,Z2211,Z2211⟩,⟨Z2946,Z6869,Z2946,Z2946⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4145,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1606,(R Z5076 u84 84),Z1606,Z1606⟩,⟨(R u109 Z2365 109),Z5855,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3207,Z7493,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,Z7761,(R u1 Z41 1)⟩,⟨(R u88 Z1133 88),Z4452,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1862,(R Z5335 u84 84),Z1862,Z1862⟩,⟨Z2628,Z6384,Z2628,Z2628⟩⟩,⟨⟨Z269,Z3696,Z269,Z269⟩,⟨Z1353,Z4679,Z1353,Z1353⟩,⟨(R Z2051 u39 39),Z5526,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2819 103),Z6684,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z502,(R Z3978 u72 72),Z502,Z502⟩,⟨(R u93 Z1485 93),(R Z4825 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2242,Z5698,Z2242,Z2242⟩,⟨(R u60 Z3005 60),(R Z6958 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4175,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5097,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2486 u80 80) u111 111),Z5988,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨(R Z3263 u111 111),Z7540,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z7798,Z88⟩,⟨(R u88 Z1175 88),Z4515,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1937,(R Z5373 u84 84),Z1937,Z1937⟩,⟨Z2681,Z6496,Z2681,Z2681⟩⟩,⟨⟨(R Z321 u15 15),Z3763,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1382,Z4719,Z1382,Z1382⟩,⟨(R u45 Z2096 45),Z5573,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6800,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4007 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u29 Z1506 29),(R Z4848 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2298 45),Z5738,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3055 60),Z7010,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4280 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1787 u39 39),Z5117,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2517 113),Z6064,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3316 u124 124),Z7586,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R Z7832 u64 64),(R u65 Z126 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z4548,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1969,(R Z5410 u84 84),Z1969,Z1969⟩,⟨Z2754,Z6560,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z364 16),Z3823,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1408,(R (R Z4784 u72 72) u84 84),Z1408,Z1408⟩,⟨(R u106 Z2178 106),Z5606,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u88 Z2881 88),Z6842,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4042 u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1553,(R Z4872 u72 72),Z1553,Z1553⟩,⟨Z2329,Z5779,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7207,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z988,Z4335,Z988,Z988⟩,⟨Z1825,Z5142,Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z6140,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,Z7706,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,Z7739,(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z4404,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z5183,Z1850,Z1850⟩,⟨(R u49 Z2591 49),Z6268,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1328,Z4606,Z1328,Z1328⟩,⟨(R (R u103 Z2029 103) u111 111),Z5475,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2786,Z6640,Z2786,Z2786⟩⟩,⟨⟨(R u76 Z486 76),Z3875,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1451 76),(R Z4809 u72 72),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2217,Z5666,Z2217,Z2217⟩,⟨(R u60 Z2961 60),Z6876,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u79 Z767 79),Z4151,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1639,(R Z5082 u84 84),Z1639,Z1639⟩,⟨Z2435,Z5862,Z2435,Z2435⟩,⟨Z3229,Z7498,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3503,Z7771,(R u1 Z45 1)⟩,⟨(R u88 Z1137 88),Z4470,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1866,(R Z5347 u84 84),Z1866,Z1866⟩,⟨(R u60 Z2645 60),(R Z6400 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z282,Z3721,Z282,Z282⟩,⟨Z1357,Z4695,Z1357,Z1357⟩,⟨(R u103 Z2057 103),Z5531,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2827 103),(R Z6700 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z512,(R (R Z3988 u72 72) u84 84),Z512,Z512⟩,⟨(R u93 Z1490 93),(R Z4832 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2259 60),Z5704,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3012,Z6969,Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4184,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1734 u42 42),Z5102,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2505 49),Z6004,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3298,Z7544,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,Z7806,(R u1 Z92 1)⟩,⟨(R u88 Z1182 88),Z4520,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1946,(R Z5380 u84 84),Z1946,Z1946⟩,⟨(R u113 Z2713 113),Z6512,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3773,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1386,(R Z4753 u72 72),Z1386,Z1386⟩,⟨(R u109 Z2121 109),Z5579,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,Z6807,Z2868,Z2868⟩⟩,⟨⟨(R u79 Z550 79),(R Z4014 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1510 29),(R Z4854 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2303 45),Z5743,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3062 60),Z7017,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z941,(R Z4296 u84 84),Z941,Z941⟩,⟨(R u103 Z1796 103),Z5125,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2521 113),Z6080,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3320,Z7610,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R Z7836 u64 64),(R u65 Z130 65)⟩,⟨Z1254,Z4553,Z1254,Z1254⟩,⟨Z1975,Z5432,Z1975,Z1975⟩,⟨Z2763,Z6576,Z2763,Z2763⟩⟩,⟨⟨(R Z376 u24 24),Z3827,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1412,(R (R Z4788 u72 72) u84 84),Z1412,Z1412⟩,⟨(R u106 Z2183 106),Z5620,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u88 Z2885 88),Z6849,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4047 u72 72),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1564 29),(R Z4890 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2337 45),Z5785,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7246,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z997,Z4351,Z997,Z997⟩,⟨Z1829,Z5147,Z1829,Z1829⟩,⟨(R u113 Z2553 113),Z6160,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3359,Z7715,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R Z7722 u64 64),(R u1 Z5 1)⟩,⟨Z1005,Z4363,Z1005,Z1005⟩,⟨Z1834,Z5155,Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z6196,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z160,Z3620,(R Z7845 u64 64),Z160⟩,⟨(R u93 Z1287 93),Z4571,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2009 103),Z5449,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2773,Z6596,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1418,(R (R Z4795 u72 72) u84 84),Z1418,Z1418⟩,⟨(R u106 Z2188 106),Z5646,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u49 Z2908 49),Z6857,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4130,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1583 93),(R Z4897 u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2358 109),Z5806,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3181 u64 64),Z7281,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,Z7746,(R u65 Z34 65)⟩,⟨(R Z1117 u24 24),Z4426,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1855,Z5192,Z1855,Z1855⟩,⟨(R u113 Z2612 113),Z6349,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨Z1336,Z4618,Z1336,Z1336⟩,⟨Z2044,Z5498,Z2044,Z2044⟩,⟨Z2802,Z6656,Z2802,Z2802⟩⟩,⟨⟨(R u106 Z495 106),Z3880,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1473 29),(R Z4815 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2230,Z5674,Z2230,Z2230⟩,⟨(R u106 Z2991 106),Z6948,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4166,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R Z1655 u80 80),Z5088,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2473,Z5956,Z2473,Z2473⟩,⟨Z3237,Z7519,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3512,Z7780,(R u65 Z66 65)⟩,⟨Z1161,Z4495,Z1161,Z1161⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5358 u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2660,Z6424,Z2660,Z2660⟩⟩,⟨⟨Z293,Z3739,Z293,Z293⟩,⟨Z1369,Z4706,Z1369,Z1369⟩,⟨(R u103 Z2064 103),Z5540,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2840,Z6720,Z2840,Z2840⟩⟩,⟨⟨(R Z536 u12 12),(R Z3996 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4838 u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u76 Z2275 76),Z5715,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3046 u124 124),(R Z6991 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z906,(R Z4258 u84 84),Z906,Z906⟩,⟨Z1750,Z5109,Z1750,Z1750⟩,⟨(R u113 Z2510 113),Z6024,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3306,Z7559,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,Z7818,(R u1 Z103 1)⟩,⟨Z1200,Z4534,Z1200,Z1200⟩,⟨Z1956,(R Z5388 u84 84),Z1956,Z1956⟩,⟨Z2736,(R Z6532 u64 64),Z2736,Z2736⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3799,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1394,(R Z4758 u72 72),Z1394,Z1394⟩,⟨(R u106 Z2170 106),Z5593,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2874,Z6816,Z2874,Z2874⟩⟩,⟨⟨Z558,(R Z4028 u72 72),Z558,Z558⟩,⟨(R u93 Z1531 93),(R Z4862 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2314 109),Z5752,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7036 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z959,(R Z4311 u84 84),Z959,Z959⟩,⟨Z1818,Z5132,Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z6095,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3328,Z7621,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3399,(R Z7731 u64 64),(R u1 Z18 1)⟩,⟨(R Z1014 u24 24),Z4376,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1838,Z5161,Z1838,Z1838⟩,⟨(R u49 Z2578 49),Z6212,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3637,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1309,Z4583,Z1309,Z1309⟩,⟨(R u103 Z2016 103),Z5455,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2777,Z6612,Z2777,Z2777⟩⟩,⟨⟨Z465,Z3861,Z465,Z465⟩,⟨(R u60 Z1426 60),(R Z4800 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2199,Z5654,Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z6863,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z714,Z4138,Z714,Z714⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5073 u84 84),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5812,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3198,Z7312,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R Z7753 u64 64),(R u1 Z38 1)⟩,⟨(R u88 Z1125 88),Z4435,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1859,(R Z5328 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z6372,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z262,Z3689,Z262,Z262⟩,⟨Z1348,Z4675,Z1348,Z1348⟩,⟨Z2048,Z5510,Z2048,Z2048⟩,⟨(R Z2810 u39 39),(R Z6672 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u76 Z499 76),Z3884,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1478 29),(R Z4821 u72 72),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R Z2238 u111 111),Z5693,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u60 Z3000 60),Z6954,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u16 Z797 16),Z4171,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5092,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2483 u80 80) u111 111),Z5976,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3259,Z7531,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3531,Z7789,(R u65 Z70 65)⟩,⟨(R Z1171 u24 24),Z4507,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5367 u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6440,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z297 u72 72),Z3760,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1378,Z4715,Z1378,Z1378⟩,⟨Z2073,Z5553,Z2073,Z2073⟩,⟨Z2852,Z6795,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z542 76),(R Z4003 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1503 29),(R Z4844 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z5721,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨(R Z3050 u124 124),Z7002,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z929,(R Z4276 u84 84),Z929,Z929⟩,⟨(R u106 Z1758 106),Z5114,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2514 113),Z6049,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3313 u124 124),Z7582,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3585,Z7823,(R u65 Z117 65)⟩,⟨(R u88 Z1242 88),Z4539,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1964,(R Z5406 u84 84),Z1964,Z1964⟩,⟨Z2748,Z6548,Z2748,Z2748⟩⟩,⟨⟨(R u16 Z358 16),Z3816,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1403,(R Z4764 u72 72),Z1403,Z1403⟩,⟨(R u106 Z2175 106),Z5599,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2878,Z6839,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z599 76),(R Z4034 u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1535 93),(R Z4867 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2323 109),Z5760,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7158,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z984 u84 84),Z4327,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1822,Z5137,Z1822,Z1822⟩,⟨(R u49 Z2530 49),Z6128,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3339,Z7698,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,Z7735,(R u65 Z22 65)⟩,⟨(R u29 Z1056 29),Z4386,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1847,Z5179,Z1847,Z1847⟩,⟨(R u49 Z2588 49),(R Z6232 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3644,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1322,Z4602,Z1322,Z1322⟩,⟨(R (R u103 Z2025 103) u111 111),Z5462,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2782,(R Z6628 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3868,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1440,(R Z4804 u72 72),Z1440,Z1440⟩,⟨Z2212,Z5661,Z2212,Z2212⟩,⟨(R u60 Z2947 60),Z6872,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4146,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u16 Z1612 16),(R Z5077 u84 84),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u45 Z2383 45),Z5856,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3208,Z7494,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R Z7762 u64 64),(R u1 Z42 1)⟩,⟨(R u88 Z1134 88),Z4454,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1863,(R Z5340 u84 84),Z1863,Z1863⟩,⟨(R u60 Z2636 60),Z6388,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z270,Z3716,Z270,Z270⟩,⟨Z1354,Z4687,Z1354,Z1354⟩,⟨(R Z2052 u39 39),Z5527,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2821 103),(R Z6688 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u106 Z503 106),(R Z3979 u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1486 93),(R Z4826 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2247,Z5700,Z2247,Z2247⟩,⟨(R u60 Z3006 60),Z6960,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4176,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5098,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),Z5992,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3292,Z7541,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3538,Z7801,(R u1 Z89 1)⟩,⟨(R u88 Z1179 88),Z4516,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1940,(R Z5376 u84 84),Z1940,Z1940⟩,⟨(R u49 Z2682 49),Z6500,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3765,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1383,Z4730,Z1383,Z1383⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5575,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6801,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4008 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1507 29),(R Z4849 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2299 45),Z5739,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3056 60),Z7011,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4292 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1788 u39 39),Z5121,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2518 113),Z6068,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3317,(R Z7587 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3594,Z7833,(R u65 Z127 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4550,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1971,(R Z5411 u84 84),Z1971,Z1971⟩,⟨Z2755,Z6564,Z2755,Z2755⟩⟩,⟨⟨Z366,Z3824,Z366,Z366⟩,⟨Z1409,(R (R Z4785 u72 72) u84 84),Z1409,Z1409⟩,⟨(R u106 Z2179 106),Z5608,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u88 Z2882 88),Z6843,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4043 u72 72),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1554 29),(R Z4874 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),Z5781,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7216,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z991,Z4336,Z991,Z991⟩,⟨Z1826,Z5143,Z1826,Z1826⟩,⟨(R u113 Z2550 113),Z6148,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3353,Z7707,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R Z7740 u64 64),(R u65 Z27 65)⟩,⟨Z1091,Z4407,Z1091,Z1091⟩,⟨Z1851,Z5185,Z1851,Z1851⟩,⟨(R u113 Z2602 113),Z6272,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3651,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1329,Z4607,Z1329,Z1329⟩,⟨Z2030,Z5476,Z2030,Z2030⟩,⟨Z2787,Z6644,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z488 76),Z3876,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z4811 u72 72),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2223,Z5667,Z2223,Z2223⟩,⟨Z2964,(R Z6877 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4152,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u88 Z1641 88),(R Z5083 u84 84),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u16 Z2448 16),Z5864,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨(R Z3232 u64 64),Z7499,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,Z7774,(R u65 Z62 65)⟩,⟨Z1138,Z4471,Z1138,Z1138⟩,⟨Z1867,(R Z5351 u84 84),Z1867,Z1867⟩,⟨(R u60 Z2646 60),Z6408,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z283,Z3722,Z283,Z283⟩,⟨Z1358,Z4696,Z1358,Z1358⟩,⟨(R u103 Z2058 103),Z5532,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2830 103),Z6704,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z528,(R Z3990 u72 72),Z528,Z528⟩,⟨(R u93 Z1492 93),(R Z4833 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u106 Z2269 106),Z5708,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3015,Z6984,Z3015,Z3015⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4186,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5103,Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z6008,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3299,(R Z7545 u64 64),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,Z7810,(R u1 Z99 1)⟩,⟨(R u88 Z1183 88),Z4530,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1947,(R Z5381 u84 84),Z1947,Z1947⟩,⟨(R u113 Z2714 113),Z6516,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3774,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1388,(R Z4754 u72 72),Z1388,Z1388⟩,⟨(R u109 Z2122 109),Z5580,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2870 88),Z6810,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4015 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1527 93),(R Z4855 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2305 45),Z5745,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3066 60),Z7020,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z953,(R Z4300 u84 84),Z953,Z953⟩,⟨(R u103 Z1797 103),Z5126,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2522,Z6084,Z2522,Z2522⟩,⟨Z3323,Z7612,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z7838,Z139⟩,⟨(R u29 Z1255 29),Z4555,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z5434,Z1976,Z1976⟩,⟨Z2764,Z6580,Z2764,Z2764⟩⟩,⟨⟨Z406,Z3829,Z406,Z406⟩,⟨Z1413,(R (R Z4789 u72 72) u84 84),Z1413,Z1413⟩,⟨(R u106 Z2184 106),Z5638,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u88 Z2886 88),Z6850,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4048 u72 72),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1566 29),(R Z4892 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2338 45),Z5788,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7266,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z998,Z4352,Z998,Z998⟩,⟨Z1830,Z5148,Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R Z6168 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3373,Z7716,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3385,Z7724,(R u1 Z11 1)⟩,⟨Z1009,Z4364,Z1009,Z1009⟩,⟨Z1835,Z5156,Z1835,Z1835⟩,⟨Z2575,Z6200,Z2575,Z2575⟩⟩,⟨⟨(R Z162 u12 12),Z3632,Z7846,(R Z162 u12 12)⟩,⟨(R u93 Z1292 93),Z4572,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2010 103),Z5450,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2774,(R Z6600 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z447 65),Z3858,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1420 60),(R (R Z4797 u72 72) u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2189,Z5649,Z2189,Z2189⟩,⟨Z2916,Z6858,Z2916,Z2916⟩⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,⟨(R u93 Z1590 93),(R Z4899 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z5807,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3182 u64 64),Z7285,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3458,Z7748,Z35⟩,⟨(R Z1119 u24 24),Z4427,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1856,(R Z5314 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6352,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z251,Z3675,Z251,Z251⟩,⟨Z1337,Z4619,Z1337,Z1337⟩,⟨Z2045,Z5499,Z2045,Z2045⟩,⟨Z2805,Z6660,Z2805,Z2805⟩⟩,⟨⟨(R u76 Z496 76),Z3881,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1474 29),(R Z4816 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2235,Z5675,Z2235,Z2235⟩,⟨(R u106 Z2992 106),Z6951,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u16 Z791 16),Z4167,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5089,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2475,Z5960,Z2475,Z2475⟩,⟨Z3242,(R Z7521 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3527,(R Z7781 u64 64),(R u65 Z67 65)⟩,⟨Z1167,Z4496,Z1167,Z1167⟩,⟨(R u109 Z1905 109),(R Z5359 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2675 u124 124),Z6428,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z294 u72 72),Z3756,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1370,Z4707,Z1370,Z1370⟩,⟨Z2067,Z5541,Z2067,Z2067⟩,⟨Z2841,Z6725,Z2841,Z2841⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R Z3998 u72 72),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨Z1500,(R Z4839 u72 72),Z1500,Z1500⟩,⟨(R u76 Z2277 76),Z5716,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3047 u124 124),Z6992,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z907,(R Z4266 u84 84),Z907,Z907⟩,⟨(R u106 Z1753 106),Z5110,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2511 113),(R Z6028 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3310,(R Z7566 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3577,Z7820,(R u1 Z104 1)⟩,⟨(R u88 Z1229 88),Z4535,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1957,(R Z5389 u84 84),Z1957,Z1957⟩,⟨Z2737,Z6536,Z2737,Z2737⟩⟩,⟨⟨Z354,Z3800,Z354,Z354⟩,⟨Z1395,(R Z4759 u72 72),Z1395,Z1395⟩,⟨(R u106 Z2171 106),Z5594,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u88 Z2875 88),(R Z6817 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4030 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1532 93),(R Z4863 u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2315 109),Z5756,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7087,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z960,(R Z4312 u84 84),Z960,Z960⟩,⟨Z1819,Z5133,Z1819,Z1819⟩,⟨(R u49 Z2527 49),Z6096,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3333,Z7625,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,(R Z7732 u64 64),(R u65 Z19 65)⟩,⟨(R Z1015 u24 24),Z4378,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1839,Z5163,Z1839,Z1839⟩,⟨(R u49 Z2579 49),Z6216,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3639,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1310,Z4584,Z1310,Z1310⟩,⟨(R u103 Z2019 103),Z5458,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2779,Z6616,Z2779,Z2779⟩⟩,⟨⟨Z476,Z3863,Z476,Z476⟩,⟨(R u60 Z1428 60),(R Z4801 u72 72),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2209,Z5657,Z2209,Z2209⟩,⟨(R u113 Z2933 113),Z6864,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z715,Z4142,Z715,Z715⟩,⟨(R u93 Z1594 93),(R Z5074 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2363 109),Z5813,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3205,Z7390,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3493,Z7754,(R u1 Z39 1)⟩,⟨Z1128,Z4450,Z1128,Z1128⟩,⟨Z1860,(R Z5330 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z6376,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z263,Z3690,Z263,Z263⟩,⟨Z1349,Z4676,Z1349,Z1349⟩,⟨Z2049,Z5516,Z2049,Z2049⟩,⟨Z2815,Z6676,Z2815,Z2815⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3885,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u29 Z1483 29),(R Z4822 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2240 u111 111),Z5694,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u60 Z3002 60),Z6956,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 (R (R Z800 u12 12) u15 15) 16),Z4172,(R u16 (R (R Z800 u12 12) u15 15) 16),(R u16 (R (R Z800 u12 12) u15 15) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5093,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2484 u80 80) u111 111),Z5977,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨(R Z3260 u111 111),Z7533,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3533,(R Z7790 u64 64),(R u65 Z71 65)⟩,⟨(R Z1172 u24 24),Z4512,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1924,(R Z5368 u84 84),Z1924,Z1924⟩,⟨(R (R Z2679 u84 84) u124 124),Z6444,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z299 u72 72),Z3761,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1380,Z4716,Z1380,Z1380⟩,⟨(R Z2082 u72 72),Z5554,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2861 u64 64),Z6798,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4004 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u29 Z1504 29),(R Z4845 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u76 Z2286 76),Z5723,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3051,Z7003,Z3051,Z3051⟩⟩,⟨⟨(R Z930 u84 84),(R Z4277 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1761,Z5115,Z1761,Z1761⟩,⟨(R u113 Z2515 113),Z6052,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3314,Z7583,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3586,Z7825,(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z4546,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1967,(R Z5407 u84 84),Z1967,Z1967⟩,⟨Z2749,Z6552,Z2749,Z2749⟩⟩,⟨⟨Z360,Z3818,Z360,Z360⟩,⟨Z1406,(R Z4766 u72 72),Z1406,Z1406⟩,⟨(R u106 Z2176 106),Z5603,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u88 Z2879 88),Z6840,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4035 u72 72),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1536 93),(R Z4870 u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2325 109),Z5774,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,Z7165,Z3105,Z3105⟩⟩,⟨⟨(R Z985 u84 84),Z4332,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1823,Z5138,Z1823,Z1823⟩,⟨(R u49 Z2531 49),Z6132,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3341,Z7699,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,Z7736,(R u65 Z23 65)⟩,⟨(R u29 Z1057 29),Z4402,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1848,Z5181,Z1848,Z1848⟩,⟨(R u49 Z2589 49),Z6252,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3645,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1323,Z4603,Z1323,Z1323⟩,⟨(R (R u103 Z2027 103) u111 111),Z5464,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2784,Z6632,Z2784,Z2784⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3873,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u76 Z1442 76),(R Z4807 u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2214,Z5662,Z2214,Z2214⟩,⟨(R u60 Z2950 60),(R Z6873 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4147,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5078 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2385 45),Z5858,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,Z7495,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,Z7769,(R u1 Z43 1)⟩,⟨(R u88 Z1135 88),Z4455,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1864,(R Z5342 u84 84),Z1864,Z1864⟩,⟨(R u60 Z2637 60),Z6392,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z273,Z3718,Z273,Z273⟩,⟨Z1355,Z4692,Z1355,Z1355⟩,⟨(R Z2053 u39 39),Z5528,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2822,Z6692,Z2822,Z2822⟩⟩,⟨⟨(R u106 Z504 106),(R Z3980 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1488 93),(R Z4827 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2248 60),Z5701,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3009 60),Z6963,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4182,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z5100,Z1712,Z1712⟩,⟨(R u49 Z2493 49),Z5996,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3293,Z7542,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3539,(R Z7802 u64 64),(R u1 Z90 1)⟩,⟨(R u88 Z1180 88),Z4518,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1943,(R Z5377 u84 84),Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z6504,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3767,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1384,Z4731,Z1384,Z1384⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5576,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6802,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4011 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1508 29),(R Z4850 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2300 45),Z5741,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3060 60),(R Z7015 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z934,(R Z4294 u84 84),Z934,Z934⟩,⟨Z1789,Z5122,Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z6072,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3318,Z7597,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,Z7834,(R u65 Z128 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z4551,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1972,(R Z5417 u84 84),Z1972,Z1972⟩,⟨Z2757,(R Z6568 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u16 Z368 16),Z3825,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1410,(R (R Z4786 u72 72) u84 84),Z1410,Z1410⟩,⟨(R u106 Z2180 106),Z5612,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2883,(R Z6847 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u76 Z607 76),(R Z4044 u72 72),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1555 29),(R Z4875 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z5782,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7221,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z992,Z4347,Z992,Z992⟩,⟨Z1827,Z5144,Z1827,Z1827⟩,⟨(R u113 Z2551 113),Z6152,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3355,Z7710,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3452,Z7741,(R u65 Z29 65)⟩,⟨Z1095,Z4414,Z1095,Z1095⟩,⟨Z1852,Z5186,Z1852,Z1852⟩,⟨(R u113 Z2603 113),Z6280,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3653,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1330,Z4608,Z1330,Z1330⟩,⟨Z2041,Z5480,Z2041,Z2041⟩,⟨Z2791,Z6648,Z2791,Z2791⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3877,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u29 Z1468 29),(R Z4812 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2224,Z5668,Z2224,Z2224⟩,⟨(R u106 Z2978 106),(R Z6883 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4154,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u88 Z1643 88),(R Z5084 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u16 Z2450 16),Z5865,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R Z3233 u64 64),(R Z7500 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,(R Z7775 u64 64),(R u65 Z63 65)⟩,⟨Z1140,Z4476,Z1140,Z1140⟩,⟨Z1868,(R Z5353 u84 84),Z1868,Z1868⟩,⟨Z2647,Z6412,Z2647,Z2647⟩⟩,⟨⟨Z290,Z3724,Z290,Z290⟩,⟨Z1359,Z4702,Z1359,Z1359⟩,⟨(R u103 Z2059 103),Z5533,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2832 103),(R Z6708 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z532,(R Z3991 u72 72),Z532,Z532⟩,⟨(R u93 Z1493 93),(R Z4834 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u106 Z2270 106),Z5711,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3018,Z6986,Z3018,Z3018⟩⟩,⟨⟨Z883,Z4187,Z883,Z883⟩,⟨(R Z1736 u42 42),Z5104,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2507 113),Z6012,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3300,Z7546,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3568,(R Z7811 u64 64),(R u1 Z100 1)⟩,⟨(R u88 Z1184 88),Z4531,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1948,(R Z5384 u84 84),Z1948,Z1948⟩,⟨(R u113 Z2720 113),Z6520,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3793,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1390,(R Z4755 u72 72),Z1390,Z1390⟩,⟨(R u106 Z2164 106),Z5582,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2871,Z6811,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z555 79),(R Z4016 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1528 93),(R Z4857 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2306 45),Z5746,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3067 60),Z7029,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z954,(R Z4306 u84 84),Z954,Z954⟩,⟨(R u103 Z1808 103),Z5127,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2523 49),Z6088,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3325,Z7613,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3616,Z7840,Z141⟩,⟨(R u29 Z1261 29),Z4556,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2004 103),Z5438,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2768,Z6584,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z408 1),Z3830,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,(R (R Z4790 u72 72) u84 84),Z1414,Z1414⟩,⟨(R u106 Z2185 106),Z5641,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2887,Z6851,Z2887,Z2887⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4126 u84 84),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1568 29),(R Z4893 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2339 45),Z5802,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,Z7267,Z3158,Z3158⟩⟩,⟨⟨Z999,Z4355,Z999,Z999⟩,⟨Z1831,Z5151,Z1831,Z1831⟩,⟨(R u113 Z2555 113),Z6180,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3375,Z7719,Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36878 ok36878)
