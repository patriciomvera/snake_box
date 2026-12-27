import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s37455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 140753998577782) (lf 57349)) (node (lf 130303739076749) (lf 1117009266760155220) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 8855401020266358947884) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363565) (lf 140750642962500) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 11363464594523139899412) (lf 783705504295010320) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1007699) (lf 8265096207105371308084) (lf 1007699) (lf 1007699)) (node (lf 140204444672183) (lf 108863462883336) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5704425491) (lf 819747502097350696) (lf 5704425491) (lf 5704425491)) (node (lf 17114325167) (lf 783713200876404766) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 9372026963314640552008) (lf 7315693637) (lf 7315693637)) (node (lf 141304358969585) (lf 96766553423886) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 30239724216359) (lf 1116991671687995444) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852041) (lf 9371765736944066543656) (lf 48933703852041) (lf 48933703852041)) (node (lf 9150666052579047833768) (lf 1062934733740933134) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195173) (lf 1044925280483475492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3440993) (lf 1153035867104346182) (lf 1597575)) (node (lf 97318524510375) (lf 1144031961552699427) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762089264516544363790356) (lf 819750793988456494) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107210014928) (lf 127551604064344) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11610988677) (lf 89619861864464) (lf 11610988677) (lf 11610988677)) (node (lf 1396180759362191382) (lf 8264961079325340647440) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 15101321431) (lf 1080963973643763766) (lf 15101321431) (lf 15101321431)) (node (lf 66528440295513) (lf 1044943972181000200) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1269907) (lf 819749701120606252) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 819741997895434270) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 9372026971011221946454) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 1044949469739221012) (lf 3326211) (lf 3326211))) (node (node (lf 8486322021408760414342) (lf 1144021519950659638) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906513037) (lf 8855446054063609479208) (lf 15906513037) (lf 15906513037)) (node (lf 15906726061) (lf 107762541953046) (lf 15906726061) (lf 15906726061)) (node (lf 3408175) (lf 140749300875302) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 1153052360450097232) (lf 4630814725)) (node (lf 97318524526761) (lf 1144050655733727352) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038939215151174) (lf 8855337970971087274030) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528306159669) (lf 140753058881640) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 96217938911371) (lf 1116982327450206224) (lf 96217938911371) (lf 96217938911371)) (node (lf 2039989) (lf 7896161305839299887120) (lf 2039989) (lf 2039989)) (node (lf 15101321425) (lf 9150666024534118629430) (lf 15101321425) (lf 15101321425)) (node (lf 17249018089) (lf 140753998102536) (lf 17249018089) (lf 17249018089))) (node (node (lf 1843359) (lf 1080958479508570156) (lf 1843359) (lf 1843359)) (node (lf 1630279) (lf 7896107270340352737310) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 107762541953032) (lf 16040911047) (lf 16040911047)) (node (lf 3162383) (lf 17181310998) (lf 3162383) (lf 3162383))) (node (node (lf 128104984289445) (lf 131948912050211) (lf 128104984289445) (lf 128104984289445)) (node (lf 122059750949006) (lf 7822230229749414133804) (lf 122059750949006) (lf 122059750949006)) (node (lf 13503584177088541573222) (lf 1107975678689460260) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3375425) (lf 107763951403076) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3211639) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 6715371526736136437776) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 9372026949020989390894) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443416757) (lf 11811323912) (lf 16443416757) (lf 16443416757))) (node (node (lf 1225023080250834952) (lf 954852741804097566) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1400987) (lf 7379454321087469649950) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 1080987063388209216) (lf 1925351) (lf 1925351)) (node (lf 1720444884832141406) (lf 9076861010750892507148) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 55528894341157) (lf 819754099167117364) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 9371954882630858309662) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751488355205487591464) (lf 882790748511567884) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277079) (lf 1062946280089419812) (lf 3277079) (lf 3277079))) (node (node (lf 1417261) (lf 1008916280780783688) (lf 1417261) (lf 1417261)) (node (lf 15101206729) (lf 1008900880973955116) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 127555161251944) (lf 17114718439) (lf 17114718439)) (node (lf 3260743) (lf 1062963873080770640) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3178841) (lf 9002902928456405270596) (lf 548871)) (node (lf 8707709976289488486540) (lf 1144030864524427348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 9150593961442522431532) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363537) (lf 108859906261062) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 765696608578928779) (lf 3539327) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 12148170917) (lf 9150368766067990708240) (lf 12148170917) (lf 12148170917)) (node (lf 1728667) (lf 8265105214304626065460) (lf 1728667) (lf 1728667)) (node (lf 140204310323415) (lf 129754184122376) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10182981059645083369476) (lf 954855490918711336) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 21475369020) (lf 8264925058224903012382) (lf 21475369020) (lf 21475369020)) (node (lf 6778560549) (lf 9150548947436481200212) (lf 6778560549) (lf 6778560549)) (node (lf 17249018081) (lf 140749300678670) (lf 17249018081) (lf 17249018081))) (node (node (lf 88859811084653856798556166) (lf 100066497396790) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614661) (lf 1080956277062369320) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960523) (lf 90170355646484) (lf 7449960523) (lf 7449960523)) (node (lf 3326245) (lf 1153049058962374692) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3539297) (lf 1153049061244076102) (lf 1335443)) (node (lf 105015240155279) (lf 1080987066810892384) (lf 105015240155279) (lf 105015240155279)) (node (lf 134154714497220) (lf 8855256906177794457646) (lf 134154714497220) (lf 134154714497220)) (node (lf 9445818464106941382832) (lf 130850138996824) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 17043571204103) (lf 954842291477176336) (lf 17043571204103) (lf 17043571204103)) (node (lf 16577454263) (lf 900799095143661584) (lf 16577454263) (lf 16577454263)) (node (lf 17114587351) (lf 8265042165009354391606) (lf 17114587351) (lf 17114587351)) (node (lf 1693419988264583256) (lf 1098992666072973320) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 156136825651220) (lf 900814494413422636) (lf 156136825651220) (lf 156136825651220)) (node (lf 97926681115941660810297348) (lf 8264961087021922041886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 9372063005305799114848) (lf 7047274535) (lf 7047274535)) (node (lf 3514795) (lf 936838887815544854) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241189) (lf 116553870213155) (lf 57727112241189) (lf 57727112241189)) (node (lf 129756332327052) (lf 9372062974519473537064) (lf 129756332327052) (lf 129756332327052)) (node (lf 1974509) (lf 134150821412886) (lf 1974509) (lf 1974509)) (node (lf 3424565) (lf 8560226090190170095654) (lf 3424565) (lf 3424565)))) (node (node (node (lf 107763146522757) (lf 3211631) (lf 140753461166168) (lf 107763146522757)) (node (lf 132503030849705) (lf 6346391609265000529936) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804116164807) (lf 8265096203806836424750) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724918087124272316500) (lf 140753327317100) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10671480967) (lf 1143993478645571600) (lf 10671480967) (lf 10671480967)) (node (lf 1007677) (lf 9371900831738748370960) (lf 1007677) (lf 1007677)) (node (lf 843877) (lf 1080973869248479296) (lf 843877) (lf 843877)) (node (lf 1007723) (lf 792723703766220812) (lf 1007723) (lf 1007723))) (node (node (lf 1335331) (lf 1144008871808360492) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 9371846796239801221150) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 8255111176) (lf 15503777959) (lf 15503777959)) (node (lf 3326223) (lf 1107999865461932054) (lf 3326223) (lf 3326223))) (node (node (lf 1400875) (lf 136350381572160) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 9150395803058917769260) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 91269867700262) (lf 140203907735787) (lf 140203907735787)) (node (lf 3506497) (lf 1098986073030033476) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541129293831) (lf 3342711) (lf 22541129293831) (lf 22541129293831)) (node (lf 7717969971) (lf 9150341744470226436112) (lf 7717969971) (lf 7717969971)) (node (lf 66526426865737) (lf 900818886352961588) (lf 66526426865737) (lf 66526426865737)) (node (lf 69827109511255) (lf 127550328324104) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11879456911) (lf 1008893184392323102) (lf 11879456911) (lf 11879456911)) (node (lf 4362575917) (lf 6641602572536254922782) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 1144046255204073536) (lf 1990891) (lf 1990891)) (node (lf 141304358953183) (lf 882783596853772302) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 88255274414891845003001860) (lf 900818886352863267) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 774711499179786280) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915977) (lf 1062934733606715404) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391773) (lf 140749300858916) (lf 3391773) (lf 3391773))) (node (node (lf 59926403915789) (lf 1144024264971190339) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206673) (lf 7822320301741961707564) (lf 15101206673) (lf 15101206673)) (node (lf 9372026984762366017710) (lf 134152231018612) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3457353) (lf 140751448440912) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1153035866970128452) (lf 1106053)) (node (lf 25841409253391) (lf 1008923970718318659) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610195) (lf 9372062976718496792620) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507057856689) (lf 140750777180230) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1140957189) (lf 123156241842243) (lf 1140957189) (lf 1140957189)) (node (lf 1098981675319574692) (lf 7822230214356251344912) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761941) (lf 9150593965840568942644) (lf 761941) (lf 761941)) (node (lf 9372063017957968363734) (lf 17181310984) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 30238650327047) (lf 1008913530189774888) (lf 30238650327047) (lf 30238650327047)) (node (lf 1597507) (lf 810734798640676894) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 9371954912317672259668) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 140747018534926) (lf 3162371) (lf 3162371))) (node (node (lf 96218610196615) (lf 963870386754863158) (lf 96218610196615) (lf 96218610196615)) (node (lf 1044949476249747652) (lf 8265042157312772997160) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 10402594836) (lf 1941613) (lf 1941613)) (node (lf 3260711) (lf 1153056755543883812) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 1153055658313941062) (lf 1409359877)) (node (lf 131403384971431) (lf 1117015860944044099) (lf 131403384971431) (lf 131403384971431)) (node (lf 16376307908) (lf 963865983540789294) (lf 16376307908) (lf 16376307908)) (node (lf 16577896691) (lf 135248185573464) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961376916589078724614) (lf 963859940119330832) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1107989974220161190) (lf 1080943082922835984) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17114587295) (lf 8265096208204882935862) (lf 17114587295) (lf 17114587295)) (node (lf 136905775554793) (lf 134148203937800) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 52228882882575) (lf 963864884028997667) (lf 52228882882575) (lf 52228882882575)) (node (lf 13490495621) (lf 900806791725056030) (lf 13490495621) (lf 13490495621)) (node (lf 7986798663) (lf 85221546491912) (lf 7986798663) (lf 7986798663)) (node (lf 3211529) (lf 936839987327189014) (lf 3211529) (lf 3211529))) (node (node (lf 1333122667058085924) (lf 117653516058659) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 16040730823) (lf 7822203208151649861676) (lf 16040730823) (lf 16040730823)) (node (lf 15906676909) (lf 882795697320525860) (lf 15906676909) (lf 15906676909)) (node (lf 3408183) (lf 9076843010646034153510) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617319431) (lf 3342703) (lf 9076870070726705397868) (lf 2617319431)) (node (lf 132503030833297) (lf 7379409277394614468624) (lf 132503030833297) (lf 132503030833297)) (node (lf 135254830145746) (lf 8265105211006091182126) (lf 135254830145746) (lf 135254830145746)) (node (lf 136905641320629) (lf 76967290437640) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187857) (lf 810737553727979550) (lf 1187857) (lf 1187857)) (node (lf 1548467) (lf 9371909838938003128336) (lf 1548467) (lf 1548467)) (node (lf 843843) (lf 1008922871206674496) (lf 843843) (lf 843843)) (node (lf 16443613373) (lf 1153012773467504652) (lf 16443613373) (lf 16443613373))) (node (node (lf 417827) (lf 900815593925050414) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 9150539910550412492830) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738601) (lf 134150821412872) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457297) (lf 7674593222366639472676) (lf 3457297) (lf 3457297))) (node (node (lf 3154468875) (lf 139646432993344) (lf 3154468875) (lf 3154468875)) (node (lf 62128917192721) (lf 7822239236948668891180) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 1071947981182058534) (lf 16175194343) (lf 16175194343)) (node (lf 3195205) (lf 108863463030854) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40133315338245) (lf 3449251) (lf 40133315338245) (lf 40133315338245)) (node (lf 12282388627) (lf 6715389541134645952528) (lf 12282388627) (lf 12282388627)) (node (lf 12691900403601495457864) (lf 1080962874132135988) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 69826975031351) (lf 140748494503944) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14027202705) (lf 1116982328389730334) (lf 14027202705) (lf 14027202705)) (node (lf 499757) (lf 7822194193255813709854) (lf 499757) (lf 499757)) (node (lf 1990819) (lf 8265105225299742343240) (lf 1990819) (lf 1990819)) (node (lf 1153061708850118878) (lf 1044913185855029262) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 125905692598437) (lf 963869282075574307) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259986953) (lf 7379481348182792060968) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 85221680775182) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522845) (lf 1153030367264423972) (lf 3522845) (lf 3522845))) (node (node (lf 97318390292645) (lf 963886874261880899) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399313) (lf 9150485875051465343020) (lf 14027399313) (lf 14027399313)) (node (lf 62129856913489) (lf 891820488761327684) (lf 62129856913489) (lf 62129856913489)) (node (lf 3211601) (lf 134152230699096) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1153055658179723332) (lf 1597573)) (node (lf 1360112928808026126) (lf 1117010363385823267) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 48933972254741) (lf 7896017207143898185774) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419314385) (lf 1044949473161969744) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9731940491) (lf 774708755769425936) (lf 9731940491) (lf 9731940491)) (node (lf 65424633258007) (lf 9150395787665754980368) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510338079) (lf 900819985864589366) (lf 6510338079) (lf 6510338079)) (node (lf 9372063017957162926262) (lf 1044942872669356040) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10256777031044682629126) (lf 783720904101576748) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 680003) (lf 8264952079822667284510) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 8855446079352376918102) (lf 15906676901) (lf 15906676901)) (node (lf 3227907) (lf 11811880980) (lf 3227907) (lf 3227907))) (node (node (lf 127005875364007) (lf 1008906378532118582) (lf 127005875364007) (lf 127005875364007)) (node (lf 127557309112516) (lf 9150539916047970631720) (lf 127557309112516) (lf 127557309112516)) (node (lf 16175177963) (lf 135250333057044) (lf 16175177963) (lf 16175177963)) (node (lf 3375405) (lf 96768164036646) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 140751447720016) (lf 2483134469)) (node (lf 8781442908838841073806) (lf 1117024657037197347) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426915254343) (lf 1144009971319963694) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 1062977063663534184) (lf 16577880243) (lf 16577880243))) (node (node (lf 96216999387271) (lf 1008885487811190800) (lf 96216999387271) (lf 96216999387271)) (node (lf 1499305) (lf 7896107262643771342864) (lf 1499305) (lf 1499305)) (node (lf 1585320401457348696) (lf 8265105215404137693238) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16712130793) (lf 1108013059601661960) (lf 16712130793) (lf 16712130793))) (node (node (lf 12819095695) (lf 1008900880973791267) (lf 12819095695) (lf 12819095695)) (node (lf 15369674949) (lf 1080950779504230430) (lf 15369674949) (lf 15369674949)) (node (lf 16577798375) (lf 90170355646472) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 114361021104150) (lf 3326217) (lf 3326217))) (node (node (lf 11879653543) (lf 123151745286179) (lf 11879653543) (lf 11879653543)) (node (lf 14966907023) (lf 9150368781461153497132) (lf 14966907023) (lf 14966907023)) (node (lf 69826572574823) (lf 1044925283906158628) (lf 69826572574823) (lf 69826572574823)) (node (lf 3473723) (lf 1153055656166457382) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4764852231) (lf 3539315) (lf 4764852231) (lf 4764852231)) (node (lf 8855234388183685070992) (lf 8855148803294062952464) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348821) (lf 8855446057362144362542) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114389) (lf 140746883694600) (lf 16712114389) (lf 16712114389))) (node (node (lf 44531361882121) (lf 86865915412510) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564843) (lf 9150666003643397701648) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 1008923970718318656) (lf 1925349) (lf 1925349)) (node (lf 17181802684) (lf 1098975075497836556) (lf 17181802684) (lf 17181802684))) (node (node (lf 1466531) (lf 1008901980485607470) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 9150548917749667250206) (lf 15503777927) (lf 15503777927)) (node (lf 66527500509225) (lf 698136016963354636) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195157) (lf 891809494249029668) (lf 3195157) (lf 3195157))) (node (node (lf 11745452171) (lf 963880277192015939) (lf 11745452171) (lf 11745452171)) (node (lf 1712329) (lf 9371765739143089799212) (lf 1712329) (lf 1712329)) (node (lf 16175194287) (lf 108863463579718) (lf 16175194287) (lf 16175194287)) (node (lf 3342661) (lf 1107994371796418630) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1482805) (lf 8264916043329066860560) (lf 1482805) (lf 1482805)) (node (lf 761939) (lf 8265042163909842763828) (lf 761939) (lf 761939)) (node (lf 140204444672243) (lf 91265370996744) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 3422740499) (lf 1144021518340046878) (lf 3422740499) (lf 3422740499)) (node (lf 12819292335) (lf 9150359766565317345310) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 8855446071655795523656) (lf 7852597349) (lf 7852597349)) (node (lf 1148553160883421374) (lf 7674584203072756809742) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8412490009117514285188) (lf 1008905283517022260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745221) (lf 9150395800859894513704) (lf 57730333745221) (lf 57730333745221)) (node (lf 9150666052579048063176) (lf 882790748645785614) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473695) (lf 8781587017975575740452) (lf 3473695) (lf 3473695))) (node (node (lf 130304007577765) (lf 1008922871206674499) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085524113) (lf 8855392013067104190508) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657386792662171728) (lf 1044942876092203076) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3424597) (lf 1071986465498316908) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 7674737355146901635140) (lf 155653)) (node (lf 6936768500368374268044) (lf 1117009263874179139) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16309199059) (lf 9150548925446248644652) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363561) (lf 140750642700356) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 11363716799950764785700) (lf 7822203192758487072784) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12765696389844770111562) (lf 8855392017465150701620) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310421719) (lf 114361021104136) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3556941829) (lf 92369916002344) (lf 3556941829) (lf 3556941829)) (node (lf 17114325151) (lf 7379481342685233922078) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 9372062992111659581512) (lf 7315693605) (lf 7315693605)) (node (lf 141304358969569) (lf 1044931880103510030) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 30239724199943) (lf 1144013272338382900) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874249) (lf 954855485616947240) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052578913616040) (lf 1071941932995690510) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227941) (lf 1062939679261392932) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3473761) (lf 1044943972181147718) (lf 1204363)) (node (lf 105015240155303) (lf 1144031964036055126) (lf 105015240155303) (lf 105015240155303)) (node (lf 102762974726248130400632852) (lf 7822239238048180518958) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818464107210014896) (lf 129752774836312) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 774698310208405636) (lf 79169334018064) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388647) (lf 8855256889685120040976) (lf 12282388647) (lf 12282388647)) (node (lf 1843423) (lf 1116992771199598646) (lf 1843423) (lf 1843423)) (node (lf 66528306077785) (lf 140750776483848) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269899) (lf 94562295316515) (lf 1269899) (lf 1269899)) (node (lf 55531042021381) (lf 7379517371482252951582) (lf 55531042021381) (lf 55531042021381)) (node (lf 7449944167) (lf 9372062999808240975958) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 1107999865461932052) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707295297670) (lf 109962102112320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906414733) (lf 9150593959243499175976) (lf 15906414733) (lf 15906414733)) (node (lf 15906726061) (lf 10402594838) (lf 15906726061) (lf 15906726061)) (node (lf 3457327) (lf 1153029267886997542) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 9076897076931306881104) (lf 11074117765)) (node (lf 97318524526737) (lf 1144050653250650179) (lf 97318524526737) (lf 97318524526737)) (node (lf 103366625961301253300994070) (lf 9150485876150976970798) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 64329148440629) (lf 1071986464089030764) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10671480971) (lf 1116971880478695440) (lf 10671480971) (lf 10671480971)) (node (lf 2039977) (lf 8265096187314162008080) (lf 2039977) (lf 2039977)) (node (lf 17248821471) (lf 954873077803057216) (lf 17248821471) (lf 17248821471)) (node (lf 1153058410315284712) (lf 792711609138135052) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15100797073) (lf 1080958476085649452) (lf 15100797073) (lf 15100797073)) (node (lf 12027664485213765386246) (lf 8265042151815214858270) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911015) (lf 108862053597192) (lf 16040911015) (lf 16040911015)) (node (lf 3211535) (lf 936857579513495574) (lf 3211535) (lf 3211535))) (node (node (lf 15637749925) (lf 131952334995520) (lf 15637749925) (lf 15637749925)) (node (lf 130855843971214) (lf 7896017206044386557996) (lf 130855843971214) (lf 130855843971214)) (node (lf 110621361578709332567834670) (lf 140748495478820) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3408193) (lf 1044942877501489220) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 756683906530738192) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 9372062977818008420398) (lf 66526426882121) (lf 66526426882121)) (node (lf 9150688575524852891828) (lf 91262015422472) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 9731956877) (lf 954849988058832926) (lf 9731956877) (lf 9731956877)) (node (lf 855787295240175770) (lf 8264898036627138740254) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1990887) (lf 1117015860944044096) (lf 1990887) (lf 1990887)) (node (lf 1720444884832075870) (lf 78066802130958) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 55528357404677) (lf 98960341893155) (lf 55528357404677) (lf 55528357404677)) (node (lf 57729259987013) (lf 9150666011339979096094) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205353373736) (lf 936833944040112140) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293463) (lf 1071953479344177188) (lf 3293463) (lf 3293463))) (node (node (lf 24741897609229) (lf 1117002666804314147) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948553) (lf 1080958476085624876) (lf 16174948553) (lf 16174948553)) (node (lf 140203773452463) (lf 127555160989800) (lf 140203773452463) (lf 140203773452463)) (node (lf 3293511) (lf 1071971072335528016) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3211609) (lf 1153030369411907652) (lf 155659)) (node (lf 8707709974640019669132) (lf 1144030862041055299) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309182611) (lf 9371954890327439704108) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363505) (lf 1044943975603830854) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1155085) (lf 92369916026920) (lf 1155085) (lf 1155085)) (node (lf 16443154611) (lf 9371729694952907980816) (lf 16443154611) (lf 16443154611)) (node (lf 14899888282) (lf 8855401024664405458996) (lf 14899888282) (lf 14899888282)) (node (lf 140204310323383) (lf 130853695766536) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 30238650327059) (lf 963862690173468712) (lf 30238650327059) (lf 30238650327059)) (node (lf 21475369020) (lf 8855220868584682405918) (lf 21475369020) (lf 21475369020)) (node (lf 107598678076773038304034852) (lf 9371909876321398472788) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 17248952545) (lf 936826793724870670) (lf 17248952545) (lf 17248952545))) (node (node (lf 88859811120682653817520134) (lf 100060054945846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147973) (lf 1116985074618204200) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 91269867290644) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 9076861023945032040484) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 9003074066341757288518) (lf 7158066364012550996100)) (node (lf 131404458762415) (lf 1080987063388209219) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295908548) (lf 9150404811357684154414) (lf 14295908548) (lf 14295908548)) (node (lf 1990771) (lf 134150821412952) (lf 1990771) (lf 1990771))) (node (node (lf 25840603766799) (lf 954852740864573456) (lf 25840603766799) (lf 25840603766799)) (node (lf 16577388711) (lf 954842291477413904) (lf 16577388711) (lf 16577388711)) (node (lf 14967038111) (lf 8855337975369133785142) (lf 14967038111) (lf 14967038111)) (node (lf 1693419988264484952) (lf 1107999865461932040) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 156136825651212) (lf 900814488306475052) (lf 156136825651212) (lf 156136825651212)) (node (lf 11953940565910645915652) (lf 8855256897381701435422) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986864231) (lf 9372063014101892137072) (lf 7986864231) (lf 7986864231)) (node (lf 3547567) (lf 1044925280483049494) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241161) (lf 116559171977280) (lf 57727112241161) (lf 57727112241161)) (node (lf 15839395980) (lf 6641611587432091074604) (lf 15839395980) (lf 15839395980)) (node (lf 16175177901) (lf 135250333057046) (lf 16175177901) (lf 16175177901)) (node (lf 3506485) (lf 1153035864956862502) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3244399) (lf 140753863868504) (lf 1105927)) (node (lf 132503030849681) (lf 6420178585559972954128) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804653068487) (lf 8855392014166615818286) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724918087124272316468) (lf 1099009161364930670) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745222791) (lf 756694358199435294) (lf 11745222791) (lf 11745222791)) (node (lf 417835) (lf 8265105194513416765456) (lf 417835) (lf 417835)) (node (lf 942181) (lf 1117002666804314176) (lf 942181) (lf 942181)) (node (lf 17248985325) (lf 7674584201973245181964) (lf 17248985325) (lf 17248985325))) (node (node (lf 303139) (lf 810743593928343587) (lf 303139) (lf 303139)) (node (lf 14430052551) (lf 7896161313535881281566) (lf 14430052551) (lf 14430052551)) (node (lf 1908841) (lf 127553751547912) (lf 1908841) (lf 1908841)) (node (lf 3375377) (lf 135247849783318) (lf 3375377) (lf 3375377))) (node (node (lf 3154485291) (lf 136347495456832) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192777) (lf 9371756731943835041836) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194347) (lf 91267720216614) (lf 16175194347) (lf 16175194347)) (node (lf 3522881) (lf 1107993272284790852) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133315338247) (lf 3375481) (lf 40133315338247) (lf 40133315338247)) (node (lf 12282405043) (lf 9371702673355143708688) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769417) (lf 954862082686713908) (lf 66526963769417) (lf 66526963769417)) (node (lf 69827109511223) (lf 96768029392904) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 114910844559503) (lf 1008895937332641822) (lf 114910844559503) (lf 114910844559503)) (node (lf 532541) (lf 6715389548831227346974) (lf 532541) (lf 532541)) (node (lf 1925315) (lf 1144050653250650176) (lf 1925315) (lf 1925315)) (node (lf 141304358953151) (lf 891790796242731022) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88255274414894044026257412) (lf 900818892459933748) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453641) (lf 7379472340983537303592) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388457) (lf 1071941932861472780) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440925) (lf 7674728330355460833316) (lf 3440925) (lf 3440925))) (node (node (lf 11068316684945203691532) (lf 1144024269602144328) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16174948497) (lf 7896107278036934131756) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 135251742646390) (lf 1974385) (lf 1974385)) (node (lf 3195211) (lf 127555160834136) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1044942872669519940) (lf 1138821)) (node (lf 61026049810471) (lf 1008923977362178134) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972369429) (lf 6715425586424339398702) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419347153) (lf 140750776918086) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3020038157) (lf 734173610343907344) (lf 3020038157) (lf 3020038157)) (node (lf 1499191) (lf 7896017190651223769104) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 9371954894725486215220) (lf 1826911) (lf 1826911)) (node (lf 9372063017957968363702) (lf 891820483057057800) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 47832447049751) (lf 1080956280485314600) (lf 47832447049751) (lf 47832447049751)) (node (lf 565315) (lf 7379508364282998194206) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 9150666041026793046100) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 9076861011850404134926) (lf 3187075) (lf 3187075))) (node (node (lf 127005338443943) (lf 963870381587324982) (lf 127005338443943) (lf 127005338443943)) (node (lf 114362699792580) (lf 8855337967672552390696) (lf 114362699792580) (lf 114362699792580)) (node (lf 62129722662957) (lf 127553751547924) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309863) (lf 882802295128490022) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 1044949469739286608) (lf 2483101701)) (node (lf 131403384938639) (lf 1144037459110920227) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1008901980485582894) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 17181139032) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961448974183116652550) (lf 963849490866397200) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282405033) (lf 1116971880478670864) (lf 12282405033) (lf 12282405033)) (node (lf 1843297) (lf 8855392018564662329398) (lf 1843297) (lf 1843297)) (node (lf 16712130805) (lf 135247849783304) (lf 16712130805) (lf 16712130805))) (node (node (lf 157232243326990) (lf 963864889196724268) (lf 157232243326990) (lf 157232243326990)) (node (lf 125908377215173) (lf 954849988058808350) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986798631) (lf 85221680726024) (lf 7986798631) (lf 7986798631)) (node (lf 3227913) (lf 1044926379994693654) (lf 3227913) (lf 3227913))) (node (node (lf 1333122667058069512) (lf 117658683621440) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 14027382927) (lf 7895990184446622285868) (lf 14027382927) (lf 14027382927)) (node (lf 1941677) (lf 891802896575283236) (lf 1941677) (lf 1941677)) (node (lf 3424567) (lf 1153049059096592422) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3375473) (lf 9076897092324469669996) (lf 4764803079)) (node (lf 132503030800529) (lf 7822131135164449013776) (lf 132503030800529) (lf 132503030800529)) (node (lf 135254360342726) (lf 8855401021365870575662) (lf 135254360342726) (lf 135254360342726)) (node (lf 16443662549) (lf 96766418583560) (lf 16443662549) (lf 16443662549))) (node (node (lf 9346855575561) (lf 810734798842003486) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548459) (lf 8855446040869469945872) (lf 1548459) (lf 1548459)) (node (lf 942147) (lf 1080980466318344256) (lf 942147) (lf 942147)) (node (lf 17181868268) (lf 891809492638416908) (lf 17181868268) (lf 17181868268))) (node (node (lf 1351843) (lf 954858784151683107) (lf 1351843) (lf 1351843)) (node (lf 118210990497927) (lf 9371900839435329765406) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642313) (lf 135250333057032) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490065) (lf 747687704002871332) (lf 3490065) (lf 3490065))) (node (node (lf 11745468587) (lf 954873077803057219) (lf 11745468587) (lf 11745468587)) (node (lf 1513262256791027728) (lf 7896026213243641315372) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 132507192058031) (lf 1098969578946330662) (lf 132507192058031) (lf 132507192058031)) (node (lf 3227973) (lf 1044943977013116998) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 40134926016521) (lf 40134926016521)) (node (lf 16308953267) (lf 774698305040252944) (lf 16308953267) (lf 16308953267)) (node (lf 12691900407449987498056) (lf 1116991671687970868) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 113039213253971786519593014) (lf 96768163627016) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 936845489248256140) (lf 1116979577060089886) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12685058221) (lf 7895981169550786134046) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 8855401035659521736776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153061708850118846) (lf 1071934784021905422) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 99517413499013) (lf 963869287243235380) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 7822203205952626606120) (lf 48933703852101) (lf 48933703852101)) (node (lf 136905372803241) (lf 738675560569667598) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359007) (lf 936838888352776228) (lf 3359007) (lf 3359007))) (node (node (lf 97318390292621) (lf 963886881576763476) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079633) (lf 9371846803936382615596) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695761) (lf 936856485035114564) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244369) (lf 135251742343256) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 936857580050448454) (lf 1138823)) (node (lf 1360147563759878182) (lf 1117010366271782998) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 64327403610133) (lf 8264952088618760306734) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419314353) (lf 1062963871671484496) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11610988683) (lf 810737552788455440) (lf 11610988683) (lf 11610988683)) (node (lf 65424633159703) (lf 9371756716550672252944) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523604055) (lf 954863182198341686) (lf 8523604055) (lf 8523604055)) (node (lf 2039929) (lf 140750642249736) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044238822162438) (lf 878297596391964716) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1614019) (lf 8855247890182446678046) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 9150593984532266614870) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 127555160834068) (lf 3260675) (lf 3260675))) (node (node (lf 6715398561535624495238) (lf 1116992774085738550) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1486246156182241290) (lf 8265105207707556298792) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175177963) (lf 90170355646486) (lf 16175177963) (lf 16175177963)) (node (lf 3391789) (lf 1044931881714122790) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 9003056057440805912656) (lf 4630618117)) (node (lf 8781505959783715651726) (lf 1117024659922944112) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106488855) (lf 7822320302841473335342) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 1071984265065775208) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 1008913528579162128) (lf 9731956871) (lf 9731956871)) (node (lf 16711606441) (lf 8265042144118633463824) (lf 16711606441) (lf 16711606441)) (node (lf 1585320401457348688) (lf 8855446061760190873654) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956283625) (lf 140753058463752) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14966841503) (lf 1008900885470511148) (lf 14966841503) (lf 14966841503)) (node (lf 14295801989) (lf 1116979577060065310) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 90168208162824) (lf 15638257863) (lf 15638257863)) (node (lf 3178765) (lf 11811880982) (lf 3178765) (lf 3178765))) (node (node (lf 128104984289447) (lf 123156241842240) (lf 128104984289447) (lf 128104984289447)) (node (lf 16040648847) (lf 9371729710346070769708) (lf 16040648847) (lf 16040648847)) (node (lf 69826572574767) (lf 1044925281758674980) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506491) (lf 1153056755678101542) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617434119) (lf 3195253) (lf 2617434119) (lf 2617434119)) (node (lf 1080961229026328720) (lf 9150296708473952649232) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106603593) (lf 9150593962542034059310) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712114357) (lf 96766552817672) (lf 16712114357) (lf 16712114357))) (node (node (lf 1224988445433233416) (lf 900809546275553310) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1564827) (lf 9372026932528314974224) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 1080981565829988416) (lf 1990885) (lf 1990885)) (node (lf 16376496316) (lf 1107982274752593932) (lf 16376496316) (lf 16376496316))) (node (node (lf 1351717) (lf 1008913530592428078) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 9371909846634584522782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487820872) (lf 85221546557452) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277077) (lf 936845490522816548) (lf 3277077) (lf 3277077))) (node (node (lf 15772016811) (lf 963880284506996808) (lf 15772016811) (lf 15772016811)) (node (lf 1843409) (lf 900814488306450476) (lf 1843409) (lf 1843409)) (node (lf 17114718443) (lf 114361021718608) (lf 17114718443) (lf 17114718443)) (node (lf 3162439) (lf 140750777352262) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 29140480991253) (lf 9150359758868735950864) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007709) (lf 8855337974269622157364) (lf 1007709) (lf 1007709)) (node (lf 136905775538391) (lf 1044926379994693640) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161436819) (lf 774711505823563816) (lf 14161436819) (lf 14161436819)) (node (lf 12819292319) (lf 9371720695450234617886) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 9150593976835685220424) (lf 7047258181) (lf 7047258181)) (node (lf 17249067257) (lf 1153011674090078222) (lf 17249067257) (lf 17249067257))) (node (node (lf 8412526037914533249156) (lf 1008905279020490804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166948361) (lf 7896026211044618059816) (lf 48933166948361) (lf 48933166948361)) (node (lf 9150666052579048063144) (lf 936833944174329870) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490079) (lf 9002947946860493013028) (lf 3490079) (lf 3490079))) (node (node (lf 103915728511117) (lf 1008922877850550356) (lf 103915728511117) (lf 103915728511117)) (node (lf 132505178546321) (lf 9150539918246993887276) (lf 132505178546321) (lf 132505178546321)) (node (lf 1657386792662138960) (lf 1071964473856475204) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3490133) (lf 1108015262517346412) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 891820484265033796) (lf 548869)) (node (lf 8707709976289488486564) (lf 1117009268907638868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 9371909854331165917228) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074449) (lf 936857584546742342) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 11363716799950764785684) (lf 7895990169053459496976) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1827027) (lf 9150539922645040398388) (lf 1827027) (lf 1827027)) (node (lf 140204310421687) (lf 11811880968) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5704425477) (lf 92363473551400) (lf 5704425477) (lf 5704425477)) (node (lf 1144019320927797406) (lf 7822203200455068467230) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7852564549) (lf 8265105231896812109908) (lf 7852564549) (lf 7852564549)) (node (lf 141304358904033) (lf 1098975075632054286) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 56628540203047) (lf 1144013269854871604) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745161) (lf 963862685005905960) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 1098963530759962638) (lf 7449976939) (lf 7449976939)) (node (lf 3260709) (lf 140748494929956) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335435) (lf 3490145) (lf 140750776631366) (lf 1335435)) (node (lf 97318524477583) (lf 1144031961552699459) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726246480931749908) (lf 7896026214343152943150) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8892402629997261095088) (lf 129750627352664) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1171471) (lf 900809545336029200) (lf 1171471) (lf 1171471)) (node (lf 16577388723) (lf 9150404794865009737744) (lf 16577388723) (lf 16577388723)) (node (lf 17114603743) (lf 1144014369366474806) (lf 17114603743) (lf 17114603743)) (node (lf 13872496543863466164312) (lf 114355115524104) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6241296397) (lf 94568939257900) (lf 6241296397) (lf 6241296397)) (node (lf 11953868501719538221060) (lf 7822239229252087496734) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7986815079) (lf 9150666047623862812768) (lf 7986815079) (lf 7986815079)) (node (lf 3449251) (lf 1108015258624950292) (lf 3449251) (lf 3449251))) (node (node (lf 1384489) (lf 109955995164736) (lf 1384489) (lf 1384489)) (node (lf 15839396036) (lf 9371954888128416448552) (lf 15839396036) (lf 15839396036)) (node (lf 16175177957) (lf 127553751547926) (lf 16175177957) (lf 16175177957)) (node (lf 3375413) (lf 1153030367398641702) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 140753058463832) (lf 13221601413)) (node (lf 132503030849709) (lf 1144050657881211000) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511432038939215151126) (lf 9371846805035894243374) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306044981) (lf 1108015261108060268) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 11745222795) (lf 1143993478645309456) (lf 11745222795) (lf 11745222795)) (node (lf 136351657132200) (lf 8855391997673941401616) (lf 136351657132200) (lf 136351657132200)) (node (lf 17248821457) (lf 963880277192015936) (lf 17248821457) (lf 17248821457)) (node (lf 1040507) (lf 96766418649100) (lf 1040507) (lf 1040507))) (node (node (lf 1843345) (lf 1116987276527599660) (lf 1843345) (lf 1843345)) (node (lf 12027736542807803314182) (lf 8855337962174994251806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 114359611817992) (lf 16577781959) (lf 16577781959)) (node (lf 3244303) (lf 140750776483862) (lf 3244303) (lf 3244303))) (node (node (lf 15637815465) (lf 131948912074816) (lf 15637815465) (lf 15637815465)) (node (lf 130856783577230) (lf 8264952087519248678956) (lf 130856783577230) (lf 130856783577230)) (node (lf 13503521126143666995246) (lf 96768164585510) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3440961) (lf 1062957276011003972) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 3277175) (lf 13356032135) (lf 13356032135)) (node (lf 3557187603) (lf 7379454313390888255504) (lf 3557187603) (lf 3557187603)) (node (lf 53332287332425) (lf 819754092523339828) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 11811340296) (lf 2023543) (lf 2023543))) (node (node (lf 97316511015053) (lf 963859941058854942) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548349) (lf 9150341752166807830558) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 1144037459110920256) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902529118) (lf 747675606019391502) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88253503491431971867082756) (lf 98966985769012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 40136939708425) (lf 9372026940224896368670) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803303) (lf 85221547114508) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326231) (lf 1098975077108449316) (lf 3326231) (lf 3326231))) (node (node (lf 59926403964941) (lf 1117002666804314179) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399313) (lf 1116987273641459756) (lf 14027399313) (lf 14027399313)) (node (lf 16040911023) (lf 129754184507500) (lf 16040911023) (lf 16040911023)) (node (lf 3342663) (lf 1098992670099800144) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3277145) (lf 936856480538820676) (lf 548883)) (node (lf 8707709976289488437388) (lf 1008923970718318627) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8929188018558074372242) (lf 9150666019036560490540) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347177) (lf 1062958374113345606) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1140957195) (lf 10939293760) (lf 1140957195) (lf 1140957195)) (node (lf 12685058213) (lf 810727102059282448) (lf 12685058213) (lf 12685058213)) (node (lf 6510321749) (lf 9371909858729212428340) (lf 6510321749) (lf 6510321749)) (node (lf 140204310192311) (lf 134152230699016) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47830836371475) (lf 1008898686447255592) (lf 47830836371475) (lf 47830836371475)) (node (lf 21475369020) (lf 9150368773764572102686) (lf 21475369020) (lf 21475369020)) (node (lf 15906709733) (lf 8855446078252865290324) (lf 15906709733) (lf 15906709733)) (node (lf 141303956250849) (lf 1153035863346249742) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 88859811120685952352403462) (lf 954863187500105782) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 1144006672785080360) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943787) (lf 11812429844) (lf 16040943787) (lf 16040943787)) (node (lf 3211559) (lf 1153052357497307172) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3195235) (lf 9076861042636729712710) (lf 1089541)) (node (lf 131403519221903) (lf 1080987068958376032) (lf 131403519221903) (lf 131403519221903)) (node (lf 16376307922) (lf 900815587818078254) (lf 16376307922) (lf 16376307922)) (node (lf 7986913395) (lf 134148673929304) (lf 7986913395) (lf 7986913395))) (node (node (lf 25840603750411) (lf 954842291477438480) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968418983) (lf 963849490866372624) (lf 135801968418983) (lf 135801968418983)) (node (lf 2089183) (lf 9150485880549023481910) (lf 2089183) (lf 2089183)) (node (lf 1693419988130267224) (lf 140751447654408) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1279072875734794252) (lf 900827139401121836) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 14295834821) (lf 9150404802561591132190) (lf 14295834821) (lf 14295834821)) (node (lf 7449927751) (lf 129752774959212) (lf 7449927751) (lf 7449927751)) (node (lf 3383707) (lf 96768163627030) (lf 3383707) (lf 3383707))) (node (node (lf 57727112224777) (lf 116553870237760) (lf 57727112224777) (lf 57727112224777)) (node (lf 15839297676) (lf 783720897457799212) (lf 15839297676) (lf 15839297676)) (node (lf 16175177901) (lf 747687708499165220) (lf 16175177901) (lf 16175177901)) (node (lf 3522869) (lf 1044926379995103270) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 140753998102616) (lf 1006706695)) (node (lf 97318390276241) (lf 6715326490739862650896) (lf 97318390276241) (lf 97318390276241)) (node (lf 1108007568553951430) (lf 9150539919346505515054) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 112434528969722038816768052) (lf 1108016360619688046) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745353871) (lf 774708756708950046) (lf 11745353871) (lf 11745353871)) (node (lf 1414197357230571562) (lf 8855401004873196158992) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 827459) (lf 1144024264971190336) (lf 827459) (lf 827459)) (node (lf 17248985277) (lf 1153011673955860492) (lf 17248985277) (lf 17248985277))) (node (node (lf 319523) (lf 95668450885678) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 8265096195010743402526) (lf 15503794375) (lf 15503794375)) (node (lf 66527500754985) (lf 129752774836232) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408145) (lf 1108015258624950294) (lf 3408145) (lf 3408145))) (node (node (lf 3020251147) (lf 139646432968739) (lf 3020251147) (lf 3020251147)) (node (lf 53331750363153) (lf 819749694476828716) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090799) (lf 1044926383417786406) (lf 132507192090799) (lf 132507192090799)) (node (lf 3547567) (lf 140750643134532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134925950983) (lf 3408249) (lf 40134925950983) (lf 40134925950983)) (node (lf 12148170899) (lf 6420241635954756255760) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438565960) (lf 963869282075672628) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 66528440148023) (lf 936838887815544840) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 11879456909) (lf 1008893184392585246) (lf 11879456909) (lf 11879456909)) (node (lf 4094074925) (lf 774706001621647390) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 8265096218100487585864) (lf 1925283) (lf 1925283)) (node (lf 141304358887615) (lf 936826793187524622) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 99517413531813) (lf 900827139937992756) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333745223) (lf 8264916056523206393896) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835899561) (lf 1098963530625744908) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473693) (lf 1153029267752779812) (lf 3473693) (lf 3473693))) (node (node (lf 11068532865973856059428) (lf 963886874261880867) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15101206729) (lf 8265042159511796252716) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946281) (lf 135251742384246) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293515) (lf 129754184122456) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 140750642413636) (lf 1204357)) (node (lf 61026049810447) (lf 1080981565829988419) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135158341) (lf 810743594733699118) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303419347121) (lf 114359611883600) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3020005381) (lf 711647910458277904) (lf 3020005381) (lf 3020005381)) (node (lf 30239992635415) (lf 8264952072126085890064) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338135) (lf 9150666023434607001652) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957968232630) (lf 936856480001851400) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 47832446984199) (lf 1116985077504344104) (lf 47832446984199) (lf 47832446984199)) (node (lf 581699) (lf 7822230222052832739358) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 9372026969911710318676) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 96768029392916) (lf 3195139) (lf 3195139))) (node (node (lf 100616656707719) (lf 963877534855512118) (lf 100616656707719) (lf 100616656707719)) (node (lf 127556839325892) (lf 9150485872852442087464) (lf 127556839325892) (lf 127556839325892)) (node (lf 1639371844329750628) (lf 130852286480404) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3326247) (lf 891809494383247398) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 1098992666073038928) (lf 4630585349)) (node (lf 7010555477762724118670) (lf 1144037461594194016) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65427317923927) (lf 1080959575597252654) (lf 65427317923927) (lf 65427317923927)) (node (lf 16443662515) (lf 17180876888) (lf 16443662515) (lf 16443662515))) (node (node (lf 96216999387275) (lf 963877532305375248) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499317) (lf 1143993478645547024) (lf 1499317) (lf 1499317)) (node (lf 53332555800657) (lf 9150539923744552026166) (lf 53332555800657) (lf 53332555800657)) (node (lf 141303956300009) (lf 17180590088) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 157236471259158) (lf 963864884029186092) (lf 157236471259158) (lf 157236471259158)) (node (lf 117111478853765) (lf 963857187447767070) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 10402037768) (lf 6912794663) (lf 6912794663)) (node (lf 3260681) (lf 107763951239190) (lf 3260681) (lf 3260681))) (node (node (lf 97318121824421) (lf 117653516083264) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040730767) (lf 8264925065921484406828) (lf 16040730767) (lf 16040730767)) (node (lf 1957999) (lf 936838892849070116) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 9076861025044543668262) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543626759) (lf 3457393) (lf 1153056760375722092) (lf 1543626759)) (node (lf 797232803100295312) (lf 7895918111459421437968) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135254830145734) (lf 9150548926545760272430) (lf 135254830145734) (lf 135254830145734)) (node (lf 16443662517) (lf 76971719622664) (lf 16443662517) (lf 16443662517))) (node (node (lf 44531361898509) (lf 819744752982736926) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548443) (lf 9150593946049359642640) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 1117009263874179136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140753864851644) (lf 936845488912203788) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1368227) (lf 963877534318641198) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 8265105202209998159902) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642281) (lf 17181138952) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522833) (lf 1153012775078117412) (lf 3522833) (lf 3522833))) (node (node (lf 11611234443) (lf 954873085252239432) (lf 11611234443) (lf 11611234443)) (node (lf 1513271052884049936) (lf 8264961094718503436332) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 17114734831) (lf 140748629696550) (lf 17114734831) (lf 17114734831)) (node (lf 3260741) (lf 1062958375522631750) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16308920467) (lf 7822194185559232315408) (lf 16308920467) (lf 16308920467)) (node (lf 12691900407449987481672) (lf 1144013269854847028) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 113038991888536552793096246) (lf 891803990382395400) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1204243) (lf 1144003926154002462) (lf 1204243) (lf 1204243)) (node (lf 1548469) (lf 8264916051025648255006) (lf 1548469) (lf 1548469)) (node (lf 1876069) (lf 9150548940839411433544) (lf 1876069) (lf 1876069)) (node (lf 1153061708849987774) (lf 1107963581577740302) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6641602578041397330052) (lf 963869282075697204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874309) (lf 8264925063722461151272) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 747682759824424974) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408159) (lf 8560226089090658467876) (lf 3408159) (lf 3408159))) (node (node (lf 103915728511141) (lf 1008922871206674467) (lf 103915728511141) (lf 103915728511141)) (node (lf 16174948497) (lf 7896161321232462676012) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992464) (lf 107762542116932) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3375445) (lf 17181311064) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 8560226107782356140102) (lf 1204359)) (node (lf 1360147563759878158) (lf 1117010363385823299) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 64327135043605) (lf 9150395804158429397038) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 140751448268880) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731940485) (lf 810727102260609040) (lf 9731940485) (lf 9731940485)) (node (lf 1396180759362289702) (lf 819734301314039824) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6376054815) (lf 963870381587300406) (lf 6376054815) (lf 6376054815)) (node (lf 66528440393833) (lf 936857579513495560) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10256777044239291965446) (lf 810742494416699427) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1630403) (lf 9150395795362336374814) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 9371954913417183887446) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 129754184122388) (lf 3293443) (lf 3293443))) (node (node (lf 8486322024707362447522) (lf 1116999922186387510) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906513093) (lf 9150548923247225389096) (lf 15906513093) (lf 15906513093)) (node (lf 132507057873069) (lf 91269867290646) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457325) (lf 1098975077242667046) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 9076843033735778336848) (lf 2483200005)) (node (lf 8781505959783715618958) (lf 1117024657037197379) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426915254295) (lf 7896107279136445759534) (lf 65426915254295) (lf 65426915254295)) (node (lf 1108019665060905138) (lf 1099005862830047336) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10671497359) (lf 1080953530431176720) (lf 10671497359) (lf 10671497359)) (node (lf 2039991) (lf 9150485859658302554128) (lf 2039991) (lf 2039991)) (node (lf 1585320401457315920) (lf 9150593966940080570422) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249018101) (lf 1108015258624950280) (lf 17249018101) (lf 17249018101))) (node (node (lf 999903581552459918) (lf 1008900880973979692) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15369543813) (lf 1144001175226941470) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 91269867290632) (lf 15638257831) (lf 15638257831)) (node (lf 3195149) (lf 127555160834070) (lf 3195149) (lf 3195149))) (node (node (lf 15637749927) (lf 123151745310784) (lf 15637749927) (lf 15637749927)) (node (lf 16040845455) (lf 810742495222071340) (lf 16040845455) (lf 16040845455)) (node (lf 69826438324271) (lf 1062939682415673380) (lf 69826438324271) (lf 69826438324271)) (node (lf 3522875) (lf 891820490170613828) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764917767) (lf 3309941) (lf 4764917767) (lf 4764917767)) (node (lf 1080961229026295952) (lf 9371657637358869921808) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526426882133) (lf 9371954891426951331886) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443547861) (lf 140747017928712) (lf 16443547861) (lf 16443547861))) (node (node (lf 1225023080250851340) (lf 900806791725080606) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1466539) (lf 9372062961325334003728) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 1117010363385823296) (lf 1876163) (lf 1876163)) (node (lf 2089087) (lf 140749300662284) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 1116988373152940067) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 8855446048566051340318) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 738675560435449868) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162391) (lf 96768029818916) (lf 3162391) (lf 3162391))) (node (node (lf 15771984011) (lf 1008916278633300040) (lf 15771984011) (lf 15771984011)) (node (lf 1974481) (lf 954857684640202796) (lf 1974481) (lf 1974481)) (node (lf 140203773485231) (lf 11812429912) (lf 140203773485231) (lf 140203773485231)) (node (lf 3211591) (lf 114361021169744) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205152083120300038) (lf 3359103) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 64324987412517) (lf 9371720687753653223440) (lf 64324987412517) (lf 64324987412517)) (node (lf 778323) (lf 9371846808334429126708) (lf 778323) (lf 778323)) (node (lf 140204444672231) (lf 140748628738056) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 115460667555987) (lf 783718705078321192) (lf 115460667555987) (lf 115460667555987)) (node (lf 17114325175) (lf 6641611579735509680158) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 9371954905720602493000) (lf 7047258149) (lf 7047258149)) (node (lf 17249067249) (lf 882802293517877262) (lf 17249067249) (lf 17249067249))) (node (node (lf 8412526040113556504708) (lf 1008913530995081268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 8264961092519480180776) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 85221681332238) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522847) (lf 9076734923155465437220) (lf 3522847) (lf 3522847))) (node (node (lf 130304007577741) (lf 1080980466318344227) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 9371900847131911159852) (lf 1728595) (lf 1728595)) (node (lf 1657386792527921232) (lf 1098986071620747332) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3539285) (lf 140753461706862) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 90119) (lf 3539287) (lf 8560181070686570725444) (lf 90119)) (node (lf 8707655931444491223180) (lf 1144030862041055267) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16309215443) (lf 8855446056262632734764) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074417) (lf 108862053744710) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 11363716799950764670996) (lf 8264925050528321617936) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1826971) (lf 9371900851529957670964) (lf 1826971) (lf 1826971)) (node (lf 135805995245751) (lf 127555160834056) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5704687637) (lf 900812295390167080) (lf 5704687637) (lf 5704687637)) (node (lf 21475369020) (lf 7895990176750040891422) (lf 21475369020) (lf 21475369020)) (node (lf 7852564517) (lf 8855401042256591503444) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 1107982274886811662) (lf 17249018097) (lf 17249018097))) (node (node (lf 88858040197222780681601030) (lf 100059853537315) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99135754527527676485877828) (lf 1008898681950699560) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742795) (lf 10402054164) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 9076843009546522525732) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3514795) (lf 9003056051943247773766) (lf 1597579)) (node (lf 131403519221927) (lf 1144031966183538774) (lf 131403519221927) (lf 131403519221927)) (node (lf 134704470319301) (lf 8264961095818015064110) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818464107209818288) (lf 130852286480472) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 17043571204107) (lf 900799095143686160) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819292327) (lf 9371765723749927010320) (lf 12819292327) (lf 12819292327)) (node (lf 1827031) (lf 7896107283534492270646) (lf 1827031) (lf 1827031)) (node (lf 1693419988264583272) (lf 1044949469739221000) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 156134677839884) (lf 94562496806956) (lf 156134677839884) (lf 156134677839884)) (node (lf 11953940559313576148996) (lf 7896026205547059920926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274567) (lf 9372026976508780085344) (lf 7047274567) (lf 7047274567)) (node (lf 3482023) (lf 96768029392918) (lf 3482023) (lf 3482023))) (node (node (lf 22542605918217) (lf 109964249595968) (lf 22542605918217) (lf 22542605918217)) (node (lf 13960249484) (lf 9150666016837537234984) (lf 13960249484) (lf 13960249484)) (node (lf 132507057823917) (lf 129752774836246) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391797) (lf 936839987864404006) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3162479) (lf 1108015258624950360) (lf 13221798021)) (node (lf 97318524493969) (lf 6198817656675055681552) (lf 97318524493969) (lf 97318524493969)) (node (lf 103367511432038389123694614) (lf 7896161322331974303790) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528305913909) (lf 1108015258960576620) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 96217938911367) (lf 1144003925214478352) (lf 96217938911367) (lf 96217938911367)) (node (lf 499763) (lf 9150539902853831098384) (lf 499763) (lf 499763)) (node (lf 140752589668560) (lf 1008916274136809536) (lf 140752589668560) (lf 140752589668560)) (node (lf 1007731) (lf 96766418665484) (lf 1007731) (lf 1007731))) (node (node (lf 15033680016) (lf 1116987273641484332) (lf 15033680016) (lf 15033680016)) (node (lf 98531217821732469624815622) (lf 9150485867354883948574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 10402594824) (lf 16577781927) (lf 16577781927)) (node (lf 3260687) (lf 1044949469739221014) (lf 3260687) (lf 3260687))) (node (node (lf 1044931881915957412) (lf 136347495432227) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130856783495310) (lf 8855247897879028072492) (lf 130856783495310) (lf 130856783495310)) (node (lf 13503584176538450182190) (lf 882796796832153638) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3473729) (lf 1071964475265761348) (lf 3473729) (lf 3473729)))) (node (node (node (lf 108862792384647) (lf 3309943) (lf 108862792384647) (lf 108862792384647)) (node (lf 7717953587) (lf 8264898028930557345808) (lf 7717953587) (lf 7717953587)) (node (lf 66526963769429) (lf 8264961099116549947444) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440377399) (lf 108856348950536) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 114908697059469) (lf 963857187447791646) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362575925) (lf 6420241643651337650206) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 1117024657037197376) (lf 1892515) (lf 1892515)) (node (lf 141304358953199) (lf 96766552883214) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88255274378863047984037892) (lf 98960543318068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852103) (lf 9372062969021915398174) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789404873) (lf 1044920335097200652) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375389) (lf 1107982276363206692) (lf 3375389) (lf 3375389))) (node (node (lf 33538124849165) (lf 1117002671837872200) (lf 33538124849165) (lf 33538124849165)) (node (lf 16175079633) (lf 1144008871808335916) (lf 16175079633) (lf 16175079633)) (node (lf 17114718383) (lf 130853696135278) (lf 17114718383) (lf 17114718383)) (node (lf 3424585) (lf 1107999869354557520) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 8560226106682844512324) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 1008923975214694486) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 9372026947921477763116) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 1071965573368102982) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3020005387) (lf 117660831105059) (lf 3020005387) (lf 3020005387)) (node (lf 16443154597) (lf 7379508356586416799760) (lf 16443154597) (lf 16443154597)) (node (lf 794717) (lf 8855446060660679245876) (lf 794717) (lf 794717)) (node (lf 135805189939383) (lf 135251742343176) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832446984211) (lf 1008898681950724136) (lf 47832446984211) (lf 47832446984211)) (node (lf 2621505) (lf 9371729702649489375262) (lf 2621505) (lf 2621505)) (node (lf 16443580645) (lf 9150593983432754987092) (lf 16443580645) (lf 16443580645)) (node (lf 1157564758855909600) (lf 1044913185855569934) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 100617059377319) (lf 954863182198366262) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035269) (lf 7896107275837910876200) (lf 128107132035269) (lf 128107132035269)) (node (lf 130857723322538) (lf 107762541953044) (lf 130857723322538) (lf 130857723322538)) (node (lf 3227943) (lf 1153055656032239652) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3309923) (lf 9003083073541012045894) (lf 872488965)) (node (lf 96218744414351) (lf 1117015863829921888) (lf 96218744414351) (lf 96218744414351)) (node (lf 134154714497220) (lf 954858784151830574) (lf 134154714497220) (lf 134154714497220)) (node (lf 111830139851395719213236274) (lf 135250333057112) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 25840603750407) (lf 963849490866135056) (lf 25840603750407) (lf 25840603750407)) (node (lf 135802505322663) (lf 1008885487811166224) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826975) (lf 9371846809433940754486) (lf 1826975) (lf 1826975)) (node (lf 141303956300021) (lf 127550328864776) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1302559) (lf 954857689941966892) (lf 1302559) (lf 1302559)) (node (lf 15369576645) (lf 9371765731446508404766) (lf 15369576645) (lf 15369576645)) (node (lf 7449927719) (lf 17181139067) (lf 7449927719) (lf 7449927719)) (node (lf 3178761) (lf 891803990382395414) (lf 3178761) (lf 3178761))) (node (node (lf 1333088032240467976) (lf 116561319460928) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14966988999) (lf 7379481350381815316524) (lf 14966988999) (lf 14966988999)) (node (lf 1941733) (lf 96768030367780) (lf 1941733) (lf 1941733)) (node (lf 3359031) (lf 140748629147686) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543577607) (lf 3309935) (lf 9076861061328427384936) (lf 1543577607)) (node (lf 132503030833321) (lf 711647910256951312) (lf 132503030833321) (lf 132503030833321)) (node (lf 122060220809414) (lf 9371900848231422787630) (lf 122060220809414) (lf 122060220809414)) (node (lf 16712114419) (lf 140753863925876) (lf 16712114419) (lf 16712114419))) (node (node (lf 6420178585566483398790) (lf 774706001822973982) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1564861) (lf 9150548910053085855760) (lf 1564861) (lf 1564861)) (node (lf 827427) (lf 963886874261880896) (lf 827427) (lf 827427)) (node (lf 17248919741) (lf 792724803277864972) (lf 17248919741) (lf 17248919741))) (node (node (lf 352291) (lf 95662008434734) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 8855392005370522796062) (lf 13490512007) (lf 13490512007)) (node (lf 62129454227529) (lf 130852286480392) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440913) (lf 792724804888477732) (lf 3440913) (lf 3440913))) (node (node (lf 7181017131) (lf 139648916504640) (lf 7181017131) (lf 7181017131)) (node (lf 62127843385361) (lf 7379517379178834346028) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735783) (lf 1062940781927301158) (lf 140203907735783) (lf 140203907735783)) (node (lf 3178821) (lf 936857585956028486) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541129293829) (lf 3424633) (lf 22541129293829) (lf 22541129293829)) (node (lf 16308936883) (lf 6641602564839673528336) (lf 16308936883) (lf 16308936883)) (node (lf 12691900407449987498068) (lf 1008905279020466228) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 69826975260727) (lf 90165859352584) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 114910844559501) (lf 1080950779504255006) (lf 114910844559501) (lf 114910844559501)) (node (lf 499765) (lf 7379472335485979164702) (lf 499765) (lf 499765)) (node (lf 1990851) (lf 9371900862525073948744) (lf 1990851) (lf 1990851)) (node (lf 141304358756543) (lf 78071231332366) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 95119098552453) (lf 954862087988478004) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964745) (lf 9150359772062875484200) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108474212521) (lf 1107970729880502284) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490077) (lf 7674737337554715590692) (lf 3490077) (lf 3490077))) (node (node (lf 11068532865973856059404) (lf 963886879429279828) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16174948553) (lf 8855337969871575646252) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946257) (lf 17181311131) (lf 62129856946257) (lf 62129856946257)) (node (lf 3178833) (lf 130853695766616) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 9076861041537218084932) (lf 1335429)) (node (lf 61026049777679) (lf 1080981571400237142) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610181) (lf 7822230230848925761582) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057660081) (lf 114357464399952) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9887652990688889487364) (lf 756694357259911184) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 65424633258023) (lf 8855247882485865283600) (lf 65424633258023) (lf 65424633258023)) (node (lf 8523620447) (lf 9372026952319524274228) (lf 8523620447) (lf 8523620447)) (node (lf 9150697582724241866934) (lf 107758045659144) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10256632915856606773254) (lf 1144006675268616232) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 614467) (lf 7896017198347805163550) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 9372062998708729348180) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 936838887815544852) (lf 3219847) (lf 3219847))) (node (node (lf 100617059360903) (lf 1008906383028650038) (lf 100617059360903) (lf 100617059360903)) (node (lf 127557309112518) (lf 8265096200508301541416) (lf 127557309112518) (lf 127557309112518)) (node (lf 13429734148749317144620) (lf 134150821412884) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3457321) (lf 936845490657034278) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1107999865461997648) (lf 1409392645)) (node (lf 8781505959783715651750) (lf 1144037459110920259) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 1116988373153087534) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577880275) (lf 1062977065811017832) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 1008895936393117712) (lf 9731956875) (lf 9731956875)) (node (lf 16711606453) (lf 7822320286348798918672) (lf 16711606453) (lf 16711606453)) (node (lf 12986944728738600517712) (lf 9371900852629469298742) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249018103) (lf 1099005860212703240) (lf 17249018103) (lf 17249018103))) (node (node (lf 157236471259150) (lf 963877534184423468) (lf 157236471259150) (lf 157236471259150)) (node (lf 125907571875973) (lf 1008893184392560670) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 10402054152) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 108863462883350) (lf 3293449) (lf 3293449))) (node (node (lf 11342766245) (lf 117660831105088) (lf 11342766245) (lf 11342766245)) (node (lf 16040845511) (lf 8855220876281263800364) (lf 16040845511) (lf 16040845511)) (node (lf 69826572574827) (lf 90170356072484) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391803) (lf 1153051258119880742) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 1080961229026328744) (lf 8264852992934283558928) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108007568553951430) (lf 9371909855430677545006) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114405) (lf 1107962482066030600) (lf 16712114405) (lf 16712114405))) (node (node (lf 44531361898505) (lf 89620801388574) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564851) (lf 9371954874934276915216) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 1144030862041055296) (lf 1892581) (lf 1892581)) (node (lf 17181868220) (lf 96766419206156) (lf 17181868220) (lf 17181868220))) (node (node (lf 1400995) (lf 1008901984982138926) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 8855401012569777553438) (lf 14430036103) (lf 14430036103)) (node (lf 62129453998121) (lf 17180876808) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178773) (lf 882802294994272292) (lf 3178773) (lf 3178773))) (node (node (lf 15772000427) (lf 963880282359513160) (lf 15772000427) (lf 15772000427)) (node (lf 12396716473473078722576) (lf 9150404810258172526636) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140203907735727) (lf 107763951951940) (lf 140203907735727) (lf 140203907735727)) (node (lf 3293509) (lf 1071965574777389126) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929043885775664726162) (lf 7895981161854204739600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778333) (lf 7822320306140008218676) (lf 778333) (lf 778333)) (node (lf 113039213249465437307715638) (lf 936839987327189000) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1543675923) (lf 1144001175226966046) (lf 1543675923) (lf 1543675923)) (node (lf 1548461) (lf 8855211861385427648542) (lf 1548461) (lf 1548461)) (node (lf 7315726437) (lf 9371909869724328706120) (lf 7315726437) (lf 7315726437)) (node (lf 1153061708313116862) (lf 792723703900438542) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 8412526040113757855906) (lf 963877534721294388) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120437257) (lf 8264952085320225423400) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835670185) (lf 96767426281486) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440927) (lf 8707800041680603316260) (lf 3440927) (lf 3440927))) (node (node (lf 97318390243469) (lf 1008922875703066708) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353737) (lf 8265096202707324796972) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662171752) (lf 107760394633284) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3391829) (lf 140753059053672) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 9002947965552190685254) (lf 1335431)) (node (lf 1360147563759845390) (lf 1117010368419266646) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 102762974726248130400632900) (lf 9371756733043346669614) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419117745) (lf 127553751547992) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11611021453) (lf 819744752043212816) (lf 11611021453) (lf 11611021453)) (node (lf 1396180759362289686) (lf 7822239221555506102288) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 8523603999) (lf 1008906378532094006) (lf 8523603999) (lf 8523603999)) (node (lf 66528440393817) (lf 108857557303304) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1302683) (lf 810742501865848876) (lf 1302683) (lf 1302683)) (node (lf 1728707) (lf 9371756724247253647390) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 9150666042126304673878) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 17181310996) (lf 3318163) (lf 3318163))) (node (node (lf 8486285992611741450374) (lf 1144014371850010678) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027366541) (lf 9371909852132142661672) (lf 14027366541) (lf 14027366541)) (node (lf 1941739) (lf 11812429846) (lf 1941739) (lf 1941739)) (node (lf 3359023) (lf 1107982276497424422) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 9076861048134287851600) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 1144046255204073539) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 8265042160611307880494) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 1108013062084804712) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 1080943082922860560) (lf 11745239183) (lf 11745239183)) (node (lf 1482921) (lf 9371846788543219826704) (lf 1482921) (lf 1482921)) (node (lf 1585320401323098192) (lf 9371954895824997842998) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 16712114409) (lf 140753461166088) (lf 16712114409) (lf 16712114409))) (node (node (lf 1302673) (lf 1008913530458210348) (lf 1302673) (lf 1302673)) (node (lf 8412670170696942895236) (lf 7822320294045380313118) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 11812429832) (lf 16577847527) (lf 16577847527)) (node (lf 3244301) (lf 135251742343190) (lf 3244301) (lf 3244301))) (node (node (lf 11879653541) (lf 123158389325888) (lf 11879653541) (lf 11879653541)) (node (lf 130856783577286) (lf 7379508371979579588652) (lf 130856783577286) (lf 130856783577286)) (node (lf 69826438291503) (lf 1071946881670430756) (lf 69826438291503) (lf 69826438291503)) (node (lf 3350935) (lf 936856486444400708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3342709) (lf 4765048839) (lf 4765048839)) (node (lf 1080961228892078224) (lf 6346436645261274316816) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 53332287348809) (lf 9150666020136072118318) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443547829) (lf 91262015406088) (lf 16443547829) (lf 16443547829))) (node (node (lf 1225023080250851336) (lf 900827138461597726) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1466523) (lf 756691603112132638) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 1144031961552699456) (lf 1876131) (lf 1876131)) (node (lf 1720444884832141422) (lf 1153035863212032012) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 29140078338053) (lf 1144009971319988270) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453701) (lf 9150593953745941037086) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751456828358694338600) (lf 96767426265100) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211543) (lf 1044931881579905060) (lf 3211543) (lf 3211543))) (node (node (lf 8633859947400709554314) (lf 1008916274136809539) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712273) (lf 963864884029161516) (lf 1712273) (lf 1712273)) (node (lf 16040943791) (lf 11812167768) (lf 16040943791) (lf 16040943791)) (node (lf 3227975) (lf 1044949474571255888) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205152083120300036) (lf 3383707) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64324987297813) (lf 6641611572038928285712) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007711) (lf 7896161325630509187124) (lf 1007711) (lf 1007711)) (node (lf 140204444672215) (lf 107763951239176) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3556941843) (lf 810740302842593320) (lf 3556941843) (lf 3556941843)) (node (lf 12819226783) (lf 6715398556030482104350) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 9150666034429723279432) (lf 7852630117) (lf 7852630117)) (node (lf 17249067233) (lf 936845489046421518) (lf 17249067233) (lf 17249067233))) (node (node (lf 1368103) (lf 1116991674574110772) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 9150404808059149271080) (lf 57730333810761) (lf 57730333810761)) (node (lf 9150634525732254580904) (lf 1044920335231418382) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178789) (lf 1153035864822644772) (lf 3178789) (lf 3178789))) (node (node (lf 103915460010125) (lf 1080980466318344259) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 8265105209906579554348) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 1107993270875504708) (lf 132507192107241) (lf 132507192107241)) (node (lf 3359063) (lf 1108019660563857524) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p37455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fc3c9855f0aba1a6c2f585ed1ef2462c7bf519da32e3dbc293804b233745dc03d519990ee1cbc03d519780623c5a871cf6b1cda0df4025919700ca3d440d58035062601ec7b98f1721c61cc20f9c1fb03e60b8a8cbcf6f0a4e3dac736837d006a012c794919586263dcc78b843b08320d1c1949193a16a1f728c8c81b0f25463e3c6918d90f21f44193518b829a062c8b4818905263df4107853f0dce44948c4c4e90bd1461e1d18f6b006a0c9a8c2c4f71eee13ec8c1c3a31ed5460627b855ea2ff157c1a2917da21220da8bdc3130a0a105c194517983763d6a8bbc73922eb1efc3f2834488ab0c541a1445388a6121422a5173880211428b8c6310a3613ca8b7c419065141fe18d907ea2db013c08d800300f545ae01a807aa2d30a6c8a95167806600bc7655165862a0d1c08c9163a29e1f828b0c531087e0d1a8afc83d00f6457640d8736a2b7143c35f857ea2b30154041800ea2a705348a951578f1e1d164318744a2ab447c03d51538a52016c0c551518c621acc34b514f909a1d828a6d0690269452e253834b089942ce03290b2a29312ac2285147895a175437850c1860243028a2c38f0a2215e28a1c153008605d28a0c49921f144fe16786ff0ded1e7642b879ca27b149c2af513b8396087289cc51f02f9021604280a2a26f13c4015513589ae44ce26c85e8a0eb08743629074a2631efc41f512f90ee1f6c1a24167829600e40f48166a25b18c4892512b810a033a34cc6310cc51a5634a84e30d31068e0aa8547034544a67f28fdf0d463f723dec889059a1f343de5127853e220c3d9c8710f65449629f86e70d25448e201863c90b721e442d41d582ae0754015511580a64452890c01f09e51bb629a8345862a0d12115c22b0dda17a288fc78b0e5d447616a848aa237128c1e0511990f21cc288bc78b106d445618a8345222701e443ec7db10ee1cba3fac87d10fe1fd23fcc8710ff1444627986370915443e29b857aa21b0b343e0887f0f6921be175830a8e4b1c94437510b86260c9a884c8770fb5441e0a58166a20b0c4c27d8375064d440e319848aa20313ec1bc855ea1ff198436b50fd895604f287dc4b106061bda87cd0ef097143de19683a6a1eb12a434686f4a1e7197432984f2a1e312ec877c30d21db209441387c8896f123423284b6a1c3196436d50cf888a3d1685587769e8712b42ed86f705b2163a798c6d70db218c428a84f29de71cc438bc00f0e2e1c52778c6790dea121431e4eef89761b8c776d06710393bae18086f89dd3203439a478989fa059a035c04f00d6014c0288f2f1e6e0134775822501b23d0c06887891dca3d12773c2fd0de53b9630f825c8f13013c035805300a23cbc0dc8f3680d703640278051009a012c0358f391e623bb40aa85490f1101ae0278051009a3b94035804f009a0ecc1d88ef280d715240aa804b1dce01ac3c4c1b9033d01ae773804f009a012c112806b0d361e240c78ee31de20aac77a86a11ddd3b8e30e838d0b0101ae773822500d201ac027804d21c2063c77782ab057a3bd47718b950a560e341c48ef11dd210648674ee7809e014c0268ee6a1d7109c24550e98966051a873c1550a7a06ec0cf44cb8cea132c2af50e58a1e15ea867c0090002433a871c4190e2e1f4419450e1809e014c026804b02aa15240d081b91dcd436618d90d8a1bf0c6c0a9804700554376200848aa1b7139426b90d987b20cfa42ec6191fb51d6643c8758908f21dc423471f8e3e21726c1cd830915435e40d87d6a10318748404ee587663b9286ac4c5028d1e0643c87808f1305542a481b903411c8e3918788a1a700ac044c1230111434606881468447088c11082e2a17b42f419450cf89f6157c8518328901b21344064eed9dda089479850cb87b60e9a861c3b321951dce8618772a19b16d411d472d8ee61cb440e84ba9dcf3cdc1d98ee6a1970ec411d50c98346150c2a386f8a18f05540d150c58bce033411d50c390fe2072860c4ad0bce1bda85fc1550a92068a3e9c3ed074d10be200842e8e7f1f4c431873ea17b042485dc7d5217321343ad484390c6210a3d6c5a90b66301a395c72b0f5942de17a86d8a16b21e43e850b38a920682858c84310c61f4a857c81d0fff21fc3ff50ad8ea6207a3cdc87b0f3520164138804a1571c9440050a98fae206c3c350a78fa221e440550a58f5221c43b550a38fa221e441c50a18aaa05747af509f90a617e284ec1d3046d426e29c85788b07135c34945818b02135c2c150998bf6214e43e887f10a5215619d84308e4f1c9c42a50978562425616e823ea127055c0ac82e2a1230bdc2d986daa11f1c9c3a880dc8ed31f0c3a9c87b0ed11ca63e480dd0e521d4a846c7c30f4f21ec3d3508b863e122a844c45d07fe108a843c0a102e6082a842c26b03a60bcc171508384c60a7a840c1c504b941fe28d833ea0fb1dfc3c5c8770f1541ee04580dca0f34184187482b86121f2e39587ca8e271c4c41584d4a0eb41d43715077843a41d644287a390ae1e8a3cfc87f0f3d41ce200842ca0e30c34837c13720db1f04835c87f0ee541a6443877b904e1dea833c87f10f941961798204a0c70c34830c87d10fe1f0282fc2eb061a024c3e4812b20bb1ca43b7505b812604ac06e876910f61d3282cc48f05d604a225fc499026912f625f84770979415e2c782e10915) (ReplayFast.packedGroup 6 0x3c5c794843b01ee0d1c3ee88790e2a02340074221855a01bc03481a501a208847ad882d0eb63dcc7a88f7d0a66476c7b58313029a42f4149918d041e06343c688790fa246ea85ec313058a09e47b98f171e5203dc20c90bca31b472c12e475b855a069441691db1ed60c4c29d82211ea23d6c037806901a236d48ee8f771ee646f43eb87d5103621344178793109e1d6c8ef8ef90b8615ec12f850f1ef6105c8d082c504f23c5c8c68f28a3430a9415481f28b8705342f586071ef214bc10b8585234206342e1829323c9477e06891dea3cb1b7434951df9ee6476c7b5814d1b6a477c107822d1ef214bc0c68293058a09e478b8f2901ee106408451df8a7644ac12e825502720eec30d81f321f60a948cac6390d2520b6156822100de01a47b78f510a6a0c547ad814d034a3dcc78b8f2901ee10ec8ca83471ed61f743f187e10a2221e440d884d105a1f44427876102360a4c14d91871efa3ddc29c91a10af6474434951a781ee046a8c6c0f70211088615681a501a2055429e819f03420be47ad82211b6a0a8c17181fb2396097a8c1d0e31ef214f40aa81a5033e083c7b791df234e14b48f28f76a2cf213c2e242ad855a0144026918d1ea145560e291cb0b010ab61568f7d22ce3d4479491970a66053414d91550315459e8cb916723063dba8f8c4050915468e069918d9eb645e477c51839eb601ec0dd91db1ed60c4c8c68730a2f308948735167a34645e401a918322cd46b627284e70055468e02982ad1efa3ddc8f88f511e52464618a829b22c246b48c887e2a2f30ab47be805322f2468a8f8c2ad1efa14c402983410a7a3d6c87381bb21c6083c8d38f7923cb1f8c2c2881b109e17142f591c98af616048dcc5110725468e2988344855b0ab47a891a31ede46e418e85391b6a00d47b5838b06b6112e224844b091546e67b980512371470628891c8a373470403d51a3855a3d4402891a300a246c68cb807aa35f129c24551998dda45e68cc87da855b14e46da8155235e3dbc7b99179033e06848ed82ad1ed63ca41898035009e01ec39888790fa246c47ad82f5044546be0aa853900a645e40d082931e5246e403d80031ee610ec08d8761109a1f848d751b980a61ce43df87e5235f3d6c8d3d0e31ef2133e296834486873dd41a191b7234e069427a8f5b099e14ec8ed857b1ed618442808f76899f46e48d391af1ea23d6c0d284cf1edd45d68ba8794899f3df402884f5099e13248e685371ef23dcc8c587e310361e4c8f891cb23c947c67be91ef85363ca28dcd1a7235e3d4402881a509ea1334264853923ba15fc7bb84ff0a023dec7b5838b1ee63dbc8dc9151086647168e28346a35f469c29e91af1ee5469e8db91a6a3db19e427951eb80a6462a8d3d1eb00fe469a157c2ad055e0b8a8f5cf770a023dac8d391e7a37e476a8d3cf6f00a63dcc03e84cd09921ce43df87e5068e10ec79443439eea469c1a151d9871615f28d3d1b7234d470e02791d8a34f469c28681a523ce14ec8e151e98f7e21a28f3d1a723ba3df40d28f6f00a63d6c30885811ee60e4c8c587db10ee1cbc03b83a322cd47960c6820f042e3be48f1c0e904b9478643c882d09a9477e28681a52385477628681a50a72470a8ebc1550341469e8db91a6a39f00d420b917b0c921c7e38f87d6a34f469c29d81a51ee6476c7b5803523ba3d4402891cf0af6143c8eb8f7aa3bb469c7b9853b235d476e29d838b0a2215fa8d7c155034a067c7ad82251df201348d785110a1e3dac7bd91d9806a475e8bd91d5a23201da8d7d1af1efd474e2c091cfa3963d6a8d3d1b71ede469c29c8f7d00a63dcc8c591c58fb621dc39791d2a34f3ddc7b981a51eb6014c8e791c51ea214d48dc814d00a6469c8e9d19700ed474636e85eb0c0e3de42c285c0a34f0c54398873910f21efc41687e52342469c1a351b9852646e479451cf9efa462c3ed88770e5e01dc01a8f6b0a2247328dcc053062a10ec8dc8346a39b15ec8e5c61b1efd468626d862b0af6135430391a0a38b014c18a81550a7a0684794829305563df48b0843f23731f6c3f08877109a1cbc3b080770006046a03fd1b90a7614348e2407d80fa000403f51c9871615e28e3c2ab034147168df857aa38715ec8dcc60d1efd0d0e7ba83431ee646e47a8805100fa46dc8e0d1c10e6221e43e891c3237e2e528e0c73110f21f448e091c3871646f47b551c18a761a6c8de8f6b0a2215fc8dfc1c51eb546f6189803523770ca420c8f16a3733dcc29d8155037a3ca40d0804f05260aac03e8f7d0e5e10f443b875d023603dc78b51b78d823dfa8dac7530ee9446688c87d0a36700d48bd51b1806a0ca48bd840f1ef6143c34c51af8a7a06ec30d857aa35b053429a818aa35714c488a51a9862a053429a818b068e0a4c8d3c4330d2d46963f191910311468e39c87bf0fca1bb28d0c5851ef1467e15e8b9c86873dbc0298f7300fa1ce43df87e506863ca28c5c3150a6210e41a34343862a10ec1a150e3844e439a2adce6d21c63ddc068918b034a06ac0398f5b1ea2467c0328f6f0a4e0c54794804b003e00847b9843b068e1f8c40d883d0ab61a6c35086a31efa3dec7bf86310a8e0aac892819d22e208842c7519f8bd617b412e82271ef1462e8c5919d870a3dca8c5cf77009646740328f511e5214a478b803100f61ce439b87bf1036)) (q (ReplayFast.packedGroup 6 0x3c5e03091789df30bf487a47db80ca42fa106c6590e1d062e294814d0fb6062a103c20705a60832765c5d90c4939b61bc916e9b6b129c1e2484f810602ca425c03f22dd20fe17c90848edf1dbc16688270f751e563df8794864f00ec1934117825e0d148b181168fef14fc8c247658cea47a43b247dba22e157a2add17d0ab9132e38b87dc800739b44278f1709960694736800303563d442ad80650e6e3df47b986a11e5210f41c28f5b02aa152485982931b6a06848d387650f7e203c8b28f7b0d9a3dfa3e8c20f01651d860aa82ab0a8e06722adcf290ab63c5a3aec4af077d06860aa81a1033e0a8c111455b800639b47b784cb03563d440aa81a51eb61d74030855b1efa0aac2a3918f0339156e0018e6d099606ac7a880611df20dc418a9161087e1f7485e887901a61f442ad8eca8ebb39b407b80031ede0dc418a84cb03563d440aa81a51eb61cdc7be9161087e1f84426876102360a4c8c681a08e6f055442544cb9cda000c8ce84ca8e2b21ec3fb44cb9cda132c7a880511e2e3ca47ad8e6d1ee644c43ed84cb1ea23de4001852922be3dac7ba87390f7e20fc2af843323023ddc1d18ecb029a1cdc40d87930312083c266872f10ee1d7439888790e2a00c407b800f02324564040812f1df2018c8d8c0e9019d3de621980030d361a843518f7d1ef63dfc7948f791e2d132e3ed913108663dcc7ad8e6d0372132a7bcc63100063dd48aa873905261efc892883f1ef2148c3658f7709ee17b42ae516f862613ec8b747dba26210cc73680031ede0c542938053068e1f6c43b872f236146de0978146a2633ca48988f51237639b47b9804f236e46c28dec769060d46de00185290e721cdc3df881b107e1e4c2af916909f23df48db8f7aa2633dcc7ad80030a9606e48988f6f072e10ec5c751bb9ee639b479480030d423df43518f7b234a3d4402891b1236f000c8d28f510a521ce439b87bf10361f943c99153052645442a28f6f1ddf0c5477751a58a8e0aac8a8515f806a457c88051a3895e051a8d0c14d042e06228cfc41d06530c4c1945197829a062a8c7c227078546360cd8543044a0f0a8c3c14d099e085c8d251858dce1a428b6c0d300f1156e7368003230a461c2ad48698a4e0d12265c003070a0554859829309963ca43df87390eca45b2265c869107e000c14982ab1efa149435084caa2ab013c7ba8067234d44c6001815521660aac7be86a1087a467a7bac03100f50316062802a9ddf10ec1a3481582aa0aac85948018882120c40088711029213e0278f289097151c8e348498e7244c42ae4841a2621ce23ebc5e71dd51ed688c807a80073dd48db80031eea1ed41ae91d28f6b46fc7ba43b98772122a005c00b01651e4624b8eee8e8321e4420464d8a0a107432645c381660aa643b8740854b218c42542218b8a1e543df8850823b12b4845406990fe1ed416640678ec2213439a40039eea01a4025806700ca018c7a88f291cda3be40a682210d361ae435f8f731efa3dec14d8533087a18b433a886510d221343df87910e6a1d940c6811b023a000c05580768443018c77c8e6d1e5201947a8853b00963dcc7ad81c523b63dac8aa8353054a3df414d843d239a0c4c27a82211e2d0a9618981c5054a18447bb8501237a1f5c3e8887910361e34424882f0b850a960e28db50af6136c427869701a2034c15282a91d9607cc12f51838a7647028b3c0f7083200fc0845165883611c2033cf7500ce01a2433c4a3098d1d6e318869080cf3dbc8b28f510a6a39b4033869b0d721afc7b98f7d1ef647ac21c862d0fc6206c43391ef0ce9019e8b28f51009600447948067230603447368f6f0a6a0c547b9843b068e1f6c43b872f22ce1f844268761029a3c5c01880f702360a6c7ad8f7d0a721d6c8e48ecb0c36184404281fb0db1460e7368f6f0a6a0c547b9843b2389459e0d291b0a2cb012c030916486870d0c26751659e5239b47b791650d361ae435f8f731efa3dec21d91eb0fb621dc404847108363c5a8b2cef91e5206f429e8f6f1ee6472421d85eb23063d6c30386111ef23ddc78b852d099e161407b87e322ca206c0559166a3073ca47368f7308763c5c85ec031216301dc39c87bf0fca1152427c5110a1e3dac8e18f7a80d301a4736482d82aa42ca3efc71f0c990cfe18d833e89ff0d141a1c0b30e8a1f7a156c5390af5088601f841901ee0ca408d87cf00ff21dc3ae40699eea0d0c156853b00d213d403f86bf1ef613fc2828f771ed60e2c7ad81c5044101fe156806900fe3ddc28091e71ed50ab68db82ad105a3d447b780531ee6213c7be918b08721f8478b8f29109a03dc14d87610235213e7ad81a500a601a427a84cd099214e48ee857b1eee13fc7bd86311e5210ec1a387e30fc2206c426884f0ec23ca429c91d11e2e1a4c07b8293023520b67b782ad1eb6014c8c142ad9ede465c02980690992466a034d1b700d10886308857c80df1f4420c8879101611d2034c0d1055a0694034806f04423b2c06991a31eb63be47a8814d105a476c7b58f73062642f414991a11efa14cc858820f231e0632858c31304ba18447bb8327216246328d0c14d034a47748de8f770fae206c4228793231a083c116818d0a5e3de28c6c25d04aa17ac30381e11ef216142cb482d84423b2c15691a31ea2053403780691ede14d43adc3151ee6) (q (ReplayFast.packedGroup 6 0x3c4a08bcebd00a201dc39890b522b2411a04bcebd1e2e439c789820f009a020c06980770b861cba009c02d0022004c0d28ebd0356148c0d68fb51ff63e2c0238043202e3c94770837d012e40b47a68ebd00a603dc8fc91fb207e3c4c11280eb0336033c1498116812f13ec75e837d035a3e2c7fd81ab1f6a069472292070a923c4c0d0804d01a607d4146807702ee1cc428e90b5233e414a036c1a520a23af4722816b1dc2025c0368f8b0e7a413c0d583711f6a3fec904902c8e7b01b47c58513034a3fec07ad04706ba3af41b78381205a40fc29d91c480db3af4036807306ba3b840d28e45035a069c8278fb51ff6055429e8f171e263d34041873d205a0c74032882d0342067c425829305a6083c21980b30e8e453c08d80f521a51cf675e836f208d025e75e802f034a3914901902d23fa3c4c02680d300ee1cc4397873d0552025c82781ab035a3ed47fd8f8b241301942a481a102eb07d41468174812f3af40698083009a025c7c581a71f6a3fec03287d121cd025e75e802f034a144c0bc81e1012d47f675e802f034a481c82791fd1ff640fc78b80d91f6a069c0288f8b00ee144c398817b216a0a3c829920920ab1b0482a5209a3b6405c8bd9046a40f018c0d28ebd03563ed47fd8225240b15240cf5203834a3af472291f9207e47ec78991fd209e06ac0d68fb51ff63e2c03082250336067c15182a709ae48060bd8179051a47fe0f882e2a3fb069475e8e451ff603ac78b8fb5034e3e2c289817b02f207d40f8828905c608a484051fb805e034c8f751f98a5a014c01780d9044747ac1a2416b834a414475e8e4504463e2c0d681a70066413c7da8ffb1e2e14f478991f903c207ec0d08065205a472c26787dd216a1e048f780d101ae40fc30e825d032e47ec2bd82c509ea09e40b551fba3961afc823905322f647228e5cebd06d60d948e551ef809a47ba8fccebd04463e2c7fd81ad209e06948fbc0ed04be47d630d9054a3e703bc30e825e8447069475e82231f6a06ac7fd904f03ee4772111c1a51c8a3fec0ffc1ff03ee05e48a184d709b20a240d08223003606740ef82a705c547be26791eb90fa01da0ffc28d03fd1cee39d8096a3d301fc3bf51e7868a464c88551df8a3a05ea8eec51302f1474e3c088390ab9474620091aea39f1f643918168a39b106419441ff83fe05d28e5d03f23930e7c80b47198a6e1c6241fd1d7033e05ec41f8178a38f147c0bd51c58c3a15f28e1c51f02f1470621d904690af03dc041803709970c542658eee807f00fc18980f710ae459a8dfc4a7089946ee3c081688f0b42e43c2473f8e7e025a8d4c529035606223d8c7310e5e1e043c58169220e06248cb82ed04f6072c38d87b1053d467602881ab1ee946465678ad508b22b1a42cc23310b121fe43f90be9ddf0174777518f8c9e13ca33ac62d22f619d440b87d4a31b12e43dd881ea30f17c47b1518584e6448a8c0c1db09e545f624283c4a2f3121c1e051718a4e13ec8bf516f895e04f28b1c5370a1a17fc2bd5161883211c28afd0b522b300fc20c8324a2af143c29c86b10af544fe305825ca263462c21c9130a2731d4c82c51318fc22034239406f80de1f323fbc6370fed445e87a8f62a1fb043438b455b868a17c42ad50f58c621abc3fb50c9a2121bb285fc03b220942f62828328a1673d7421e8f66a14712bc17d813ca12f0b3c15845618ac202ca842c5390d7215fa38cc6030af1158e29c86b10eb515863a287188993158c2648560a0b7020c38b4f7f8a2e0eaa7beccf5022632b27bdc4b102793de66d9848a9eef453c0074f7385f2425a7b7c2dd05613b9628685ff0af921fe851887b89f6157243cc54106b5219643286ec90ef12141e048718166455c0c448658fca1e540c44863844e21662a1819e90af42e4007484d8a920d6a425c53b06b520d602f91a8834306e40d0483386f6473a418c2f120b50c9e1898326905f14b48c3482782aa4322412c31b22e1206e02f91908457182c115478982961e2240cc0f11dc905ae0a5816a82cb052c0b24169829605a2192c31306490cae189832a831b05340c64187829a061a1a3c315068d06260a681888dbf1b1436f46e58d8a1b92370c6c50dc10d2618a83488dc71b1437147cd86f2212a3bec7cd0ef91dc63e687708eab1f343aa47eb904e1faa3fdc82710491efe41387fa8e431efc39047498f7e1d2239cc7bf0e711ee640d87b88e3b206c38e47e390361f8a3b1c81b0ec51fa642b87e88f2f215c3cb475190ae1d423f3c8710fcd1ea643887a8902721ec40947bb90f61eea38dc87b0e351fb643f87ec8f5f21fc3d74817909a21923f9c8630fe50e6e43c839a8e7b21e439e471190ee1c42317c8590c5d142e41a850a902720cc28544d590621352408c82f09a9120e40c84828fdb204424147eb902e120a3ddc81309050e6e3f5839a8f731fb41cd42cd8f760b323dbc7b905991c6e3db82cc801f1c6c00747198e32003a388c711001d1c7638e800e8e431c8400744cf80b2133a7b5c36f23d53d6e0a9913882cf140c0b346ed80be1bb27a8c4a5227d3ca608f90fc81fb048407e41df82ae077a0cfc155033d06760aa819c82fb054c0be417b82a605ea0bbc15302ed05e60a98178833705540cd435b863a0d6a13bc15904ed103618f840c82eb054c0ba413d823e04f23ebc4ad0fad) (ReplayFast.packedGroup 6 0x156a41fc0130a6e443c2be86bf0716414c8bd90168e7f004c28981c31ff606d630381b48ab7473480b42a78a3e011c41f41f5a2ba01d20b5c16b1ff505d6017911482d7004c2a18f131d7a3914113816b034a067c0ce801b002207d4303904f035a3e2c15382a302ea0b8c0f882238b1a077a0fac013044e150c0d2819f00ca40b40ce8ebd1c8a088c26c85e9095a0bf437a855b209e07d428985111f16405c01982a3227e095c06881e103e63b84041873f0b85156e00982270a8606940cf8011033a3af472281ad1f160a8c0ba91ff04ad088e00982270a8606940cf8011033a3af47228223209e06b47c582a705464802111c1a5002606d682a910e82d7004c2a18f1302d6413c87181bb0c0e01948168f4d03ea06d43979109205a3af4789804d238211520facebd06ba0d940fa857c82d7004c7898ebd02d606d41c18371207e0ec481641b59d7a013404b8ee1036a3e2c019807a836b3af40da81f7008605e428f916b202d05ae75e8f13009a05aa0d0c4e909b2198a0b5cebd0e5e442400982270a8606e40cf8065205a0dc4434401380263d3204bc02f009a45b2035c06b00f9004e1118ebd03423b840178013009e01ec0b58f8b012e413c39890b503423b842ad903f217e405c0238ebd20a2004c111804f0f0a13e482984f5051e05ec0df8ffa909306fc147817a8ab7156c7fd47d1808e0cfa2adc72f055244243c5816b1f163af4027822303423b84009905110923c4c267808301a601b48168fb50ab615240da87d1033d212639791090446414404b904f0a460ecc1a2902c82d73af4027822303423b848288097209e148c00984fd0f0a40fc0b5902d22ee004c1118ebd03423b84027802f00f51e16017852301b217c4424807882d73af40d08ee102d6025c82784fd1d7a013c11181a11dc200bc8288523002601e4398872f22ba1e04154883d0f1215740f08ffb0bd60ecc78980830166083c078825a84473af404b8223209d156e04b904f20a23af403280631f6a1874789416b81a605aa0d0c097209e3af40d08223870a411a0ffc22302d1068675e81a1009e3d320d0c097209e06847c584fd0ab6414429180131d7a01ec398872f22ba1e043c5883d0f1215740f085eb0be23fec81f80ef03fe0a347da41ff812e413c75e91a9041e096a0d0c55b00263af40d08f13009a01ec0d08f1303fe3fea0d0c0e3008606820ffcebd009a010c04b904f20a21cbc3c581ff1f6a187610b91a88ab73af4193c0311e490a360dc825e83ff39140da81fe834302140fb8ffa82cb148c2ad4097812e3fea07ac50f0d7615e2036c52f005e034c0364097838a05947708ebd012e40fc07a904707020ea4288905123f240b429d91f50af9025e8238ebd03423af40b28ee1005e0a340098097202e14443c285210a76466c81640979d7a0594770802f051a004c3da80971f1614240b283271dc103d604b8f8b0c3a03d481f461d86ba3af40b28ee1005e0a34009905101b201e439890b50b863b8c80b45c38a12442a07ac35d012e3e2c0b28ee1051a41441c7838d202e40b4284852d225e1f3c19340979d7a0594770802f002603d404b85210a7640b4146919b1d79025e2898097207e18742be8097207e03d475e81651dc200bc146801320a20e34816852d2335025e04b816507920ea204bc0f5012e144c0b28ee10026414475e85c30f0a40fc06c8a651dc70e2c816873d8a5a1cf2532c57d04a229923c2c61d0e8f0e3c2be45c38a26011c0bd80f502ca3b840098ebd0a4214ec816873d207e0e3c2e1473d805e036488a45c38c3a0b042c040f58a2603d212cc53b0af9025e2898ebd02ca3b840178179002209647da80f5012d09662898179008e4144297901702ca3b8414680130b861cbc3c58189041e085c78983a90c3a03ac12c45c39d7a00bc03d807506ee0d94069903f02d640b2146cebd00a201347da8f171e2507ee75e81a181ea0dec0fa41659e4a06840b2861d01de097c7a681f71f16078475e8031208e004c0fd80f70d7e414c283841b04fe441c111c785021107ee75e804f02ca068430e801320a23b8c2c0902d06ba14b403d887d1ddd068682881bb1f6a14bc75e805103823e2c0198165002606840c482171e260ecc81691cb2331068675e80330f26457403d904706f647220b2c1c5207e088c8288ebd1c8a47dc0fb81fb1f1600cc0b28fb50a7a3c5c0d08f13205a035c8f741659d7a40fc11191f703ee3e2c01981e100264144028852f00f63af402880330e621cbc3c0878b220e05948cb850704f20a4c82986bf058908a629d838b22b5068603281a084473af41bb80f503eb144480b41178a5e014406b806d842e01e488f81888027414475e8e45034a01b4008802d0026413c0fa81171dc2011402190171f163c940d385091f6a3fec29e8f1703423c4c0fd804d23e640fc06b80770e6242d48e6904683eb3fec11181f5202d088e0d2851101e907d675e837b208d045e7fd8013209e00b40088ebd012e3ed40d3852f1f16011c80b8f25022e40b40fa80971f6a045c816852f1d7a014411141f59d7a069c7c58047202e144c028802d002a069472280d101b2034c81f8f130c3a420412f820f0452074c0b981f505c60a342718277052645d40c6428d8af61afc823905322f61f3c8848eef1e99045e75e811701b2034c81f816b8766)))) (q (q (ReplayFast.packedGroup 6 0x20ca92bc05306f61cc439790b5221246cc8c58de90c6237aa8afc1e71bae377469f837b005a357c6c6806b22be1cc28adc3a703cf067c0238daf1a7e36340f3915aa49f048c08f80d101a6033c6bb515b9a7e00b46ee833122b614f429d85391b8a37646f584390d75456e2868def0c1a1b042bc42098a1a15f40fac60d1bdd079e2438489034a069c6e287370a7a475c6f58d9f0526013c6ee8451087a469c8a787e11ed637641c5884a833f0b8416a820903ce37946af92571bae34fc0238daf005a0b8416d8ddd22b60dbc1c083851bb2376c6f083b30a76430c6bb804d01a607d40d281a7033e37128adcd3f1b1a37740238daf03d200b42438489249e06940d681a722b637846e287370a7a37ac2288d9f23ae10f45fa8107056a2f0a927d24f02cd456e69f80471b5e122419a842d16d606b40d38de11b8a14f48ad525786420eb292ac37b1bb9494e0278074a4a30d7403e41f582ce07d43c3524f8f0e4574035521f9a82011c69c49198932487a44cc04f234d079e92781e68e8f048c08f874683cf079c16a82e10412048416d8123023e37946af8de71b5e07a41d583ad063600ac0aa82371b8a246410b8d770e8f0f7c06741e785aa0b841048121024637946af924f1b5e07a41d583ad063600ac0aa8dc50e8e06940f381671bb21dfc29a805f0f16062408f88cd076a0f7c6bb80ab11311d1e0aa8dc509ce137c47d81a91bc218143a3524f8242048c86f83ac92370e2c0e349198242048c48d8919005543fe17a90fe854f152403282a6a49b0a3c0bb524b88ca119c55e5249863e0c7422752478a2e145421452458616490e3d987c4a483055c0aa8234a47f0cc41cc523d87de48ee2d49239865a0e9291bc4970d8a123c3dd5235880210aa11dc1d9047548ce2d2859909e548c632a865f09e548be24b91591dda12e2916c495092e337a915c4e309ae198a914c5a90759489e2479212a44b43ac1d250ad891e484c85684b8a447123c90990ad09751d5625e80dd0eaa20a2910c07301c1487e09b87738ee612e2906c24924194876833906b238a04dc2da80a5078d486e2009219894e485e1a5844ea42b0f741e2521385e2024c0955211892e126459e520f86061c3a906c18f0471482e05d8357078548262a581c6a40f0ba4897423d8cfe12a437a4239847a0b6411c5203894e1142900c0bf0bb2092c11d51ff80c60d6a8fec5a9074947de38291f58bae0c0437b51f38612418437051ef8a8e06728ecc40901f9066e030819aa397072c0c0821aa39316ec8e2c49f0dc547062aa8ff6850f0bb40ae8286a33f14640bc518989c646220fdc1cb03f5466e362866b04c61ef437050cd814a43323ccc0690f3207b28ccc51902ed45d60c08218a2db16ec36f516582ee147428c86daa2b3125c532512f839607ba88fc3590785446638490e78cb61b5a2d3c71d102116762d3859d09e5438e24d8fb48feb0ffc22e866908461fd43704ffb85ee3fea869c5bb0dc542f628b833ea13f0a14395c72b0ff9420624f8a64a0ab05fc14e50538f661dda828c5430339413e83386e2a08f101407e503f834e3e6a816c7710ff9405e3e588749ff71c2c7894fb58cd21b827c5c5550bf93d36200844e9e5f060414e4f258aaa1a9a771c5bb1dc53c5e1ab84529e2716ac36c4ee3a13e1b8a770c7a30435391e362867104c6391a75ec461097939d63709069026d39b688186629ccf0b641024e638fd6221a723c7bd0dc9391633886e094cb19ac370487d84c601a2096c10702592016402888690d3063c11a48598a2605da02ec85910d2017c02e8e6290d3216473a805b1ccd2166027805100a63cba35dc05106de14d403d887d068d0c9e28891d8836b143c35d4125858615e2009cebd064e004c09283bb205a3af41da903f06d63fec43481251e2e3ed442c81b500263af41dd919920592166009812510b23af2434c12500263af4434885980a62162434c1250026216475e83271d7a413c1b8852722ee21a2111c22305c521a60da807b1d7901ae035807a8f6f08743d187b68d7714dc30186bb0af521661dd902c8f6b1ed48bd483f80623dd488c8e6c8fa31a8c8b247b1883a42f20dac12500263af40d2873f1f6a069c0da8f8a8e7f018442c41b5834a004c75e81ab209e3fec28981b4842313f40198529009a1cc439787810f161e240b491a9232e098c176821103f701a43cc81ee83cf0ec41d5416b80620dec8e641318f820c32092cebd1e4a00c40b58fb51e2601340fd904f035614a47fd9047070a4674398872f22ba42d43c0878b107a39b48d49017041e1f442ae85eb107e3c940fd904f1ff605ac7da90471d7a0e148ce80310e6242d473690170fa207ec8278ffb01da3b840b58fb51e263af40269047070a4674397878b235208440188731216a39b480b915d107a14a40d58e470abe1a8c829851b024a1cfc7c54125810614a43988781029a1e240b487b103ce09ec07b8069059a1c5c3e0813f062e0c6418488d9024a04c43f5483f84ba096c0df81e10f123e2a3e8c4f509fa13e47c590530e7f011c424451f8a3e1f422adc605228907ee0b58fb51d7a1cfc7c581a700623c4c026855b00f63fec0e281fa8ab7156c0e28ffa8ab73fec2ad81fb83f6411a2adc0130c0e1cbc8848731216a05ac7da855b0dda40b22add0471d7a00c441f84f50a22) (ReplayFast.packedGroup 6 0x382a005c43d009e069488482a900fe3dac7059205105a083c11282931b9e002c08d44cf9b4e373423880d11ad2373c06980d71ace0e8470c4471835a36dc6d38471070a06942438489099e0044022873710c635742288d7b1ae636cc902884d044a0e241e24d73a3f247ec0018d731b1303ac6b444cf809e06b46db8da708e23624018831b070a055409084870912048c946802b1ef201842938dcf1dde1f9439c807701a2034c6a68d5c88e306b46db8da71b6236241c281ad034a121c24487cd08321f3c3ea9109101a11c46e087370ec2019403082271ef2373c2678d7a88e30e143508471087a366a6e8c61504bd35360918d4c9b7f37440d38dbe9b7b370c0d38dd49b4f36f46d38d4a8e3f1a34158464d8e3e19326e7cd7f035a35ca6e6cda5035a366a6decdbd1b9a069c6dc4dbd835606b46d64da79a7a06a469c4d818c2214f49324d698246047c11280ce9a9b07f405141798a3208040bc42ad8d720ab212cc6110a1a0962696c5ad014521260fc919e8a3b147442441ff8a0e09fc0ff42119bca084470d80f121aa3922303d07d220d08466a6927f1c460c6c9418d69008a4a2c9468dcf1a9a38346f28da71b02013406b92871b7a00cc6968079022e08447218e370a82181c0e28326a51b0484091815500ca00aa945cda7090e0f241e04e2387920e92706c1a51b4e4a1c6de83c9090e069c6f28dcf00ca218c1e24da78792369c94583a49b4f4a0c6b48de501ca4a1c6de83c9251a35340308dcf034e38346a692871b7a00cc6d392611c454a362438123023e033c11683bea5174a0c6b4804506360f246f280e525124a1c6de81210246047c03180cf00560d0c1168225048a09047218dcf064e38dc0d485f112254a2609180a3008a0e92943d2831ad20f24944928703ee3792944c1bf1bc94a1e02191c3074949de112806110c649da942c1a700f14a0e1e4928181160eaa93fc3811c4521c610b852f10e149f61ae8076a4f7127c09b52798356454a93bc487240a0efa93ad06d061549ce6f083711bb149c61be83851be9481603292048f0b0e0c27e81ad0f0938ee3ce87c69af736fc0d68e3a9ac735ec6b180d301aa35126b1cd3101ae358a6bdcd331ab203646bd526f823e051a936cdc503563782935cd4324d30db46a352679aaa435608f90d4a2c3150c8b052658a1a15f2931c67f0899498621d86baa4bf00c46ad44cb80d6357c2658d7701a634fa265c04b00c6018469f8dd91b8a367c017814d0a6a37741b7808d099603dc6c651d389fa474a92ec31d077d496e306857aa4b31bec36b524f85c20b6c091811f019e0eec11b52498b6a0efa8cecdfb1b2a1ec49268e4aa2c305540de91369ceb127c73a51378a1a0b7c244858b22c613cc35f86b90c79444e3d891b31b213dd67ba836f06ca37d27bacdf106f6381a445c033005e3572376c05322263daa359c6b306fa0e0c6f946b39a8a0dd46a046998e6201d227fc487077d080e02c84fe838735443658d54833f0c6c18e839480d701ac0e18de1033e377434c924f1b3e04840918d3f1b1a013c07b820300560c6c18e8dd9072a10ec4ed42039abe34fc0178de105c20b540a9814902aa080c6d78dc5038e06a48ce88fb11161aca035cd5f038637840cf8ddd0d32493c6cf82e102420b542438123249200ac0a9814902aa080c6d78dc5007206a402d8d3f038e363403588fb111603dc359c731011e1c5a34ccddd038637846af819f090e12243598dc50d3237ac6cf84510dda0d741b6884d1bb11bb621e86a10dda34fc2778121024606b46d790df1bae36340b590a722c11bb627791370dd91a66277802d0a8e34fc1c286991bae3dd46cf524f86f20dfc8d6cdd7073a376a359c6b3070a34fa359c6b30a5213bc6af91370abe1a8c6f486cb1bdd457e19d842aa26f00b441e915d00d634fa359c1ab1a7d1a6639b81a5036e01ac6d78731216a1e048bd832902d237a420782790a2a1acc34c4f75809e0e14277802d002e121c16d80471b5e36340d68f750e6245743c0883d02d209fc6f486ed1bd61acc31882ab0d962094349858b0ded1bb629286a10abd13be27d84fd1bae011c6d74209809e367a0fac121024613bc89b41e781a20f520e1c1210246079c0fa802b06360e9c6af81230242079c0fa802b0636375c01d831d1bb213bc1a1819f0a1a183c6ee8361038636bc284910b0f9e1e2c8848d3f1ed637ac35c857b034a06f441a8dc4838708240e1857a8413377418e8dd90636375c24384890d7e1ae46f484291bd6113420b843913e507d66ee8d5f02a636bc01c815503ce0d0c0cf8209034a07d41ae915f1bb60e9c48d8dd91a7e014c37680d90e5e01e28afc35d02a636bc1c7838d1bae376428486ed0f9e442a0fac2d50a1a07d4307857922b71b0435f86d683eb0b5428681f50af20e9c19f86590d821b5a104c2091a7d1bb60aa8dc50a6a44247778d9e8413357c0a98daf007205546e282d505c2080c0f38343033e069c02888fb0412024c1ae889700f20fc439783a722120e2c3768dd88687048409191ac83cf067c6af81e722be06941a1915aa3d747ac7b543439a7e375c6ee837b06851d1e1bd87310e5e42d488491b31ed637a43588dea8687183c286834307b215f21a1c2e105b614dc29e853b1bce371411b8dd900a2493c3a38d770106085c1a148338a0a)) (q (ReplayFast.packedGroup 6 0x1ac01580eb0746054c6eb8daf24aa01ec3988117a16a170a073c01100d601146eb9255012e084423880e71bb20044035802d012e002c10884ef1b8a376c3268de7022e20fc6bb464d8a760b8416d864d077608d2073c0110422025c005805308e2371407385370c9a083c27f40e79b8a0d046f380e7105e35da238c53d037a11c227fc53510c9039e17082db046e01ac091811f09fe039c067483f81c6493a326c0170032143416a858b0bfe13cc42485e889df14ec286860f071a049493240978422025c27783a30c9913be2778de08e47054c021802a89df13bc04b8ddb07420842277c09709de288439180450016375c6c6887b1aee013441f8ddc90f7002c10883bb1bce148c2f8887b126220e2391ca2109de0c7404b800b04224a34391888b13da0484091804b00a200ac0a98dac9117025c510872309de0c74946800b02b6071c4c98079009a3562391c2110246034405187232152222a6accd5900f1264e4c982109ab30484091804b00a200ac6ba80e3112d288604b80eb042113be04b800b0422376402984ef01d627b603c89938e6224c685a888b87420e8c6ed91051bad1c8e005821103c208043c48dae89df014c10880eb01a2002c108812309de0e8405183a31bb607841008dd7220a36bc3ec87230f1113be0228dd709de149c8f340eb806a0e8c6eb409780d6025c0308dc501d649cc6f0888b0a52132c00591151bb1222e0178d5e812f03ac04b8dd8909305d43cc8f3082eb121c16d82df091218f436586f4812f01ac02584cb001637841b8852702ea149c1b8800b1ab245dc04b47df89f6442a3ccc58b0dce18042f4464d9bc20df46eb42098a5e062410b8d7681d701ac03180650096002c10880eb07620e746f38dd71b8a35dc6f08d5f06fa01b204bc079012e497a075c2db00d6018c1708065046a007c00582111b8a35dc6f08d5f1b3e376c294802f0706045c04b8de70e621cbc8ae858b0a8242d43c5883d217e45a46eb8deb104a37a427c855d0bd617a43738dee801708440d2800b01d634fc936864d02f201ac03282088c9b37840d68dae841334fc07581a524e637646f08209035a149c6d7834502f21f942658d5f0e7200bc03b44cf87b20f02075c0eb034a14340bc806b002205ec147909123b911c60778dee82f3010c0bc40eb88e203aa077c50d01dd11c629e850d034a37bc077c6c124b503ae6e28daf034e34fa005c211001611c407780eb1b7a133c24387df0a7619342da83bf0c221b0416d8487099e19342da86f90f311f7e23880ef01d6184428681a50af61b046de40eb85b6133c32685b501de18440d282e1109207e4021803f04be095c11f80eb074d1e66262870e8c9b069416a864d22b6458a3b1c53702a6212400c91368c9b03bc238850d034a36fc7138e4d109207e401f8d95005a05dc6fd924d04f20dec725919d0c5a1a7c32640ef834a121c42b8d810fa2133c33a80ee899f06942868611055903be26781a50fa2383c6c080ef1c4e215c24384891b060d74238876311161e623e8c863004245823ccc04d1ad6393406991ea8ec71434308853d0af621240fc801102ee0adc8eb44cf890e16d40d28d8110ae133c33ac38d0789133e0d288570ce903be26780ef07460e4a33ac4870b6a0f1a267cd4d008a0e841c944718c2214340d284710a7a05ac2bd44718c22143469b8d3501ee351c69e805b029a152c0d2848705b60b7c24482ad08a20ac46a98533053610f408d89930ebe1d8c3c98c9d031a0bac183820f0f8e09743cb80e901da06cc6998d31007a416a0b5c6c11aa900fe0238848801708440d2800b02b6146442481f9249a00b4023817704f200fc0b5921f1a96351c69a84fb06f247343ea90b922ce34da0b5c47102d636940d58d9c88e3387c0d58dc882d705ac6c98e3d1bf2141433a416b835649c46c58dd3099e371a01fc211001614640d281f902ee09e49268849008e10c401680110086056c24382db0912215c39b88630df21144238816b007e35fc6be8d711b0a35e493884cf899e46ca0b5cda51b42361c6d18dab1b521a8427d816b083218b43ef403f809a00fc70f8df51aca38ac93880d323aa444a01fc03f087a38fc6ff8d9909f619d60b584cfa176459a01fc03f029e05444988a2105e21b143cc403f899e366401f8d6e899f0134218811f099e364c6cb8d8f1ab649c429286a12366105c33a831301061f645a5810b0e41133e01f8d671ada358493886a1236618b4326403f809a034c041803f1bf237f493887d11dd201da238c48709121144016921f1a8e34d46988d371a66354c1899167083203dc0418055087a1d5c4f68710801706942438da7001634e46a5814b099e215c2388d5d10c603c41e24d5d9b4e002c6a58d390296133c23881a510ae0194078917888e3069469b88571a6601546a38471034a351c69b848709121cdc4318d5308a2353c21e8d550c2a435456685f11a89215e93b80611b11133e06884cf1a6601846b444cf81a2069426781fd1ba23552267c0a501a2499c6b14471802201946a68d4324d634c429388571a69002e6d38dcd08e2002c00880611b9e133c06880d31a9a359a267cda71b9a11c470f800b00ca382c21d836f1b7200cc02790b0801706946d38dcd08e236e40198e1f009e121c24487371c7e1144267800b0e5e01dc1ae836f109a) (q (ReplayFast.packedGroup 6 0xf122e1c2e9060d149624892128a430bfc066813c8a3b1514224835a89ff125c25c44f99efe0e9a277c495091e12e2265d0cf02690a5e83386df052e01a2238d0910b660eb41d582070a36011c86c866102f50e8625c8eed0dc10d6617c8868868712c418186f484b3175487d42018bc219f437841fd87b60eaa0fcc3db098d079e1f384c6830f061c1e241c3891e12ea0e0c5b30db106ee2ed84f283731cb409b418987ba0eaa0c3d12b00c60efa0b2c3010bae1bca08bc67d23d901661818f7a809701448d4403f80821424194403b8242048c391403984fe05a2016c211012e00b430a8d54805b045c6a5800b007214840168d43007e012c935803b22fe045c6a58059042100ee08b8d4b042200ec02cc4f9038500ee01681171a9600fc9358d43007213940058059007635140b28d4f0a7e354c3508d4680b3012c2908186807f00b46a181171a9649a401c803f012e00b46a180590a4200ec0c3c7dd068900ee08b8d4b0076084201fc097005a350c02c80390686148408b8d4b0016121c6a28369077e00fc29f8d5307421a746a8405980be016469e81871a6500fe1a291710fc6487c41e84fd227900b601c835900720d0c01685411a9e0b6c2a28d530a9234f408b8d4b00160b7c69b82b1053645a43c690b50f0200fc69983b31a8a17c48828d41243e0cec27e81691a6a041c659403f9a7a0a6c6a782e105b6047c0528217047e30a42f88d4507be0f6c0a340398072045c01f8d4b1a820de46a341878372215a01fc0390422045c6a5839d037500e608b8d4b030e353c291800b0422048409181c11a8a17c401c83a11aa213e42ae883910761e043f981891a820c6c01f8d3902ca09640158941074634c404983d482cb17c4291855d106e1e2c008804b02ca350c94680631a7a4684699403f812e08440df803e8313045c6a5800b0be2148c27c855d10761fcc41c90b50422062443f8d391a6207f40f382008073045c6a58097001608440fc803923a634e21d0c3a11aa907f601681fc838308440c38d4f022e352c01d81c084b300b412c81688383045c6a585231072351c08b8d4b012e002c10881c10abe440427e84f91a72487c28e8d508383351c35181c28313010485a81fc830f045c6a5800b0422061c6a985251aaa06240e083a11aa21a7427c855f107200ee85a839d00750e8636582108383355410886cb1a8a062408b8d4b030e354c29282110b16002c09082df0912048c6a8863d0d3a13e4316855f1072216c0e083990a2e03ac86f8d390c96096613f8d3483fb1ec469a41c1822e352c0c38d530a4a354434e8189001613e42af88390f0200e442d90b50c5a122416f863d0422162c04b81230382350485f8d3101da028c016910a83830c6c28b84f3002e42f420786488313045c6a58189037735141bf8d468313045c6a583b124d500ee6a083a10fbe00ec6984039822e352c04b800b042207840fe81f91a6234e401c8788830f045c6a58097001608440c38d550f32083c11383b11a7a350c02f926b09fd061e6aa81171a96025c00582110f32083c113822d1a7a34cc294805703121e3c3c58745106e06ec0c386b28377045c6a5800b04221b2c6a88d4709f21a8c2af416b8cb21b5a08bc1bb1a7a045c6a18211012e184400581c11aa609641ae81c502d6160212cc81b1a6d070604b82110c2214340ca41bb822e084404b84870376215c3e883c6822f084404b8487022e06ec42b8d810fa219d208bc0970422045c1c68470832b071415641178422025c08b847100c614ec04b8123023e0d741c591b1012e02fc0e28d410422025c308850d001615ec1d38d4d02f200b469c8d350a12065435f8d50822f34f46998057012e084424383c509de083c2f381c11a72045c2658258830f0e8c6b1884f1a61045e005835d07160d2c6a08187022e1e320e0c1c10ec5061e0c481870a660a4c6a986b90d2913be108858b0a76025c308850d090e0b6c2f484cb055a03bc37a44cb838a025a08bc041022d11c60e28258812f025c69f42098412381c70283731be108261048df506ce37ca104c36106be3852100c1230402028a0cac7b104fe473a075c0212241039e2c582d502ea1b9c7984097812e002c10882091bb211c40ca8ddb01d6170c6f380e700d6132c27740e7842203ac07382091bb211c40ca84870746375c32680e30781193600582110246028c0f082011b5e142432645c3842203ac0ca8ddb01ce08246ec847100a6002c091852d0e7a44541a28d5f01a21f741d180a3216a375c10085c31b5d03ae01780eb1abd193688590a9220d13be6f584ef01ae35dc0308dc51036367a277d1ab1bd5132e29b8def090e1e6406583c0832b08441048dd908e2025c286800b0c1e0e746eb83a11bba00d46ec8053090e122403584cb00f21bb4397874724ae37ac3c591090a7220d42bd8dc5032a113c34b447186ca0dac8d64209842208246ee838106f646b2104cddd08e2018c6bb831d01ce4a346cf8dc500a20534005811f0412132c6af807d005e020c03687311bce0ec40798357069e2ae452888a721f9082623882db063a039c94682e100c608d400f8dc500a2025c29d82110a1a002c24380eb074601ec6eb87310e5e42d43c5917b041237a46f3858b0bfe17a4279834f0c6203d437a4471863a039c9468dc500a2002c10881210246) (ReplayFast.packedGroup 6 0x39d230fc61f0c160f1233dc34d07851946203867b0ca2357a2cec59d1acd43f6349866b2001435625683c6a19f179c11f50cd893e45348e250bf819a08fa85dccbd0cd232e2858c3bb08a542a615a8c9f213b06047394e239c463a42847c82722dd1ba634b86e91e993b0e72d8ec301b23bfa834ce5b1ca60354741505ba21e15ec77ac5390df139361a584ce9b630d2c7bf419b98661d840cd8c9f0582338c6d88cd90cda393459b80ab02263bd22a8c5511cf93dfe25383be927301cc49c4f798e7e01627adc57b221e14e43794dd98b6a3762777c3cf0aa617ea776c40d091506ee256820103761bda774c49d0d66044c8a64e7b904e09b41714e4d833645ba725c6650dc9390e0e98235213a02942da8e4324f5392676b8e8501a63c02722cfef1fd617b47f64d7b8b7635ec721d06923891a0634083429c7f126c8694e3d997632a42a98cbc9c6f16d410e4de785fa35da6c6d0511b1924e649c8e7a9b7f21dc2274db1a3de1f6c2294d8d8fb6066c1e149399cee0dfc73c45519ce206a475d406189620c0c030454d8d1a1be2150c5d50df1077e3e0830e812336c40ef886f0f8a1c943e187530f820ad415f82c105d60bd436e80d105421c3c87f86d70c7e051c29090671c6e02449098b6c854321bc3e287250f861d4c3e0906705d60bd42d486db1b1a18fc3308e3f01231ebc8338e371c7a36fc9098129012202345da893d127230245fb8101030219ac35382a10dbe3cbc10985510a9a01542de8de69c7f36fc71b9213181219ac3f18d8515ea14945a64db19bf20bd40ef86dd1b6216ac15a82f503be0704848828f0cc20c3c3e187530f82419c1758da9011638f26c3c5b51b0d38f60958e378922343c23b84910dc219ac6584d8d96fa36341ee92809c473b740698f089c3711dc0944e0f8cd645b2063c0c70dbd36365d1866b1b1a04aa706c4a70ec5382e3b385249c0f19942da86e49c0b1bec8604dff8ae20e5a0efc2c103bd37f68de81289bf716440f74df98cb642426fac34d072537c62f2802b018a447a6f5c1db0b1d37a61a583be9bcf09a42d34de58bde03726f0c5530d5935461ec8d509bb3199437c4dd58bb6163a6e9c5c31c76481a6e8c34b0725373e6ac847f026d077e15a81de9b9b164436c4dc7893a41c26e2c0450145370684592309b73422c79841df9afe077a6ced231036a14e469a4d978d4e19943eb41df9b3a077c6dc886f0f861d4c87f8d97181614946884dbf97aa14946584dbd980e14946864db98e1e365e43787c70ea21f0c3a982bf1b2e31645ba8bb5012614946248db3187e0f3c9104d9785d621bc3e1879b0ea61f0415f82f51b7a365c5ea80930a4a44bc6dc8cb09b2f03446cb81469b7b0bd45b68093039614940f78db9172d365e3cf818100b202946cb4db98b22366a6d9c661109d077e6ce82f303be36c638781c083bf034415f825d061e1f0c3a987c10f3e034417581470606047c15f90910b66198414781df040e0724045812b00b212440528c49196245d45cb4dad84ba11c26d5c2eb1b4334f40954d9d9b5621bc3e187531b3a36826d5c2f31e260c3c17587c30ea61bf42d590910cc20a3c68884910256022c6d4c2070c3e0eaa6bbc5d51aed369625692149b430bd46cfc5a90db1367637e8c0b05ea16a42928d111b37198436d4d99892204aa6cbc21f042636562da8d938cca34d26c7c38b0785363623b86e09b170d2c1e14d898f8e0c1a6c2c4af0bb236126c3c0a52429361606692149b0705646ad4d81a38a433493d4d7f81a235a26bec1d705c53566835879f1ab201a26bdc49f10990a5e14b821a9af312bc41383c49acb1a046b24d77895a1bda6bad08f0ef115ce2b98254904f03244134d73822612746b5c30720da04d2109c7af0f3e06046b540c78596084c14e40c581960312060c0c7018135c60558a209adf1e743b64d6d814a01626b5cf2f059608626b4c521028d359e2c784f2904f030c0154061904e018402c4d65895a1bd26b0c2dd05a60b846a140c1818200aa6afc26f0c7928b649d893f09e528a65148a2d09e535763a981269ab709b40154d5984320a540994d53a0d604da698c68b1a61354625683bf069a0d2c4c9848b030e0c0c37c86370d2d353e775848b0a8a18dc22486969a9b4a241d54d43a12646041714043808602126a0c06123ad34f63b4830e9a7345cc66c4d378392082a426c0ab026d210e08981328f072134148428990861e0a0efc2f30511021e04381de8513081414482e29a6b12c418186f89a67178c2794d318d0a13ca614c4030851288624e813693db0f6487b499387b20eaa498c5dd0b1d222e0eb858e90ff1f0c187487b87de48e2438c11310d3127409a48658f960c3a42bc5b50435213e1968430909b0b7410548498b961744279483f83a6081241dc34b08a520d62e685d309e51e4636287908a0f015c438406d80ae01b2037c37900dd00e62838038905f1024901481b8062494a30ec0510c3918be363862e87370c5c1cd47b9862e1ee2376c2410dd91f8e24f86e08c9b128c32641f9894607e2100c4ad04011e6629f8798864f14ec19347df86f646ca290c4af0a411f4618e928c8f63011c8e1476380ca21323a3c0471eb51d1688e86d88e7b419c24f86e10e47199422846ed8602178c0c9909c8d67126c7224675894a0bf437a464d87b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c833875324ff434c23b812a96db12bc1668bb5180e2f840488bc505de24ec49f811f10de1f043e190670ea61e9c9388bf7091610148ba8c0b16da022c94b8bd504c60164413833b0862012431f927ea52f0c0c08f84af0916101409e908f06760eb41d3859f0b5e0ed46988d3496db0b3408f8bb517c2301c43787c120ce02445e282ef0f861d4c9388bf722ea302c18184af0916101420187c70ea224ec49f8b6d025611ec15c8bd504ee098c03481c905c60164052882701ba0cec1e484310da20e928b8c5a9031129962d491708ae70f242c88572859b4a5c1668b75186629948f78c5ca52b0ffc2104a658b861f043e190670ea6484c23b82b9184e0b0c5328c5a859b4a5c1668091252a31ba94dc6590da54a56048897912fa024c08f80d10b86374c3e185910ea614946409137895e0f740c483a509160cec19c8403010a44da166d297059a47be37e8258859b072c08f91ef170e3394166929aa3df072c94a905d8f86170a166c6c5252a22041788263059a41742928cd123a247ba94bd2970122024c94e8c6f191e306c0e580591ba6170c05287c10f8e1e7c3a88de504394a7694b929d16ea30cc62c8059014a024c178811f061a1f0c3e387c50ea61d44392852501ba31241e483cf187e0ae416191d1065a213c1cc8c2718b6314431f854b0cda1a9a94fc6fb0d014a7694b8059014a072c04982f10962047c94a874d0f421f0c06e821d060e0f242da8b8719c243ec69a83cf0df6331c6d8848b077e18dc2a282b90d2d4a560498753252a11ec909529781224a5c6378c8f1926306c178830d20be1f0423b906721a54a5e176811f252e2dd46198c5d060e1f043e190670ea612bc29292130916312423b84010dc23144161866918b54a5e0e58093253a484c23b847b252a22043e185c3252d4a760e582ed0ece1d4c3e185c3170e3394362806904c64a6e15c8c9ea5330294851529799c2434c672529585e21d4c3cd871b024e4a4e13d81eaa52341b44384d6585fa359292fc63924bd08b6116825aa51f101420182769c8f16ec24d8e46a24f19c489386b2a51b03fc0818720a517022c87b528782ba4a0e76e91431ed149fe0ad8282a4ef129c8b95245a48a420a939c4af22e549c6177849124db041c094526b811635b406e526989561c8e2008722a4cf43ec1168058a38f011c8e352658ed61ea414050538226127414f90530269497e00a8276a11b0c1c8468282a4b7022c1d45259a14a0a1292bc31f063610a292ac66b0ce2346a929c09317c1493e6b787c0a49b0ba40f650c5837e0a42699c2ff218917762ee8d32a443009c00c80a2a43f264c19f83aca413127c09a4d9b85ea366a903c7690b85480e8339080a3f7176490a51f986a20e5a8f7c6b319b147b6332883aa3d70d2c6dfc4a71b7d02466bf8090a3cf16d4052823889c313a42708696a3bb0cb421551d58a8e1a5a8e9d0630dc5473e0ec8088846f055c0aa82368477031411d51cd8e4e17da8e1c3dd0c49064e0c98238a36719c43725121a2421b8a8d5c5df0bca13ca854c401065a10a211dc2390476065c0154299893e1f8c14c8134a0d3024c6044ec385ea196c92c4dcd843a03742f78dd284d341a476180d301ae3b520cdc15b241102460cd80d1028e024415f82b518662f8464f8b8704aa072c0c0826900c2016485480a500e6086466387a10ea6470a134c19b01a2051c0488c330582338c15a8c9f057e2e1c6e6818117c2024c178825504f23394387866b235601cc2578cc7238609a405291b2a387066c0488be10a4a36cc66851b38d8a072c3b38297236316d490a4dcd83362f8404982f105ea43fc66885250eda1e746e6912ea35b1b642cf8db8a35739cc3b08e8ea3532014220519f8812122a8ced0610b8546061ec876290af05fc42b517f87ba0f028bdd0610d6540fe1ee83c50b9640fa8bbc5a90db535be83387e283df35bc0f742978f3e0a5a2d3c1850306169a063d0670f5e031c03451759c7e47445ff5171875645b61d29169808a02128b3c6fd1b3d45868958011010909a636281cb0ece1db43a9879f00d21d443ce87c3043a08640a880db03de07ac2df85bd00a2069c281803302d21dfc3c5919704d20c1c4de87128ae7189c2b98620a0ef16ec83b90d2a2b716ec10e514d88ee1b8a89ec4af242944de4249214888b19b41ff845d02261112890d05d110d3bce779807aa23f021c171510b8a2a143c31051058126302a81fc3dd078a174427992331f3f146c1d24f9b8962422a77ac5371de936a633683ff099712742654d9d83a60904102419b857e066a6ccc5db220920661758d98833702440cd428b85163d7c81f8e868517442c0d581ad1e9d066e6bf80d1033609742d582f3028e047c6ce828f051620640f98da903813676068825d0b560bcc36d481981a209742d5813902761b6489f881883372e1c61982c119c626ec4df80d1056a327c0c0819b19c2155415a82f303824244387828b028e0184181811f1f3635f46ce419b970e30cc15a8c9f03020b0467189bb137e0bcc06885ab028e070484886fd051e0a2c6728da9040a19ac05082d9211e066c07e8f9f08121a5240cc81907894456257908a9b730d0c87d84b10a7e36e2889ce911f42069c7b4510b9cd606a47395107895a1bdc37a85db1a6144162f09230a20316d48e24d678cd2) (ReplayFast.packedGroup 6 0x164052895b043a072417182050c6a4a3c0b8495b9922047c2da8d350cca3544353855318f121ce08f918f0606424c2588d3705d60234166809105720184439895b184e0c1c3e1875324e24244624863f0cba194c6b6908d09e6056c77a81c690e734e469b82b9231e04bc175808d059a078404880d1061a1f043e187c50f3e1ebc3a987a70e4a49c42d990910dfa1bec31f8059014a36e46588d0f2456098c846828502b603fc081820510e6072471b8d349b730294258811f2116424431f85b3061a1f1439287c10f3e018418190931ada4a3c87982e31dea072410e85b51a6a19946dc908d02b6071a6dcc5b5197a1a9c6a88e3c9adb4a3c6be4d39a31e43ec15c8061011a3e8402c8ff51d223c7c7a0810324c20eec7ed4d3781a2051c0488c6f05de02348c782cd0572327c13190910c7e21b46688d6d1a6d21b6177886c9a6f070437d8ce3012230cc8488c9f18de098c2588303023e26ec4df8d371a6a16d494782e31afa072487987b71dea378c6f686a11bbd34de84886530122070437d806109620c0c08f89bb137e1e1c34b8ef5251e26ec4df81c7208e05bc847408d81a202340a349f582b634da436d25924e11e1e84885b30dce1a2444590f283e7009400f80ce83a30bf425692c90bb61be2046d18f059a024404682b918ce31bc1758c1b0606047c84981c10b66424437d863f061a32443e087c30f8a1e7c3a9872503e6320491584910256022c06d8c891e5202940e881c903ae08742da8d35104a0eb20e8c2e3041618d40b840db8cda1174354408d859a463c127878705720bbc09781e1012207042d990910df618fc18687c10f861f1c3e2879f0f5e1d4c3d387510e4a49c44368c491a1a48ac68789f5196227e4131908d050a056c07f810300b202940e288731a6a16d410f821d0306074404680db23860372439c2630c7e19948a886a7053a420c2198789030647a408c486d859a463c15c809103e7047c25890910b660c0c94781f30916109c1d6486b8b4216c469847a98606047c8498db90db11e1e8c78059014a0b343d49091137e49c4668918f0606047c849809109620ae49478d7d21e64b148c782cd0572093c670909103821bec671863f0b66047c06886650dce1e1c43592ca8f0f463c16682ef0f52070437d8ce30572424431f85b324e23344619824f19c2327c13189bd137212c406887af1a72060c96780ff020607140df92cd10da21cc3d387510506023409580db01ba11ec1e7806903a23bca046c1e101160234105871d03921e1c03481670f1238e2967c63f193e098c1278ce105de0a143d3886d25991ea68c78d6d231e0b34619824f19c20ae464f82ef04c6070437d8ce30ed61c943d4876d0ea21d9c3d7879f137a26e425880d10b66424431f8285050603fc081810702b6334469c8183259a34d42da821d039207441058717011649ac39880db079e01ea966cce3023e199437392cb8d4e154c6a88cc69b7316846dc528fa51e122a964c4ad09e634c42f086f8a58f1a348b952c58bc234d2961c2eb060e4b06335924ea31f463c8684e438482063c17c8e42a57f102c31e5255881603f2920c2ff019a490285dd2552175463e290918ea56741ac8338d80a44b0b7c891522185ce0c320b8c1710cc5463e8c790d0a3870f3c77951b3893646ca8c7c2cd0122047c8e18b77121a2e1c5d282eb244a48848c75225859a0bdc1758b7501222ddc91283070f821f0c3a9927103821c1c959522585d624340488b77059a488617d830d0f861d4c93892a7172d470e166809105860ae417b91c3197e324c67282eb04c60c1c3e18753038216cc848870f0c7e093c846815b040e081404581c9244204aa8e1c11f0122470c8c78c1b18ce3244175866b060e1f043e190670ea6383c3708c8f08ee16ac1ee92810255463e17b82e7231e309c62d866b060e1f043e190670ea61b8493884930382424462492250e1d463e173830d0f821f0c3a9906705ce49c48c790e31afe4afc6584d7f84c635fa95fd1d11971470e36282f7012230cc6378c9f19c60bbc131866b1afe1d9c3d2886b24e233440e085b321221c3c31f824f05061a9c0ad854b040a07243de91c2a31f32f468786b3231d4af61a58396a577047c95cc4ab21b94ade20083b9089d4ad632c9090a5670bac17b86c50b664244870863f196234348468263252e056c034808b1a6d4236131908ca5631d4c93851c3a3861acc36f926919b14abe6888769861a1da493852ad841a4242955c2f703814aa61da916ea4b3041c92c52a7823e12bc245908b212216cc2028427254e0eb2912c5ad07ba4892953c0a1211d470e2da91c29aff1b1433580c6859b35fc16652a58b521b4a82ac66b20a94a8e69386b31a3134e614e86650cda34e294ed06b20ce49ec8e280a525391ca6394830ea4532db408b522188f61c6a8c0c31b244248a28bdd17b0619089e11383c723020f12950c49d1a394a762da823ea0ab098c24f87e31cea466c44180a503921ecc82a8234a31f474468d51378c621a4a166c2cd21a12db62d786570da5153617e854c8c8b1b6436b859f0b5e463a320c6410c8a135249fc1070c8e0a12166c2cd16da2f840488bc505de0c340488bc5127624fc06887c30ea649c45fb85a9023e44da8bac091178a0bbc18687c10f86419c3a9917524e22fda94bc30d0f82)) (q (ReplayFast.packedGroup 6 0xbcc96a9286a5e33f0c1b28fd29213241c23289088b3b13cc0eb859ca5df4b3c6e052d1892e4b8a6e0ce9725a23aba1b1ce871cfe0d8c740417382e6184e2d48d9a82e705cc6e08601095e184c1e252ed85e204a2975c48f25454ba617a86daa5cf0bac89cc30d22721f0a827d04f10394b9624b86e0a5c70bac878528785ea4b8a6e0c2bf02e64b842e585d10c12180c6e08f9f85ea172c2e89177074a3e7c943833e9b830bd4257811f22de0e5c1cc82d706961ec414886551b82122c014840ca5c7370436d52e182e644f296fc2f125bb125c87852dba37212f296ac15325a905ce25981470272047c96582f302e60ef42e585d1212637048bb4a6586fa40320b9c17325b629942d58d9aa5b7184c6cd52d9891e20c20b9d2cb05e605cc2d583dd22ee0e941d5865f008a0cfa96bc08b23d14b3e967901306ca408a96ac15704094b4e9678e9725a30d8c74f52cf86e20df480252cd8b22025a07ec40901f94b2e1ee8a64a58b144419f52a98cd619c466e52a7826e41b683685c2a5470bac87c5297883e1efc3e4528fa4262bea0b9c2bf02e5468e8d1846108ce2d2a8d1cb5108b22d620b9c3e302e612cc8d183be9437286c230846713dd286e50084591435348e691846108ce342a691cd2308b2345a943c0170032499617a92310db505ce932861b0c2a0d34031831d07c612cc0b94783892e0e820b9c147023e04e406680c305ea424c12a81730f06356c6c181d724620a423c1c2f521260e6417a80450f06082c0eb9230a507245c48588cb1dd22402932c2c107c649942d48624a4cf3d747cc81a71d0949961f1860d04df476c1d2426d84da09bc776526185ae0a426d2c5d51b49497e662846b19b93df622f84611ef93eb643889b29f0302740154f5385ae448a73dd01b20660dc4752477389321dcc09a4e799a621be2737cbcd215a2a720f8c495097106a60f88e6f035206b473c4e6f9cde06ac7a941f19f023abc0d38fac82e7047c179909303e205cc73d478385e601143c142dd85ba0b4c1485253823e11228f4c2eb0255450e8a18cdd08ce333a07ec26d01f9112622483b89ab7424c6ad82e2956f492c563846b156d3fb67f68ed703d23d720dcc4990371473624c9070a383470466a84651995470e5778af108d22be28e0c46b08ce330a8dcc865105146d609b91ada0d6077a8a1c46108b2335284ec073213944ce3fd84bc971f11842358b8ea24f12542204d81a0ce41ac0e9824305f23602882d271236a21c2846c3df07553ff61e2848b080646aa7bcd06321c53d6e181908c9e8712b47a186d30db243cc16785e10ded3b6610084ad1db2167c7a14ed98c8a48a416786f49afb21c46444d6da39a22126a0c7b12332450c1d4495b82ba3da2436c10724ca49c23d0c5551ffa3fdc887853722651b96323886c8d0318fc36b45198b76127c13186c5059a072c44087750f421b946b6821a844721647fb41c184c60b320bec74702fa14641d2417b804609c4111408d81a2051c04681a5224e070487d830302f63de40d28fa122263a446be81ab1fed05ee0e090fb068614fc181811f011a069489380911db21a046a082f71ef6256c0bd86b9051505ee0bd9105022d35f62898f5a82f713646be925f02f5449e04681a503820344893825ca31f008c00e80cea223422c888517587b20e92893d267028d441600c817a9ef716c432bc6570da93b660688147011a024476c80d1034a097c0e0834321f614fc6a082c5011a02440d286b905162db40bb4d41860635047bd4ed981a2051c0e082fd06861a0402c82ab038243ec068808d034a097c04892a90776441476c828aa20b16048dc8f5aa11b047c84991aca0d318e413b505584c6414a096c2ef02593c7e0ae8b86825b12440964dbd8226449a0e0d2ab012236f464981c1174a302c0ae80d1220a097c9414dbda55636f277ac1ab1f4138f617790549c7306a47534e378c7e21b26dec0911c6e36f46478bc505d20244068814701264a5c2908c1a9b7b070471b8dbd0122034412f8e3d24de02340a38e3902ba3da49418859238241a271ecc071c7a3bce5d0815d180d3b668cc91430e8e0eb26dece3705ce070418687c30ea61f0483380d104be49bc048808d028e0af46de8e3902ba38f604992829b7b36f465d865920e64a8a71cd1750a422ed271bc09118de070404880d1011a097c5f09253250d378e7628ec904fe3b626a8c26310d907060d281c082e30b9c6a881709bbf0b9c1424db98f82170a39ec4a70e7935b614d81349a670b9c1748bc4818f1b140634911880e122a3c3c54522210b360e582ed0e3509f63cd871b04fa07b2046c1c11a662e1c6b68ae305d62444486809116ee463c0468301059a0c343e087c320d61d4c9388b970fae179c2d990910f0e37ac32e865317364b244388b7c9adb14840464d3381a234cc0a34d5182fe34e6131830724860a72699c2cd231e02340e982411a6534de17b864f0dad256e17b909290e70bdc171408d81a2051c0468b8701222ddc177890d231e0b3418687c30ea649c45cb8303254d070616682f703820b3231ac3b50755023616682f70119066e28d8662811b0344046814682e30c343e28725211a066c353408da31e12c4181811f1a6e0bac04682cd012203444398c1b057207042d990910dfa1bec31f8c8f061a1f043e2879f0e4a) (q (ReplayFast.packedGroup 6 0x1d4c9389059083a25b208ec6fb1c0215dc4db811d1a7a0c6c938905912ee106c20c865b203115de22c811c883b107432d904a823b1bec2bb811d1fea4c7c18e831b11753dd624a92ea9e27123c87c4eb38df6359274dc2eb21ad34b605283c90371047669686fd023a108c36c411d8b22185c04b811c9bcf1bf46f349bf937e4aac8c04e11823e3e6a6f9c3030479370600389a69a5b0c742569330942712b42f483c293f71244323908893c30bdc78949bf87ea1372211c2cf1aed0c7e938902d084507c64df82eb03e20c6c18f830d0f861d4c0948491085627ea45dc0f1072520fe2d5883e911f405c35648518e1e02323fac2630cda414a1c8c31b0b66027c1d641f1a02227ec083800711762782013c007004e0c7418d84bb07920e4a013c9db25fe07c2010c665211500660a2839100420fdc00c831b004e0e9469683a689bb0c6c8fe439187220f8499943918722139426e85790fbb1c240fc44c1894a1bfc2634391863a0c6c01083e10721008600389a707b60c7425183c1014a13040038021004e0bac0a2814111be033c2f389eb093e41c23dcc7f50f8110fe21f8fd08e9312842274589863a0c7c97045059faa3d640f48ed2869321443a480b286231284263400786920c6c18e80070412141418845879f820d947e8431189ba0c6c18e8007041213941ae83108a0b186474d4209a59e0dbc1c2837b200d001e1a480070b0e186428282088b0f0c6c18e8e9a8a6312a42454505863a0c6c7ba84b786c20db474c44158cb2495a1a4d32f1c21082618e831b1b81001e1ae84e5063a0c6c00392fd25a646fc75740078412001c219925d06ba139426e831d06364b4c75783118af21b0474d4007a5fa37cc7589257266a27cc08e900b082a0824509848d142e223c26e84e506ba0c6c18e92d31d5e15e42828e1107923a7c6a48311144e125c35c84b71d66207441185310c5a1fb439380070b12161c2fa4007a3c220443ee87b9000e0d2299ad2fd06360c749698eaf09ba13941ae8579063a0c7c2539334a4bb495c92e53358d72113297ec4dd09ca0d7418e900b06c20de47508579058615f292ed2fd1426116c4fd51bf81ea3a6a845c31d063e46fa805c31b1cfe0d7426e84e506363a5c18e8e9306da3a640e2857c9c0312b47004f759d2638ce1bc8ea09c230c7418d8e111d2e3a7c1af8ea49c230c7418d9335063a0c6c8068365203537ce18e831b1eea351a260c4a324b908266f9831d0636130410483c9098a38cc1b08e1089830c7418d831f2116402c260848a9be70c7418d831f1be60f2480584c30412122a997d32f063a0c6c99b8e9306ce3a5299bc37306c23a7299ac37706d64012997c37b265d498e0a781510e3522ee4be88ba9c6738542628e32a0230c6c18f842a9c030c7418f926292fb0c7418d897c8aef0c7418d8577072937ce6f984c51c0137ce18d90111be6422a4bec3e5072522ee45d809112f9422e261908aa6670c6c18e8392940b27cc2308a04a66317541df4e0186363804260908aa65f0c7418d838106de400a21fcff3087e3cea896c35d0a1a14e435c857880eb034c03a4363a25a0d8a5d0cba1174634942ab8cfa97434cbc5d0855317214cbe2aa855919f14cb62a288248fa3011c3e882a6a657024453353298d8215ea8b5c60f0af906360a6862d053613543ca818c93430afc3a34787863a1e1a4cec37d22d5157e4d089950cd226722a1c5370a86071a294c5290abd165e2f7858503d2165a992c467091a13fa88cc5bb0f21435e24c90f09cf30be473c503985ea446274dce9b264a3a8a810d0d7204240941b59038a0430dbc1c09020a1af3ad475683671d45402e86b902120160dcc8125325a0160dec8124e9b9d363ad41b290149d370d841b78e9aa1af435c80a835f2071435e1a083672649211686b8844a50b00cc942532783ee1ec2992d01106c24082991c52d0e254c868848348a63f430412e531d88b213ba779cef3191d4c6e73f83611d014c662508f4ca62f121426350d7a1ae0caa98ac0f101da0ea2989c65b25d14c462fc872710454c3e2d49306a61b12c408f8f4321f60d0c2d7859f0bc24442914c6fb25360d0c2cf9228a61716a437e86d29db31bec76c5133a2661f22984c3010de54c1e383929aa60b178425683be8ad315a41c8530385ce3de2980c59f0b1d4bc68dc8ebca57f16bc32e86da8f7b1b140e587bd21a54a1e24a846109714a0e1778128a43b4a1c1e1512da5e20df41b88fbc888b12742224f7b85ee3dea827c6af225924c60ed8930807300f401c4f9f84ea4afa6f5c5df1bd51fd624f921c8c27126c3fa40e789c6039a2e5c497209e12e21bace9706ea3aba0cfc2f1025505ce0b983eb0c261804301860b1b36067c98083bb072e3e7a0cfc6130c021bf46cd85d9057e0ad4828860b0b961744301817307d604fc7cf83a5072e067c1a587b124ca0a2c9415301813e03ca97fd2fd13b611644ea52fd88be11944f9461382e6184c97dc61501da06226c7cbe7245e2f32309c1730c260fac2d483a503120274312851101c6363c19f51ada35a49ea97cd06721c54bde74181a71f2d4bd624b8499092a2d6a979c0ab12310e8624c83a0a5c3129c227401b8036004405152879b6a0d6a7d4c1ad034e3ea20b9c17321d107760ee858e82e74b8430581730c0217442e584af023e) (ReplayFast.packedGroup 6 0x69497f80d1002e0094051854b11b610cc4978921132e024c76e8ed71ca63b1476384c522aa0e0476a492f861e1f0c3e287530e4a24cc4978401132224ec250907308a218fc33286a6932305540a980931ca63b247678ec51d8e00cc14d80f703fe1a9a497c4df09e2054c331892f12de024c6f14933a4e2149448f48db81a2005c01280a309ce13c434b8991061e236c3e087c30f8a41ac3a98725261a24cc29289eea61b19b443886ab08ba27dc0a088e0932324844c880931dae3b6c21e8ec691b7055418787c10f8a41ac39288db1266024c7678edb05363b1a46dc66d10e21a9c355863f08c6236c42789dc91b705043e988daa5ff0ae406892cf25fe4c0618787c30ea6489a97fc921123e0c3c131848f0f921b943fd892f250e474449952fd89521a4a43ac6ab105621d2927d24f10dd4bde4c1864714114b4e17681cb23353e767b28f9d034e3a32967c017003e0094051806aa59316cc17b92d4a50b128c38652658282224a92ec39d073e07f292bc4a303cd1c3638681e69f5b0fb4263483f802e009495580a290730fcc2d483aa8a533eb44c442458cb241ca0c5c245107d000627e8529031620e400091baa4671c3c36c52318d6a15ea914c2f9047d46fe04988faa357024c4a251818b321b64169858e9dcf26fc773516b8d124222899cad515ae19ac550513181222aea88ac4b71d2539362538e4ca107044c33690829b5311746d447d3865a1f4a426d2751099443638181f883b7076c9805107892a402a879c40908a1439e344868309e5435683c90e2a11f1264426508b812607bc91345c5a57e047c257848b08060f141e085c500ea109c36d45c5878a0f0403a83a486930d242e24dfd85d637f2844c4a90de1219e1f08866a0970f84260503f894a1bd480886f6863f1244083831e933b17842ed84f28c0f00cc0d380510c0e465a420c90b126605744b944fb89f601440d5899d108214a280cc66120e5405617b8d371ef61b642d084f2a02314fc36c858b12a93b9629b8ee480eb162c2a084f2809b01340178074a017123425c5007893e3ff6835906724f61b8c7c0c0a51e8716d432646af8c621abc34b4f31895a176c1e24ed98a1a45aa73cc6c10c321602003c007245137c60038e789b83001c986459d800e16726ccc00724c9360e0038d829ab7001c6ad4d89800e3b626c0c0071ff935e60038f4290d7001c4354d61800e4b220e8c00703a1191600386448477001c11d4d43800e46aa2eec0070bb934c60038d98948b001c81f4a1f800e35e2424c007109106ee00381ba942f001c84749eb800e441a062c0070189209e003882693cf001c6f840c1800e03024edc0071a8527560038d60937f001c6984117800e045a41ac0071069039e00380e6935f001c9194995800e48c20eac00703a925f600390f292ab001c79844f3800e13ca015c007005524de18a932291f312a433f86f091bf1e8c6c448bb849608e245ac3b307491626029836f226113ae028928489bb44341844415859a1f0a1c8d3210efd0c7626b869086370bac2478da083e30f44878411d8d72160201dc00701323e02013c3a303361b6a010c007007601aa00cc3e50731001e20a801903e200842478919014a29140034021803207c4003811d0b1240444d74007803207c4013831b0042001c4f3846720222752010c3910042105426e8e75014a0c7220ac31b200e10521c8c31b200e0e4420ac00711bd0e4626e84151cea0294275831d0636009c00c81f108be11844f3431d89ba00640f8900711761b8444387fb07220c7425e83c9078513ae26e801903e20c6c01389db143e11ac4f58782882b009c18d897d003207c420a89db143e11ac27588b5079a4b6a275c415003207c418d89db004e287c23589eb1232029427589bf142d13ae18d841513b600640f88027143e11ac4be84dd200e22ec4f584b910521f2c40e906709d60a4c2e190d311f224da20ac4dd0cd20c6c013800713cd0c6e803801926660f940a34027803207c44be900711760c6c0138767103a123c175812b0976022c1e483a6804f00640f8897d091e0c7426e906725ca199422990071176105401348f992aa36044ca44dd92fa00640f8848f05d6137480388f9003207c44be831d06360e4c1e490d692fb402c4be8dc0a01700640a39007823e44527cdc3d125b53a6e1e891329c231c1c6cf4e01891e46e427f4d3d87a212f2522c391063a4352513c48f2231281624b90d293e70f4488c49bf87220c744df49eb8032123c0f849bf87d60f0a4dbc551034e06b47d949af940a119c22c8a1e934f11848564977817e08e22afc1e91fc113ae275855f148a19c450f4609a5ee000a26ec00713d50e461c884dd0c1226fa4b6c0e901c601aa496d311097913ae2af866b0cda289a272c2f521cd0e462da84eb09ca001c00c81f107220f2449685e912da0f944f5848f0f2125b600c8d68925b00644968e11028d24b61ef83909177125c24c88f8872313ac2728391117638442f443918b6a0064003933311be25b43e089a70b8624b41c8814692db419c835801903e2001c18e831b093204dc8e280a5078212b41c989ea91770c7425780cd078115de1738d72883b123c74d411d882a123c700811d13e626bc24a8027a372009a08ec415091e1bec0038e01063604744ed92ff134e12540139015103e)))) (q (q (ReplayFast.packedGroup 6 0x3932484c8f1095e03440ca926f091645c438f84e7003e00a4278840d21ee0d6c1e0875d0a5308b4294471f91e203440ca926f22e21c7c4dd892513860f4448489cf092e488a484c925032a26ec06884df002e223c367921f132647442908093134626cc12d845f1dad1c7e068917111e20654937893b1212424c17282f50d9a255c37d830d0f861f243a987fb12820f4425e871f122a148412d49159bc60b1238fc4e709be05540a9871f14360ae4427825f0af60a2c5c7891492af06548b8870f01a223c44ab92410586097a4a0d2271281255e0689171032a49bc484909305ca0c343e487fb0d9e24ec27384df02aa005c0a9825b1bc6487c4c983ab23a215f41e4828b097a241c22f890a921324ec8b888f1032a0bfc09d81390606034412d8de309da139c2f4926f09be055400f8153078a0f1c24583d90a3a0d6c2be8e4924e60a2c484493ba2e223c40ca893b059e0bfc181920f1452255a49dc1950122247c49d80d122e223c493784df002e424c3678093243e264c8e889dd141e267c3878a35057a45ec4cb499f81a2065429086fb04b628bc2318ed6930725e44fb894d892223d60838dfc91e3065486848db891e4b72466c401242d14a60aa815311b6444c0f9d1bf1db906560fc81410986131437f870b0fba034427384f103e6270c4e489cf11ae253446687e31cea221c052877b032a1a4c29491731b7e26ac1a589a3079e11a481b419589be05540ab815902a60be41588235032a0ae412f890305ee369c17148cd82aa0564332866b265e26220f9c6ff02821c2c06884ed09ce23342f481f30c99233637f814109861c2c3ee84e709be005c27888cd11ea21bc17587c10f8641ac3a988f10d26267c4388a2322e6114c504834b09220cfc8aa812a91e30be427384df02aa13c40ac815305621a4415a82b9130615ec48b92711b4e474450448cd82821f74175830d0f821f0c8338753119a1994991900711e14c8e8339323200e05540ac88d5265f0be415848cd8fc61b8423b812b24262332991c66b0fc61b8423b8dab20be233604588cd264316cc0fe5061a0c2383a98fc55310e948a60aa8157245128a627684e7041e17a426f84f10e1226ec5148a35012216ec4bc82e7061a1f043e390670e4e38fc507931f0bf2164435e86daa63f0f241e78db113b941ee052907aa62316cc105494d929a22844e188d71af6273a97fd08f015635d2377c0f109da139c11580e9027e090c37782fd25fe0514387530da0f2434a97fc243027e13b4273822b01d20af437752fd88b21dca377c3050dde0f126b6cd6d23894b3e34882b0a4bb117c2774f7588c23dd28fbc3030cfe3ca48f3d0b11a69455604590caa1fb12446fe4f4b894245ca76dc145112d3b16248905e92df1284386496187fe0c7a4a2c7c10f8601a43a981e3033d24ce04581fc91a31294468492f894a47da470c7c120d6419c4b048d18e0a079a41cc45921f11ba641c86e9058625144e482e9027e2382447c11f12651ba615c892f0dd2223c41c88d109ce454415f896e9b53044c6d4496f85d605540a98145038e152c4b788eb11aa2394230866d10e925be4eb8a0f12de265a4ebc2eb1d9d25be33681130fea3d2c2308978925f1a6c41c892f11a1258693d91e7238924be26f8155003e13c40a982b9057e198c0e38401085624bc48d918312c21c6425391d112da4852497c4e709e23d3497e84528dd3223c34d883911a2137c0aa84f102a6235c15c82bf028a26244b28663038e26ec3fa848f1366100421586e9125e12a47a68961a306474416a8d9e925f262434d84e709e243f44e746e99376262434d84e709be1ba44d1857908d61bf449746e989ce055427881530aea246c38786e908a5223e09f8839857e378c44d88a111a218fc27384df02aa005c2788153004a028c15c82c3113e198c46081c7107215e40b891dd0cda25ba41cc54b0aea229441c88b708d6223c18748d19bc623444b0813f028222da4b0c2bf12c23b144688de3057204fc247889b113e098c18786e50f9222ac3fd842d250e25be20088b08e3f0bec0aa81590e3d258646882c31bc604fc46048d19d8a0b0c6f182b9057e247c46888c111c323c40a28ecf145d2346763891f028e2384468897912c212641858d6b0f92044c3fd89d7202e25ba470c8e111aa265c247830b0f861f243a987fb24e24a1c4eb898c91c3098c76d88eb0dca123c470830b085a1f2420087fb250e239276dc2630fea3b6a80bc46720153b6e37289d713ee3b3e24c848f061636ac3e087c9011641ac3fd8137097602941e480f293af10b42008a0f0932123c18587c90ff6213c25c846b13ad3b1e0a2889b113e224c13187f50dca22c483988aa9d8b0b0c6f189c9114204fc46b82b9057e26244b282630fea1b944d990731355247e17382e9123d378e16188db857e236a4cdce4d081926463549017061d24ce1819092925f48bc4e748db8572034496788db139224944b2898904c61b944d5892f028e26ec913848f0ece1d4c833881f22b2273c2588059256e4a1c4d9492f931225944e484e709e2050446b87f5136612842008921a2e610ac349925d0981236e0688017004a028c15c92cf09ce055427888db128a266c4bf91ab0b863b3c7628ec70f860a6c08387531db628049138697080228bc250848a91b705540a982b9038e) (q (ReplayFast.packedGroup 6 0xae415f842d08a214a419f8a1b06ba387c7158e2f1b92368c6db8d9104fe1a7414d800084b304ec84686cf04b2064412884e709be05540ab84f102b2095c47d80bf0e460ba448b830d0f8218444ed929d023e232a308c191027602fc391891704b223ec174830d0f82419c1ef84ed09ce08ac17f82f90fa6283c4808ee91215096604f888e840703dc01b8560832304ec078813b01d209441018611034a04ec27684e702aa007c0a9861f04ae1c8c12c822b05f20f0c0a2870f0c5a0bac18687c10f861f2483387530ff60e9c507921d064e43dc0d482c10dde1e144fb819114111e16938931d12f11bbe4f7927112e518b63918893139d096612882030276184412c90930d9e423230fc2030276094412c815702b21bbc4394259834a05540a989151b4d080e09d80ed111e0694128813b01a2139c26f815502a615442bd857d0d360d7430f87851eaa1ae435f8f911f1e09643168533106603b407482571eda3b3477d820f064e020c1018f708f0b187c2738251034a137c0a981550aa215ec272869b0afa04ec0d386b90d7e3eec7dc82590c5a20cc0748fa31c9a0c9c42084391f49187e2738251034a137c0a981550aa215ec272813b0afa0f9473886b91d82096407680e9074e3934193884108723a8a128c2510c2303b409d425184a204ec44d908c84b305540a98faf1f0a069c75a42518276094412988fb12060ba409886110276094c44f82592146240212cc13b04a6184430f8259122e12bc12588fd04a223ec0e5890305d2227c8d882968c3f1844257889f0c3d184609d92fb0276094c4658903049623f412888fb113e0fac0aa815301da170c3e0906b20ce22846d2891724f602bc10b8e7d1eaa3eac76881e90f0a3edc3088fb2914347146d28916913f03a409d489b82aa054c30a86110aa326dc2a88f5503563e22449c89311ae48a46da89891dd226ca449c15502ae0bfc85f47d38c9a48a46da88eb11aa239433892e48e4705540ab8301219d185e2598d68832b16d489e41918d6611644c6413b827206444508195118204ec17d83030282227c46388b720f2456209dc139027606944a0813911420654175889311820c1c3e090670c2e42044634617832206540a3813911420bac46083070f8e1c9c16786ff09821b641e485910c2e22f443385fd0aa622920cac2c30275064609d82c30322055c0ac819524de35a4439825a832b04e446088a1032222f418787c50e4a1f0c3a9813b034a139c26f84f1032a424c08f8489090e224c15c82bf12823b1c44d87f50cc6248445841958272005c01282f705ea028c44d92711156226c0d281410572250493287d31d8e1fd4452863f1162154c35384a10e45064609d819522e104ee0c881391142005c01290f30276028c8b8413b827204ec7fd808b063622da879c1391182228444b84e709be05540a9825f04ba15ec17b8da721260c3c17f82f906021f04449889f2406231a0c8c1391142055c0ac81910fba097c12e926f028e0bfc439419182720bac160889b060e1f0c3a99271261e22aa065c191019608e2876c0f700aa1c422b0c05501061582837c27123b107fe07b81fe8ab714dc2ad503f890a4772361c6590e0e4c1c2d285990dae1b0c1688565224613ca7dac40309151ed6287850d0da50a3e14791de8b2f00d41bd87b48513140c0b382890b2d3df61758e49891e45026f1c4a9258d377e17381309b7f16d45074dbda1da170a2afc55f1da934e61738d38846f0be411b4d61892e3ed24fdc10713f512de1b784b6911f0bdc44749d58dfa4602445c4ab21e50b6616c89d48b47168c445427d85da09f22d3c14d0b4d0a5e3628296971f10cc7be417b824205ea11dc4a7256d08de11b823a8b3b21242ce426d85be09b251dc2e72489089e1128226946b0bf46b049e789ce279a3d4c2f70f5127ae17e89ea81cf13c40734019865a0062517c3df23a245e4091812106ae00ec0158a2986760e9a511c4a91dd6076c8734a0f87be36d24e1c4a921ce1bd24d5c2730c79267e25391fa82d71bec0b549978fae179c0ed89be92af1bfc81f48f185ee23c24a0c8970572227a470c8e1061524ee1318dbc922b139c26f93289213098c6ef48f18b564b52447c15702a64c4241fc2eb0932107418680d520dd1b4624792d0849f0bac0f9c1072271062e17b818a832b005c01280a3049e4b2209dc15702a60bdc2d5820a8273065406881f305ee04e49379092827307cc17b815702a64c4447881390da204ec44781f3121220fc35ec6bd212120fe068883e92130654068870f107d223e0f982f701a2055c0a985ab04164b5430f883e8e3f0b9c0f846d183e60bdc44788f08a5325e44758997145e1fd450741f381a2005c01280a303e5109e0aa8153222507ce06884e709be05540a988f10e3e45c421383a707b2148412d81f2884f23c425780d1032a49bc245871f09be005c294839d21b2109c36945298e3e03440ca926f11e20eac36886d7059e45c4257848b09ce137c0aa801f005213c40a985291212245420690f706b60f043ae822d03e7378c2be828b03e5245627684e709be005c11e91d10a420cfc2f48db08da312bc24584df002e055c01484f102b21b4487582e3081a0cfc09c8e4c921306540468a3b07a246ac76f4529832a1c7c8b880d124de137c00b869b1212474419f8db10a52) (ReplayFast.packedGroup 6 0x20ae415848291570d2c8124703894a1c0c263480786320c540898443100e1df443844cb8cda044c2654853856a259a402c853100a438a452c2fd09e5228618082d105a60ac4373823e854312b4150489f848613b209ec0c10279226e29d83c2912f1b140e582e909b91eee18b83190f7521ae24f886a91273ff43e04891893e11741ff866921c639d444180a5215611041a0888f87b6446a446c70b0dfe22344358d14911b130c175870b0dfe05144358adb109a318418587c120d604dc052864d078203ae2ef85e500f2213c218842d10f20ce420180ea90d70bac7fe813090a711e423b86690881212632c8429074a100c420c59f00a120d62fd8853238920ce67a84651a11209e031884a807f017c1b0918b232600fa412d1d1067d1fc6307909a8fa7125c24c8b528f0f12f425d849709322d9c2338b528f0b0f6c1e04723a26231e2377c2d721291ba625183db077d1b0e1e892228c8b14e435a857880030004361462d8002270a30fc0011445187600089968c23000451745c580021712304c0011dcd01d600080748bbb00044ce459d8002439a294c001202113fe000901489e700044ab403b800200ea278c0012659001e000800689db00046f844eb80023702273c0010b39137e0008d98896b00048884427800236221ebc0011b010ef60008d78876f00043c3427f800221aa12cc0011469074600081d084a30004322424d8002350a121c0010bb908ae0008d3083ff000452241bb8002287a0c8c0011091056600081ba82af000450b4155800227aa062c0010189054e0008826818300040604149800226fa08bc001022d04ee0008834827300044d740f18002265203ec001104901e6000897c80bb00044aa4051800213ca015c001005500be000858b0a7e0ef48884025808e0a3a00bc571067d000602881530002055c2738079034a01f407880ef20ca005c012802f014645c448a402f89ce137c02882c100f20694078857f028a054c0aa800100fa245430c860901a20d740ab80ef20ca17ac276814909e204e44dd8891145a0bc418487c307ae21ec3a987f1005e27dc8f481290116023c04a810107521c5c8ed805c8273014403e8079034a03c40b9891481e301e4000815502a60a2a028c07d00f20694000815502a6014448a828a80a300040a9807901e201f44b288f1124a057478a81551e9e1c1c0d289c90272223427384df029213c41458e6b01de180c2bf805100623d847b1835d00ee161429787390c8204ec7b240f180fa01e40d2815302aa000414589150e1601f418787c30ea61f0483380f102a605540008079034a0a2c48a86190c121b0416284e701de23c437e891f03223e740ac8983096a07fc972869f12fe49b450041ffa5ee29020acc4e702aa13c40ac842d0db6100416792ce832301f403c81a502a60554000828b122a139c26f86c10afe03bc278813b90f6198a078c079000205540a9926680fb01e40008426807b106c01e81fe80f3000403c92c90dd101e603c8139027e225a03cc903119601e44868139112e00044eb407982723b6a036c2f50cc500be247849113ed00a60e5915a803f0b6c24386f6800304ec07880ed074e04ec07680f10756094409d80f101d200bc123824d00f203b4000819101a2055401484f102a6007c7d58edf1c3a000c7868ead09d60144036814501061cbc82082a9076e02c4245807d1c9a43dc206407d934610744ee401f827600bc26f825101e203a4123824d00f203b4000819109ce005c00f807d067e08ac1ad8d5523a101f612680d102aa00a42788e4d21ee0e2c206807d048639f472c8e5d0916020c1db85071d7d093627684e714260f0203ec02909e2393420680d109da139c26f8243028a122c25684af0bd201f416783050dae0acc15d866280fb055484982f505720b0c03e85290e5e286c3c58faf1e22411430e90488487393427684e705b6121c16a83c50dae17a437a82b922a108ae09d802f049a137c27682510b2201e412380e901e2000406884e7002e007c4a8892913460cfc90e81cb05d20c3487f85b50bd21f043e1896b095a1e7c3cd83c1043649341ad822b1a5e474203cc13b005e091c07480ed01e2000412884ed09ce137c00b801f06ba01e419f921d211a17a425683c106b6474416d8e1d1aaa1bd41c1912d1c8101e609d80ed01e20e9a017c19104a204ec07480ed01e200040a982431ce2054c06881551eaa000c77d8ecd0106141c7c68051005e370c489802909e2051448683cb120e01e472690f70e5e1034864848b076e3dc2121c24304a20004955825684870644000813b0486430447d8903122e0ba418687c104fe0964486427f8286401c465425983220944489813b1206090c47d82e90002430448b830d0f861f243fd87530f82419c36280e901da03c4247849725ba416427f89450dc60f2c13d85b5120e23fc50790f709ca286a000c13b01da0002115c30d09d61ccc3f983d32272123c13d8944800304ec1ef819104a242341d382591206091c000825902760644481825101d2139c276822b0276091c1ef861084b304ec1ef825109da139c12c824704fe08ac44f8611878a193425684af0e1e0aec182427f82760964123908d07be0e9c0c88251000303a43679093090e122408f86cb09da139c26f8155002e054c8bc83c50bd21e6437f86fb2306))) (q (ReplayFast.packedGroup 6 0x14e4804902f204e17b42f8902b073a407a16dc02f0cba19844bd86530bba18f416d8a2a8c7b12b401782d714221bf48f786f102aa23b4332898885b700bc25689bd0cc225ec32e86530bba0bac16b8a1106121f043e287af0e4a0b6c37c86650d521a9c231854b0aaa277c487863d0572266231ec02f0cba194c2ee84ad0cc225ec16d86f90d360b5c508829321061a5c4768545023e43ac1ca42db805e0b5c508830305fa23b4841899885af00bc25489bf13ae1bec37e8a31145626f431e8eeb0df215344ac82d7059e0b6c4cc892905d60c243e387970f861c540178313063212444e7897b012222e44d7841f0c7e0a4415f815b121e15540c081b0935f00bc23489df07ca36c231ec02f0c7a18fc4f5865d0cbe26ba4f5c63d0bba18fc01786530caa26be4fc897b092225164d787fd0ee249c231ec5b5005e275c4de82eb0df628c44df89eb13ee177420389ef0c7a25ec1398999139e27e44a2830693ef27ac2d786da93df101c6af49458f8e1c9c01789d70dfa28ac37d8a31137e1b6c2c88401005e25142fb49eb805e26f416a82f505ee25ec49e85c313bb1f0c3a992711251276e09f88b893af26fc25486f5059e1b5c01789d713f226fc77c8999211218fc6a8822b12f5275e4df84a90dea0b6c86e401f803e122a4dfc02f0d1a266433f8a31134627e44df89cf12f60bd44b949cf89220bbc1318647020e427c4d749c984c61b924dfc02f137a19fc51889a313f21a2433289bf0b3a00bc18787c30ea649c44bd89c38b5e137a4dfc02f13aa28ac18787c30ea649c44bd82f5137e18fc2cf86da937f00bc3e287250d4e155415f890e8b9317244ea49bb8b42415a4dbc079215126ce19d8156935f0c4c18c81070849268e254891e933b0d2c1ec8f7e8c6b18d48da48f186320c5c36288f0932f126c8e949959aca26624c6c3f121ed262682a899893070f6491c497fa3ce01624bec8e308ca23724bcc6e30b6a36c24bac4a90812113a4b9c6e70a5125964b288e292db272c23389ac92d70d5c9704569865a4afc1ec8849069a15a24b2c46711e5257e51284591415255e4ab8a1d08ce27c24abc46108b2280a45bc319062e398c45b495591ce11644714951936a11644d6494f839641d2210c3130632123421049458aa6452c4ef49418b9e45aa494d1d113f1249618c831709324632490c6fb13a11f9e25e87e71041245e05f8610922b16d405f8a0e920f0c0c79448fd91ee459c47748d1892a1234401482b85d243e2401c319062e12e487c881d05921fb2400c63f21211df68f88152899f0c6418a9127215e441a221c30b139500be41584cf105620044e8877d136a00bc4d2844308c6241a221c82b028a228c3be89b5093a20044e884a5005e269418c831511a227141e788030882110c33281130fae262c4a782fd0cea02ac37c84c51e160eec80d4803905600bc4d2880113a223444e283cf10061fa447e8907a21a272a402c6ff21812006400882b0fba272a400c90710020c54415802f134a118c40246a58aa61a92483c77d105626d2400c77d105600bc4d289b508c61b1418c8315062e126c334880091fb0c4c18a87eb8aa60e1a3bec82b0efa23ec4e8477d90561b142508319062e247c4d681410922236424f87eb0906221c3be88cfa38a3e0493d48c18bf617f42da85911ea21b62415c02f1056050446e886f0f820f6c80384c113d120ae0fc8915119e131448a88c1028223f434d802f06260c544718469120e23bc2a983cf10552306251891511fa247c37f814111ce230447b468b8d1647fa48ac9150e16495c48ac3db122a245a48fd1d10802048c090891f06ae3d3248fd15f0055245e260886b147d245647e8553122a21bc1e787c70ea21c9c2fe85fb0b2216d40fe907b0c9924561ed82eb028a13044648913a00e04c2486c6612121242e8e88611017625b2483c3f30b521c2c8b883a50da6240e022907e916f22dc21e87e292031c2c0f348ff8e124aaa47ec1410fba23cc47d886b148523ee1ed84c09183118c46048f1893e1fb2475c63f252d239628d86d291af28944ba8ec3143923562a990991c1d233e0a081451129232e16d82d509e520ae819901b230640323ddc319062e20aa017c14507c200bc0a08895098223dc43387bb05d600bc38488f3061a1f043e190670ea6438c473921b11c61244292812b119e022c2d983aa918f22741d2431f8c8e0c7a460c319062a126c33491a921c522f62da80cd22f9227636584308f7700bc267c14111b100be1f087bb005e13044e8402fa0961eec1f084a3099e2244512834b05d621bc90b90710f86122443b84770ea61ba4017883a912312748da44cf8f76051446480ab12be029443387091486128c1f08319062e0bac43787c10f861d4c72684cf0c9a28941a685df093a2234505849108ba1fb409580d51c2d2236196923900f216bc61480748f771eec446814511451eee44683e110ce1c2424f86c5028a230c45888b32606438c44e88811b661eec24888ac911b0f84433870b0e12127c45888bd142a271451e8891111922f643383e11162128c384849f0d8a35ec43589b5129e272c33490e31cea220405287bb09220f0432689ad069a177c03c884e916f0c6418b84830efa04d2458c49f23d6029409b877b110e44041f08db08c6b0294726402fa3d2022c31a84f9005d) (q (ReplayFast.packedGroup 6 0x259a006c2d7091e003401782c905d60944492402f85ae12642478009005e04bc006823d04a2110c8dc84bb0792051c76780e923d5110e221863d05ae27a44e986fb08ce2792221c63d05ae11942358a0b0df6280a128c63d05ae24844b6423d85ae123c24c800d047a1bec12888d1001a0b5c24c848f047a1bf437d892506260c542108803138a259c15f8e091bee24148c185551c41094616b848f0eb108f616b848f0c7a200c4e8400d85ae123c0068e351249003616b8499091e003418b831909061f2c43782d70c7a2744213896c801b0c54709800905ae003411e8a0308ca0d2c4f2423d862a384c16b846b08ce0d2c4e941ab8c7a0b5c3dd8a42801b0c54709863d05ae003418a8e13047a23e4167854104a100365058465069627a2004c00d00120b5c4ab84270c7a257c16b40098356002422182eb1395110e00481ab05ae123c266808b02561d4c3e18442899b00240d582d7001a287422f89e50932134441484cc89a300240d587cb0885133616b848f1171002616b84990c7a123c18c83170012120c3e5816b10de27420b5c6590df605ac94d82cf086210b428b84850dea1bdc2c58116801300340d582d709a2117c32c812f0c7a001442789e8800b1964207802f09a6002400284cd0df6393c0a3864901a2217c39c80771aad134632c863d0626289437d816b2536380c16882cf0a2e3bc40ac400d83560b5c31e848f124a214c006840f05ae123c49282c9093212e440e87ff035618f4269831909a2133418a8807224e19cc430885b0c92192c3acd0f91395192e32c8e2c801b0b5c24789250592126425c881f0ea604a438a881d0ffe06ac31e84d30632134418a88ed100e449c33988610eb2216c00692711416280c759898e801b0b5c24784d3062600340028319099a0424325841e91db18f4429ca25143a1bec71a41ab85ae1264247869b0356255c42988031369214e16b848f0932201c42988d1900626b2429c2d711a2243c429898a83570b5c24c848f035626d4175830b1b56200c3e4808b08d61fec4ec88b989760f2487b41ab85ae12642478461100e249416481ab21f2262a0d5c2d708c2123c49282c9250e20a43e588b9062a0c6440e87ff224e208439288230fd20c2c15a866505ae0c4c18a82b9120a23b40d589a50ab20e1c35683cb0c7e4c2c4e241ab86260c546e58e091bee35240d381ab0716471c6dd48ed862a38243eb9204917318f445bc30b13a1228e8e2927b10ff16d443f463d85ae0c6418b92370f8618f443782d7092e123c18c8317246e207c25d83c90d8a46343ba888111b2471445b927b0b6a26d443fc0a51b6918f609f82d7092e123c18c8317246e207c25d83c90d8a463431e8771110221fc45183d1079a489c4e289a5124e16b443d897912a121fe16b8319062e48dc43f47f985ae125424b8a248f77119c505476b85ae123c31f80f1128a260239ec0790da518f616b848f06320c5c36284970905108616b9271020e1dac3fc8420877b022c2c8908c85b70f7c1e242d7805e26f417582d7146e1eec51883bd092227e418687c120ce18f4476873d14221acc16d473d88021cf231ec02f0c7a00bc3dd8a31077a12444fc930f145626f432c9091127a22e416b8a37233a434a1dec02f137a0ef445cc02f05ae28dc24f849b11da284409f8959117106ee08f8b6d07ba45c42d4848b074a101c2048045032206ea4acc02f137a02444bd811f05d6277418647bb805e0b5c51b89bd0d361eec23b849f11da04fc45c885111e336ac450c08b22e11eee01789bd05ae28dc3dd886f0f82419c47886e121c612443328a1124ee27e23ddc02f137a077c01788ed05ae28dc3628319062e419c3f686e121c612443328a1124e627e21dec2eb05ae28dc36287ba85b70af44cc42d7805e0b6c4fc82d714220ef44768427146211746d489991142243e18c831e877b00bc1de842714610ef601782db13f20b5c508831908ba04fc45c8091063e25ea16dc02f05b628c44de86fb1d8625ec16b8a11077a23b42bb8994877b00bc16d800714610b6e01782db0c7e26f417583bd11da04fc02c88b9014a14844ac830b0f821f1c98590910f3e1d44515893d0396024c6e643bd805e26f416b8a11077a1bc44cc43bd805e0ef4450c2b512f50ef616d863f005e0ef44de82d714221274177930b14560c2c3e0906b026e02943e387970f3e424449e898912b2187448788a1257d262601782d71422127409b80a5095a0bf46b881cb11720f7c1e28f310b6a1b9c10d817f05620b4413992bf04b10ef61de85af02a9243e017817f031e243c2aa815d036118f6290895885b700bc16d930b145618f44bd89bd13120ad44cc4989805e0b5c50886f111da00bc04889da8de30bac6b9463d805e12b44de82db05d60b5c508863d06121f043e287af0e4a1bc44cc866d21061aa44768463023e016421889df066a1df2378c02f095a26f416d82d714220c4c18a86f111da047c85183bb0efa0cec80446f185d60c243e28725005e12746b586f1087a262435646f1805e26ba31ec02f095a26f416d82eb0de218f417e86f90cca0c2c3e28725135f1a9c4c4c5550572243a494c3b300b11bc601784ad05ae284437889990cda098c82988ed023e3ed2378c2fd0d0a1be231ec02f0d360b5c5088313062a2664336826320a623b469a86970a8a) (ReplayFast.packedGroup 6 0x367c2d482f51526377c83386e10cca4b9c87c81071582000443d8215159d080e1e4906721a62a1406683c50b6a1b8a07cc20301f2094424c8acb05af1bfc955425181f22ab412886fb0dfe1bf45678acb159a123c1758203083a0b2687c83c90796119c16b8ab884a34aac101421588d62ae2101c0f9040612641284203955a29dc1018acd01f2109c567821504a323ec56542158b861f243fd87c30ea6123c20e9017033e0f241e582151581080e07c86fd0846459c07ccad104062a1407c8acd239222243e5886f15590856045831681f3001455680f91ff62b2c1018a8515a2127c457848f05d64b9c18687c10f8641ac8338753241249ec371812b01ee02bc0568215006e0a6412840f995a2080c542849f0d8a29dc0e58aad05d2170c3e0906b20ce01a414c920924f61b8c07c80a5015e02b42da80050b861f0c3a982e9115e193456592e7091e469c095875f012a1c5a14cc6c520d6419c14c806884070b245498ad105de080c56589131559080e1648a9305de083c56888af091e2ab418687c10f8641ac3a9920924f6080c8f44317a1ee2ae216bc5b324722b020adc29102b64932164cad1093e0b2453b82d715962ab444985c285af12cc8db42c9841e22bc55682eb061a1f043e1906b0ea6482493d82c90406401c5654203800a080c82c42c9a3d212444868ac084a33ddc8d340e38dfa2782002c25105ae0b242358461000a27644da80e312ae123c6d581ab811627b2002c005023e474416b82510592119c00281ab060611ac4e9834b12ea055c198831387b23742164c2510356038c00282d7091e272c1648313140604fc23288c313ca417c1a5894708a6267484886890bb61daa189c4d10593038c16b8a1d092a06ac002813f11860b248f78a3c8593038c4e582eb05ae123c0f8425184a2038c1648a3d13960bac00282d7027e0c3474d88c2859300148f781aa84a30c4c22181ab000a0b5c24791ef04a242444a1905f05910946189825108860b5c8488421092a0c5a18ac08b1b55094621982510626110c00281ab023e424418b83150633112c074c0e91a690c56848800505ae123c18a899d0eba24ac1ef905f114d0c5e00282d7091e24d409f905f11650c560d580050962047c24584070bba16bc36986e708a50c4e2218005035612c408f82d7062612544da91ef138a09444d284d1069626b4487896705ea0f644ce86db09164c142ed85af080e0142189c1ab000a0b5c2478319062e4634266831323de2712189c2d7091e0c6418b918d1c6a0c547048251134a17ac0d580e3062637dc1c491831c2e38842f8869d1c521b9c71844cd9c5a110e31f82d7091e0c6418984430972207c38a841f099a06ac002863f05ae123c18c8313088612e440f8715083e20743ff8315135a197432985dd1a6a134433291271369110e0d5800505ae125422189b523de271412889a509a226b4487896704562672268d2bb0009110e22184cd85d606ac00282d723de04fc26689ff115a43bc69e44cd8c7e00140d5865d0ca6177469a86651321110e16b863f091e0c4c18c841f10ca1ff20d5c0e3000a18f416b848f06260c644e882eb088606ac505813f1192417c4a4830d11d64242221c63d000a047c22192b91449110e221863d13a2038c52182d7091e11844014443800a047c8e887f881c718f407189d105d60b5c2218a0b2272041c1608984888718f407189d105d60b5c247830d0f861f243a987fb0256022c12287f9144a43c492e83c921ee27a2210c2eb1e260b5a071c00523ee108416b84430cca038c4d684cd1369133e37d92aa899b11642674443800a1bec1a140e385d6038c1834421800e0012164c13f117d038e3e187530f82001416b848f06320c5418b816b0df643ec07184950fda384c074c3bb00b1038e00286fb1be61a6c31e89f124e2235a004c40502ad0016004863d05ae123c18c831711ee038c07488e712aa1254230845f11e60b243e080050fd903a600488d9061e002416b87c30c7a23dc25480e301d2247c4b240e98012236416b875320b2038c31e88f7062a19fc0b586fb12fa238c84482010696041c20d85db11a603c481840e3801203a407188e68593002418788d881d3002446c82d7091e125440140e38c7a002447b84a9123e002446c82d725b6002431e88f701d21bec47986fd11de094446e88e30842234c17a82d707920f4444a834b133a393498289730bb608ac07184f913de0142074c00911c6108446982f50c7a0b5c16484bd01d223741e588fc859300248dc88d884a30b5c18983150aa60f2c3f3838681d30c54455402f8dce2672006c5110bb9002616b848f005e24941648499097218f400488290f9622da004c00d00120b5c247802f124a1264122840106260c542548e350dfa38246fb842d22e6460c36586e71c42389471485ed10062712017c009001a100401780e9095208f492382510dae194c00f852900ea1132128c4a9223908f625484010e8903a6006800905ae18f411e80e9148508f60068245001100be00680090c7a00bc11e8245148508f60178009001a0b5c31e80e988d603a2017c23d00120034017927505ae126424790ef09760f2400484a9001a04dc05291730dce36d211ec63d1242272c004800d05ae11ac11e89a50012003425488cc847b18f4074d21b13d100be17582ef2032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146c32d865321d648e409082eb061a1f043e187c70ea61c9c2948deb13ce0142294c745200e14a423b91e88cb70bac18687c10f861ff43a988188caf024c1758c5720be170c6e9847b0f8616443a98d9b024e168c646464b85d612446d0420182b2336c1008cdf0c9633740a0800102b22cd46bd8c31093e3ff43b3865717be024c2928ccf07b607e432d8cc5109e1b2c91c465b879e154c3448f811069195e1ed84a3212216cc0fe83a51bd6028404d865721d601e409089e68caf16cc0fe80a11bd60f6c1d29091199e41fc9388c6d09be0d342f286e88c971f740ac420191f6056200ec01d06b5062e0a08159828e05640c5800119b247bc18b8d1d17fe417c23b864a83ff440c0ff41178baa35dc8a3820113aa0b3c33c81170272195a325c5a907ba062425783a5008a021490a85b509a741e4371431b88ce2fd20c5c15903160a9e2d4818901160c6a0c5c159000216a4211922d03162f7c91190ad07920f341d28cc509a615c419787070da6188432781908317108c66f848f25561c1c66e85a907ba0c5c1d28b3509a648bc48c85cb193a029405585b5078a0f0c61884870316074c72182f9054e08fa269ccdd228611ac1968cc488471bf4211916682b3056466c8001012232242698bff01260c3c3e1905f08f60b9c3a981270b4635a462845a38f360b9c0e592930599134e66c809119120b9c0468d1905ee134c428830d0f861d4c2d9927121c23412269c09119121bec68d830f0f861f143a9872524e234142d990910c7e134c628893100f21bb45cd85551b2d134e0488c89061e1f0c3a992711a0a4244329863f05ee4afc2d987a70f820b9c2ee85a304b232e4131800916aa213423b8315050500262568303023e110c24580a100110566000815909a6336c455864b07920f3467992ab0b6648e438793131a0e093c645464b891e0bac32544d382b200041e884d30cb64c04453465b87a2196c368863d0a422d6a32dc2f707a24aac2d990910e1e438432d889505ce0c343e1875311b649c468544d382b20004916848f244612ec5ef881f05ee1d4c95585b321221c3c870865b199e49c4636415f82be05843dd41599ad200040ac83d119b612b4175848f0c7a417c5ab830d09a630020acc0010e5a0564175848f083a417c5ab830d180212b4269c11f09a505663968159084e000424782eb20be0c3460187c30f921d4c3fd91e91a7a022c235846717d627b45fa41598e5a00040ac874d10ca16cc175848f083a0c343e187c90ea61fec8f48d3d011611ac4c98b408e9b12b408f84430116016405280dd0e9a1d4c24791e882b312b40ac8303028d1cb6000872d17be024c91388610ea6047c40f8427097a33748a1846b09d6200c66283d9118d1cb6000872d000222cc258811f0886022c0508059014a1df48a1875491670c0c25881588cfb22cc1e244ff8df63dec27f8d37048619f498448b3878e0f6428e48af823622b68a7800e91574c0460048a78da2301244acc19144e3232449c5b10b420142444c63f0456364c354472d99b630c459a83d1091e1cb2432c41d16b1218661892ff1669217e66f92a91939216e5bd8b9d0cd62e7a31cc2af0c724752429c2ef025520fe245863b0819204619883a8900f10c4401c4b10916101418189b28f771c743dd420384062d6a396c4990e5a423a3fecd0b200e2d2a3fcc7590f811fb619783a48843108419f4005800a43b22b0c0050ac10636002818c8c83001432047e7800a4a322d3c0050b4d003e002800e8e4300143904711800a1c423ddc00510211dae00291e089ab001426a4713800a1c4a38ec0050e391c5e00287168ebf154c355475995e6401c6024745960e2d645ab8b5b168216ec77746f783fa42f486546899aea49ea33fd17d080a0312339c321083d192e96e8d208c93098c797463d907e0c6a294cc57109a337a101cb590cd62c9a07cc2f709e5000607c8a55028203e452a8aad000211dc249811f05d6080c53b830d09a71f0c268c75323d213360458442850711fc03489f50505056637d8f7b02b1110e84885b3091618cc1d683ab21d6146c86c8421802a1032101c0f914aa2ab4101800115960bac181847f08fa11dc249811f084e14842458a85061e072c3e087c325ce01a43a9879b0e2a09848f4808b0842110c549927104f62b040f684050b2226cc1d6444385ea056c36d8d9b075a264c31f8ac106422adc20f415b85ea1644365815a88433d6c27582f51582041c54941598dea19e40ac4203800203e452a8ad1092e080a164d06321a5080e0a08aca8003000456580f9028229520f9d2ad2555000600081f3155a0bac37e8acd0df62b3c247820314ee0b248784203800207cc55682eb0dfa2b3437d8acf091e170c87890f90f860f241e584670ea62ae4560928b23d107ce21080010966080c53b85b321222ab4387820d05d64c4c56081f31525080e07c8a55095e2b442108acd091e0bc455685c325ba080c3e04421955a123c07c8a5504a229dc18bc5ab095e047c848917107ba0e94881851b21d602840c884e7067e0d343ae4251a2e2022c903819e80034aac0004215891e43c2000caad01f229540008ad11eb60bd454992e7020e13ac5604001955a29dc178848f01f2295408f8001159a170c96e87c10792419c25790d30dc6122c45e8a8480032ab453b82f1091e) (ReplayFast.packedGroup 6 0xb7e47283a484e70bac18387c30ea649c43e0879f095a0f7c1e28f3113ee31240e5817b895a0bf40bd897313ee215c16f82731dd927de4b9825893eb35f4633497599621bc468241498b3e16bc0a448fd80760eaa46ac6d70db214540aa4259a57e09644ba423185c608c415842db8bce0b6a421c1cb0b8638ec926462d8c5a314236acc1b178a324c174898e831f0be40c7462d9a3a263c68c4445888a3d14421416585d22d7c7bc8b5480bb172402e8164847b172437e823c803f1bf41f584ad22fa007a11ec23d11aa18b42ce86531ea5169637e83eb0baa23f488585a50da9272e5e28c0917fe26fc5fb49418b921bf439e80790b4a272c09c49218dfa250449049f1822633623d0cce1170e1c3c3d08ce291db31646038c8f082a32ea26ec8ed0b010546175814f02a213724f5c6991d1124fe177893e93d30bbc096864724b1279e36d825902df075c6ea404982de01224f2c909214a04b2484c10712111a6638b869893c30b0c12b49dfa0d6373a484c647121108f6200823c93bb378c15a8bf7129a2f124edc5db045617742ce89ee93b30bac3b48cb093af31244a68c1a93ab0bac2bb87691699274e5b086f1197d27464e88af486b304441ac881a93a31bc45ea49cfa522170a4e5c149230927166708ce3170e1554663858108c63faa4dfc3ff08ba0c7a356cc91020e343a353c6ad087a1a9a4dec14f02a201a24cccd0524e2322201cc3ff08ba266401c841e8d4b438c334846311061c9435245f58aa617d24dac0a5227513ce17a84f29367209c1e245b18b6221c24d7c213026126b66bf87c0882b098c20a85c2912f098c44b49aba58248820c5c6fd03152696177919a823322b408c499988ba4a524cad00f20660dec753498f893e0b2232bc1d305f2195a4c5d2ef041244524c4ce871f860dec7f5498585321f024c0c3e112f1243e904890f24f525f637e85c9123e182626b860890af0bf437c885705610966329865d04b118262e786088c471f043cf913a8acf092c2b3418b8b92175c125818b0b4a1ed4311497b8bb208da2d8c77b110e46ca13fc5b10d96168413f8975a30a09624b6c5c315f5056e0e5815a92cf1c5c3a14965a55219a4651495f8d66438c5964817902e003a4acc66d165d255e334878292ab0f2c25e4951891a43e24a4c0950ac108f6923823c928f0cdc2b783948493040c07f8560832709242e981928acf0fec2e9856686b31c44397418f831e3dbc1ac49458dfa23224a1d15916a124f6592922f16a11dbe3b79212926b1ec421541c18d8a07021f2c3e523d524ae83781568acf159c314467d890a19f20c6c05b031923f637e88fc89f7462427d48d58dfa2352401c11f10051fc628687f0822f1bf408b492781d203aa0c6c53303192496178908a92431bf42e4891e914722043ba88a288af0d2c253906b20ce04dc0528d8b10ee16d47258456923f0bd407886d6921f03dc2b04905a172003a47ed1470d062352024c335009123e625391d11cd913ee89a807486fb0df427d4761a40a1d8422948f78b76172a479c3cb223123be78080d71d0906760ce90510a7a188a349c69308a523b6475857a8bd3162c29b85ff0bd102a605480a70e3923ae1a8853908a51536254854c91cf0e5c1c98511221d1d6630184a70eb1160e26d85828aeb15d4471c3e325791a4e203869291bb129c2a6868d21611a1e20386871355150e0e38543218d236e1aa85371efd23661ec88932471068e3ed81a308a50d8e14583631725235e78b912a91ab17242ce80510b9e4222469c38506f23a52468cce708ce334a466ccd708ce33aa464c4a923e90bce179908689cf129c273819106aa2252074c4b301d2051a45fc47d202d0ea619083a881d30c5c074421f9b2a087a074c521117e03a4259870f255503a607489070192232405080fd0341232615f8dac918714ec22948bf858203a245ec5d5133922e6121861e916f16d489048b5966649c458848b3867602841d448ab99ae49c463a48a78e0e4aaa44eccc324e231a244ac3dd077d219608f823a81d343a418b80e890c349c456345ab8b564c1a3fed06b20ce49ec6c391c48ff30cd41ca46eb894e247a074c0e909664aec0a34633a4e22a32074c0e9255506860a981d481d3129c25986bd0e1e16cc84881a109e203a431984530dd6055c0a340e986960d5c074907f116a0752278c121233d03a605083ad09e203a40a34633a122068491585b301420eb419e807d0cc618cc22647bb877e13e42ee478598fa041c67741d583aa026c015400d869636c46e8800d072d07de0fb80028eb30f8c6f4474d986e119c617474585ce4502396cadd08ce2b2233cd27b1569196e529846714b509ae13582b083ab075401543b99896119c62f42ff82a610241dc92e0827b0bfc09e41d583aa0222105c1d70415195e13888728a532ccc2338b3a8403119c48c418b829205920acc5bb11a903ae0ac80eb0e16495a075c20101d6062c5ab815911f621ac69040eb840200040ac83db03161f7447d85290cf2196c07582eb061a1f043e390670eb2401c3a8905f08ee1b8c2da864d014a03741e78b4124720cb444e886681d700040ac820103161f7447d85290cf2196c2518b5b180a0bac82f865708ee41c4052878501d6193233cc2eb01261fe4186452987b6128c84885b303fa0e9404580a10136)) (q (ReplayFast.packedGroup 6 0x645ae80bd077a349c6038c8f05d2066415e8d248333127c981922123a634643e087c30b6a41ac833875324f61f8c93880a50cca34348b9819908a50ef613980bd80320ef43738d270d8a1cac5ae80bd11d91cae00c86e71a4e0ef465d8c0718b2072c17489850b851b9e00c8c0718b20ef465d85a703960ba42e187c120d6277c43880a502ea34622d3c13f16b90ef600c8c0718b2170c00c87c3056a301c17481cb0f36088c15c8ef2803304fc00c85a717aa0ef41758af504e6302c24f8ee917fe24548e945a7877a14841de801905d62bd42d38c0b0dce0ad45e246e7893e0c343e087c320ce1d4c05f83df0fc61b8c93886650b6a205c5fb45a784e60ef600c8bb5077a302c09f86e6877b04fc00c83bd17aa0bac57a872b0b4e2f12395c9d105022ffa2d3c577060e2ffc3e1875324e21bac5fb43bd80322ed42d38c0b077a1b9e175898f15e9169e4ee82b5027e2bd45ff849d0b4e2fdc8da80a50dce0b6e1ef82da8b4f103c21389ca8a9f101c12640bd84b202f425783df09db0f1427d83c0877b0bec05e916e84b30bd49899232844749341de81ea836327ec395893e821f118c3af40198032043c0d8813f16c20f7c05f85c30f821f0c833875304462ca43598b55122e129c2788db5169a0f042da85df0bca49c41ab86df163200ec33280f109be13e44f780748447088c5aa8917169a49c415a8b188447438c15e8b5e8363043c00c82eb027e2d8458482c90b86124c24d87c116aa1e7c2788029014a19da087c273021d0586258859f0b5e0524276834304861b2c8c2410f821e0a04087813f00320bac58c83070f861d4c93886eb1699043e00c82eb021e3b0c15a813f16aa2d7c594866d022a2d0c6d98b4d08ba21d42aa82bf15c50456231931e821f006417581b1021e05ac09f8b5516322754594410f827e0c1c3e188e916122d5458c8b5f1652168c336826313aa10541ef808b011e025451d8d3903c61b1c36483a7075627b408a810f030a169c3f383210b222d0c32081610a9e204a0d8c01905d6170c3e18753027e0f7c5848b190b4649c40458b4d075613e42cf81338292055436782588033088c09982eb003206c42e187c30ea625d4249847707be02fc507812b0782177c2f2808b123e137c27c870f0ca201d24bac5c30f82419c8358019026e02944ba8dbf0dc525d609981b10b861f048358137026a1f0c3a980190446083c17580d1146640646888491025204ac36ac0f7020a15820d8c019044604cc0d8849f1926245c4a68d10848f091c07941b1803206c42e187c120d6419c09b86e30c3f02946df419983b63dcc0cc89b71c1906c600c81331926253430f4019826604bc36a8019056a0b040d846d5893e4a8200cd2a7014a088c099812f07be00640d886d50b861f043e1906b20ce1d4c4fa86e30b6a45f4472895b8cb210b2472d271133215dc65846d59a3a324c2bb8cbe8363170c3e09067036242ec37041b193a6347200cc2bd0e1e170c3e087c30f8e1f1483590670ea61e5c39281350032322464990e31921006615c82f907be49c436a801903621b8c37085b50cca205e1e283c31ee640fc70641b19a3a34a45d286a702ba18fc0d886d30dae05fc2d7919905a20ac415685508dab266468790e31a2118b627886768447088c09982eb07be129c2788677014a02dc05d802b00760e9c19d862d0daa170c3e0906b24f604dc62e847f0396356415a8cbe8c5b18b424f92ae8c5b04dc3ba875324e218b46244677894e0f7c50783c109f60d5c47e462d8592187e3758d10844704cc175862d093a273c1118cbf0592309a111c2b5057a088a2d1c753033e049c23d85a2844704cc175862d093a088c69482c918b5088e09982eb0c5a170c3e086d520ce1c3c87185db034a155412b822312b5176e15c8ba4826709cc09945318a62167c2d788b90b3a19544f74531a5d224c426f865f0bc6187a13ec101115d04ce09982eb0bb609f4140c2f509520f7c0ba84f1016e02ec01d802b07560e9c27c859f008e276c2ce90890df21b2c930427d84fa1bac18387c120d604dc23f89d7039635644ec8c6684fb02940ba41e38f4e1d4c094812705020a1423d81e903c609f20bac4a907be0f141e084f11e620d5c01d83ab09f217742ce840702ea14c22edc13305d6153433b85db0bc2270c4ed46778b861f043cf854d0b6a1a342548677227645cc4eb46778b861f0c3a987c10f3e15342da868d052612a421986dd1bc6275c0e5821b015a02bc42b814d04c201a415c847f08f61b1c12b8d6b025204ac6f680f7012a14cc40b867682670bac09989f704e60bac2e182f50f821f0c47289750ea602942078491095a0f7c1e2826d025608ac0458291074e0afc3d849f7860e1f043e1906b0ea627d4938827312eb12b41ef897511ca02941e282db05aa3ed42ee85af12e70ce41d248e5a0d628846288cb90396277a16dd2bf095a0f1479885e112e6177403c92251f6904ce15a8273026500662a58019174109ce25680bf05b505ee836813482670bac18387c10f3e41ac0998c891836288425683df0396029479883c50dce05ea099c2eb060e1f0c3a987c10f3e41ac1498273014a288409b8133141a314423f8e1b0396168c10c810301fe023c02d88ae84e709cc373c2d505a20bf425683df07820f1479882b9240a0ac40a486e7076e) (q (ReplayFast.packedGroup 6 0xc340cbc49105e21f043e1906b0ea649ec90491e90252015404a808f04f9064e0b28019017a0bd48bb863f0b524c4c6cd83f50326044485d919d0fc5064e5af8b4d16aa063e248818b88ba0ffc87188810e2a19cc1d24165817a0bd400c91670b52366c688849111e23392088c2b50179007e2ea801e81db0ffc22e84408197092c2ec8976817b006405e80178b521c1c369864f261e2db41fa9171074a064404e80170c4102f609f80cb00320fd46048bc517c22bd40768c0b244202f43e087c320d61d4c93d9271014a18445fb40ed8dfa4c2c0c7863f17ee35444df8bd51df22ffa065c0190196062c63783f5031e324464985c30dd61f0497c8c88819704fc076818b0032032c4dc8ce3166e327c13183f5031e339424f866b25a630cc4d286e111061ecc14f82c50216044424f866b07ea16a412586e111021d4c0e6818f05da03440d28165024e064c08183591d1d064e24f866b0dc2221c3bd8e3d24f60b3c0529177032644da0b2c1cd012a07944f540cb831603b400c8165058a16a412583f50bb202fc37580cb07863b2c43d884a82cb00640c580ed07ea063c0b28cbd18b6225c694418f8b521bf42e491670e7a0b3c2e786f30a7218820b2c0ed02ca063c0b280ed184e26ac584418f8d8a0bb418487c324c61f048358f790e560b345948265045d05960f18c5c81db04fc00c818b0a320bb4076816519c62d7c62d8d29049616a41fa88e1032e09c447e416581da062c00c81651866092c17c85a907ea09c447e80b9032e22ec11a85cd0ba60b4c03c917682cb063c076801903160bb42d483f5057209445848ae302ca092c0ae8309080248f43e3893516861e5c7ae80030ab20e040d9425185da127c437930323a61f042da906b24f602941fa83a50dd60f0c8ed8c51049618920c7c0ed0032062c28c82ed19ca317417c82b9174a057418387c30f3648040e4822281db006417680ed031e338a076c18b04a200641fa85a9121645c41d28cd901da21ec3a38cc708c60ae45c3815d1eb909c6138904684a3006428c81e30d8a072c14982ed1ef2170c3e087c320d601a49318265045e1bac5aa422f85da49ec2d19209015e02b404a88ae83c70bb400c8ce5031f170c35287c28317062c640849118de094400c418b827e0bb40c5818f03c6338c6688ce5166e327c323810704c619ac1428d6f0f49078e0c7818b03c6343c35690fc83c708bc0f1922113561f0c9588cb083c732fc4e48d10831f062c00c86fd031e078c6718cd11866327c4648263036233620f1c18f00321bf40c581e3197a2d7c6878c5b1192441468d41e380321bf40f18b2916122d3413188c903622d520f1c01903c625143048c2683c700642d483f50756022c0f18cb10fea34120f1c9e5137e32e20c7c2ed031600640e5818f19c6334464f86470922041c131828513d21e943d5808b00d21efc24084250b520fd41d4418f85da063c65e86ad04c6078c82e418f831e08be59489c91699063e37e830f0f8635dc3a982cf0b4a23920c5c019031631bc640849104a1062e09f85bd0032062c1178ce319a230cc6728b370496127c1439271170e063c3b3422f85da08bc68786ad092246f4941422f8bb6184c2df82ed093e21bc4eb91d30f82092c17c85b5256623841178a0e8c2721bc98187c30ea626622edcd291a220a1c2ed418b8dfa062c77c8c5b189226fc62845bd827e1d7c00c87a10b7a338c6688b370c8e1244083861319b249c43b384a70ff916f62de85bf929a2d322dec6c503960bb418687c10f8641ac83380690f36498c93d91c504ce099405780ad0b7e16f40af82228f430bb49578ce48ebf379c00c472b85da26b42e146a59142168a304cc5b139231222d3c6fd0b920d0c87d853f0e79146637e85c90c1225020c7d06b20ce49ec052920d1c0e063a05ecbc518124c0c5ff4019803202f467043bd87be0e920e0cb7704c62df20ccc1c1110102f609f801917c202f400c8b36817b066405e82c100320afc5c38ce30aaa0ef415a8531193e3364438866d1b521ddc66887251b66043c66343bd99c60bd4672870f04b21b5c2c8859f0c7e35b448f85b5017e0f7c6da867b19b21a9466340bd83320b040cc801919c630cc17883df057e2e1c12b82b5193e36340c080bd19ca0a044f88f2c8333006459b8199077a00646378e0505da33941618b8702ba0af464f82631276336443686eb19a10ef60cc801918de30cc2138ce50a320af464f419980322cdc0cc801918de338c2d383bd193d169e00c8ce318de0ae45c3815d050e33442d38019170e31bc67185550e56331c2c090a10e8e2622395c3f10deb0cb44278df5073219742bd45a7803209cc3878ce3170e155407685a71f1227b42c046e787e248e2143c647020e49c485282868b4f1d1c8cc9314833300646378ce318660ef464f819919ca16ec15c82570f410ef64e487f519a21bac66c4199803230cc25683df19c631bc17e819919a2378c66c83bd05722e1c37385a724722712373d2bf22ca416c85045a782921b3c37a43bd8572095a0ccd271137e1d9c66c879f0a9a05d42da89b4817b16ec0e5849f1c1e43343de8885052a3b8200cc0190b4e006460383bd017a32ec6938199191e0ba418387c120ce1f8c33582c11a4906664d58d251276346417483070f861d4c93882451a1902f605e8521056a) (ReplayFast.packedGroup 6 0x1bf487f41f1a03203a48f7825b23ee07c40308907014a123c15f873b0ebe1e8439e872b03e22a742b485ce8e7b2f3439e8bdc8f43298c3948b688ebf32846698b890e7b119c2e7473b95662f943948ce68e570f44418472987a24b62379cfb511b10b9609f82e48d4b497c230845f1995176e4b2885e85cb001c16082e489db19b455342e5891e05cc1728ab51566176c55a84b309da0962172c4b302e61c3c3528ceb05ca03a44938461056a33ac3878695194a19b482642e597ce0b942c890b68d4b123c4f98ce70b7e249c35245db81d2176a356c45921591a9624b848f13e62f8c9139223056a1d9c1e483cd1942419c66486b312f203aa2b9c497244e22dc0e592230ae6249200ac11f095e122c1fe82f50db618fc32a841f081a45bc1908015010a0eb2276c591092e2ac453985bb03963b8c83a83c9014a12bc27646738cd219c45524007827e001a309c45919090dd617a83748ba317447da8191027225ca1acc08f016109ae232895484a300ec40841f18606428c2a6868d04d60acc39f416f8b660962058c21b043a0534058400783e2001c0b78c1d0c262eac493846101d2094460f84b1023e0d62309c1f102de4c0453f425183e2001c0b78c1d04a2170c5d589270c131184334848f0f0509460f8800702de30743e087c920ce1fec6b092e5264a03ac3329273182d05be0f8800702de09422e9d1b9250d09462e98a8904a212c408f848b091e0c6420385690b99174e5448a8b091e174c2edc5bf01d5174e545849720322a0c268c46725d50dd633090ff22ee1c3a0b7c1f1000e05ba1acc48f09de134440f416f82de0d641ba91ef26022edc1e885bd25e203aa2ded0191762119c7cd4375a6022eec24b821502e62eda1acd301177107c61ac800703e216f408f848f05d60dd454d91ef152e0c343e087c90f3e1fec94380eb124e241c53780a5047644ec54885b508ce267425e83cb151d16fe230895686eb0bac24b82c9152e4bac23584670b522a3c43d8a9086b3001c0f885bd06ea047c24782eb20be0d6418482150f9212543fd80eb1a7a47442338bc08b7b047c2578a99091e0bac82f830917921f0c07484d083e307c400385bd01d203ac24a92eb01d612cc230845f232236cc55e45bd82e6096c2de92eb092a03ac24784af023e122c20385bf063217322e7c1811f311736175830d0f861f243a987fb23d212f404583c90f750c6608f83188b7f12cc3878ff48b7b16f4230846701d6406455b8a750696170c22987c10cca15a483392e5159116f62598a7b15b2170c3e09067140a2b742b491910b57198440184308ad30bd47ad84af023e122c80c8407056a2adc4bf9125133907c60f8816f862e12cc07484af023e16cc848844304b205bc32a865f0456022c0288d3500b20edc052930507530f2439441f1891e001c0f8811f095e05cc12d83a909160bd42b48f5b0b563e6c230846b08ce03ac15a840712fe44944ce905f17d116ae18185ab08ce417c17592eb061212543e187c901d61d4c3fd80fd23d212f40ab808b07920f341d3833117dd16ae82f8bf88ad312cc387856907a227cc7f483d91fea1696235846719dd15a6240846720be4bac24b8c0e89034c045fc43a9a03209467ba80ea83e30bac18487c90ff61f0c3a982f5023e12bc24583a9091e05cc24089f303e234f412884951eb603ac15a840712fe44944ce905f0ab32fec2328bf08903417c606417385ea05cc6cf43a985ea047c259866121fe45dc403870e86eb3dd4493428588c24baa128cd170a4a3042003c00704a20a146fc8a7e850b001c1288df9124e12541758285152e0b242678a9a850b0bac247800704a237e449384950b5620e45484251800e249c24a8215124e37e417b88a704a2133c64b425185d6123c24a92dd25d60f3422c8c7b0ad2320a003c37504a212041608a6f0b861f043e490670ff6281454d91f701d64c740038a9084a30dd41e8825107522eac14280eb09cb125491143a987a20ea424782eb25ba13921d4c2f507511396247905f177509461608251091e085482f8495179647dc0754481858229fa1bac37505822a5c53787070b861f2425781bb0ff64c3c075931d15210ea637d8f5a86eb0b041acc48f05d6417c1848bc70f861d4c45091e885cb072c49242cd892a08561e882eb04290a7e56486b3153d0a161e8811f23ee307c96f848d23a2305a128c3d1092e27cc77182c9091a164417282e921c22f0211ac70709c908be38085d70c5107961fd839883c70fec1cb419784e200ea0c9c3f51a8104460b2811083170b4484b416582ca234c4ca416586e60dfc1c08e9882a33a9c73d836d1d3904461ba8ea48163015c4b380b08033027c00c40bd800a1cea04fc09f0b66423200cc111003202f417a91770cbe19542d483f50c7e459c6058d9b17ee4c4c6048491031605445ff4111827e059405e801905ea45dc32a865f0c7e16a49898d9b07ea04446718cd10922062c66c815181fa0fd48b88191241600ea088c019017a16a46cd819302222d3424888f0822310cc0b28019017a16a49898d9b0222054468792c3196105460b282f103ca1b1405e80190b524c4c0a8819703c6316a0f2c0bd00320bd48bb86550cbe16a41fa824b0276076c31284df0a7a23820f1c1650d8a054417892c30365065e17881cb0b861f0414c81968367)))) (q (q (ReplayFast.packedGroup 6 0x1a4e7488ef51fed197e178848f02511956349844e81e30fd412582f50b5245dc32f86550276076c45d86250a7a03c236ac5010b0a21142ca40b7817602dc01d8a2900551a06256848a8cef2ccc59e8b3b091a16fa31dccd31c7e335a31ac46b17d118b65b18467169d16962d28d1708ca340a311ca7508ce29ea0adc17302b5187e17a91668b7b2be42338af088fb0f741d242e5879610720adc2c102b509661ef825882df16ec4a7415b8772172c0ad816f05ca126424782eb083a0c341e487c10f8641ac3a9813723d2029404580f3211a0afc2d9825685cb0b948a183759b661a92172c2f519b6123c24c8773123223dc02a80a519be0b6c24784b9103e1d4c40e879f19b623dc66f8ccf095a26c41ef83c50b6a08ac8488bdf04fa472c15f8b8485030f7c8e080fd04b30d2c7268393017602dc172416f82b612642e584b306ea11f4253845705020f7c0b780a5017602dc387825909e204dc01d802b0b3e41ac1d3891f0f820cc41aa85c320422fba23ec2f50772126425984a708ae0a041ef816f014a02ec05b870f04b213c409b803b00561b5c2cf906b0ef60e9c07887c1110e0cc41aa85c3140a40845f94457894e05d4316437582b6172c259845705020f7c1ba8259238226741a585e9072d115e2478919014a129c140862c883f154c1e585fc82b7001c1dc85cb08ae2d5c59a848f05d60c343e1875323d2022c5ac815b234611ac330884f1681056e17a830d0f82419c5028b5b095a1f243fd87c30e2a1e6c87c84bd08fa0f241e58b4113da42341d3826d169616cc1908af3083e056c3404457800e0ee42e585bd08ad173e5a987d3261916f604f90190b7a2d8c5a7846725d6125c1408b648b7b406407e84b305020f7c38782590cee16442cf80a5017602dc48f803b00560d541d38f7f066216d42de91c30c46170a2dec92d079638045a44457800e0ee42e58b392032123c29488f708ad05be140816e88af0a0459e43b98322305422b809f032230540c883b91755134632c884e877306440038afd0c7a123c268894b057a304c1dc85c289a3064460e8c15000e2bf424c8285032230740038afd183213443758c1689a312642684457832229fc003863d15f9064616081908773070c3e041df891e126440e81df103d0b96198802a83e3070c09841dfa0d61d4c97384bf026e1b548f44191800e06440f882e503be16f41dc8c5508b231342b482b518c63ba461543b988c2119c6238569056a315c9618c2483bf40643a689212032173c6268c63091a119462183b903be0ad461541df81a23134246895d03be070e24c906b097e04dc6d58dfd0216070a1dcc49901d20ee422b8bb88b9f248480c8467189e119c80c92c3056a308a22bd2df0f820f2422b42e5961a11842338b0720322c120f8c191000e07c41728f7d096630dc61885cf103a4c7461786138ad20dd22e7d06b20ce21c48718c2112fa30e2172cb01160e125495182f509661234582916706e907c60c8800703e2126417292eb186d0ee607485ce85cb3df44909019185e30e424682e484fb0bc40cf808f025200dc13e41f1961a40644908b05161e123491783b8832306440f8861308c2117c22c8c431b663132309cc5508d6119c61e8db3188d16f661b8461186107c600381910b7a3df461884ef103a41ac43881f08b97001c87445bd96022c347ba8b0687730ad457f4191800e172c1dc819120321d34259870f05ea05bc36c86d70b3e03c43098c631772170c25383550f71064625983b9000e051c24c92eb091e064461c43b9a03216f41dc9019050203a43098c37189a2a245dc848d07a20ba486b4613893211ac2338c2f0c6a30ea2dec4990b7a4bac61a45bd8502406424c80e90b7a2a045368a8305d225422dec0e907a212f441487cb0b7a30dc2e7c5c3177116f61e884bd10521f2c24c85cf0b8616f22e7d0ad1759172e5869019160a119c2468b0b160212cc2e58b0f02de125c4158ae68b97406458284671f360a0452541c3806e15820c8c5cb0c3e246200ac1911339001e09f8015000e30541608c37091e12cc0e18c3906ea30bc23382e5a45e07c615a8c2083870bd461b848f22ce30d40e18bad124e424448692870c7e30bc4108725056a036c61041c395020f4424792231062125405289071861005609f8015000e2a340f880e9002a001c0e1892705ca125463883d1091e12ec41187510b5712c408f926b08850b968f781c383e203a400a800705ca31c463a922d07a2281444387fb03850b960f880e9002a001c63a8c6d114e0b920f8c015000e2a3400a800703e216ac2e74609892a32544d38bc68b9f2ef4638848f07a220c491180a5092a241c63645aba3de07c213bc63b04ed15ce230861283e300540038c75177a125c2e78c710ae631cc08f85ab08ce11840f88c6a8b9f125c3614573802a001c5de87070ae516ae8568bbc85cb182463941f1a3a231b200ac13f002a001c17285cf121a07c42d580eb08c2123c94388210e4a222484845ab83e20b048a18ab319ce0f44258811f00b2029426687548427207c98e401585ca16ac1728007056a07c4160848f228603ac1098aab05ea123c075849509620c0c08f84b9103e1c5400a826d0b3e0b8c0438058842712543958495215a12e45e6881d0cda01640528213057e2da2395d0ad17c9173e8f782e48ad3) (ReplayFast.packedGroup 6 0x170c04a808f0cee2cec599810104560ad4590422b87fe1ffc3cf84950cda11041a080d1016212b41ef924883e309e402e815b092a001c9758aec803f0ad400f41b391ee438c673401f836609e402e815b003e118422c8cb5139e335200fc1b305ea09e402e8089091e056c219891909de1dcc052881f1052044c3a987cb033e170c04583a1095a0f7c1e2826d045603cc862801f04ad06ce13c805d02b610cc0ef80b9856a09e402e815b092a10cc97581f08113123c13c805d02b612542198007017202244be81b3234613bc40f87530f4216fc57c90ad14b506ce05c808912fa123c13c805d02b610cc0c881b30f663df455985bf1569022605c82f5091e09e402e815b0866001c04491a309de207440f90670ea6257c8b387a08113123c13c805d02b612542198191011206cc3df84ef0ee620a408982908367123c31a92f281730ad413c805d02b612542198007032206cc8d18281017242b4527428184f2090e02e815b0866001c1218aec8367123c24a8433011206cc1408461250e20a4148c7cb0b8639ba140c807154906ce24784330966044c0d98773100e4642044c43303be4bcc3b9811314e10176160805d0966184c02e90191b3643fc33082f50c2e12cc15f808884872be47ba8af28173123c7ba905f14b502263878301086210b43d88517090a122420182dd0522090c37c86390dde022442a80b91b05094609b813500aa03dc08487570e22261c08989b083e32f945e68bdf0367118423c410b9dd2044c97e8cd680bb042c290805d03662bec2478e0515f22bb429885d315e506ce160852100ba042c2478af90b7a48bc15a8aea82170b0402e810b0366077e3f3831b0ff906ce02e810b0ab206cc31e875f0c4506ce02e87ab021505ce5ec85bf17ad058e5f28be70b7e2f7a085c2c10932123c951805d02160ad45f2848f1b1d042e02e8bdd17ca14c45ef8da9056a2f3202ec17300b903c62328b4f0fa60f2c878405d8582148402e848f01e2042c8d1862d0a620ad42e1905f0f821f2432d90670ff61e1c26583cb0f72119c40b410b81e2148402e810b02c60ad47008b2e82c7123c149877b0eaa170c82f87c91c024bac3fd8a5d25ea09ac3af8b48821703c429092eb0a6207ba078c52100ba14a415a805d0a42123c078810b167648bc590410b8a422cf2078c5210a6207bc8568273149d01761608163021607c4178884505ea123c31e805d036649d493d80a501e2185a0d9c63d1592092c767405d8bae1bf44a2930900ba1efc2a38539049618a20b1c1f1046a042c17881f1041e058c0ef846708b211941408251143206ca128c617056a03f41288cac85030bc410781c3838604c20efc6c50c7a0bc424784990972207c93181de82c718f417a884508ce11640b18d230b4a0a0439641638dfa251402e87bf0ace20ca085c1f102160b040b142b79dd2326a0b1c617091e187c66b8cd502c647042df8281199d058e91782b51935042e0f88235021607c430f85210966058c8e09143028e0a0607e825187f616a40788089017209440154163891e126485684b90f06246440e80a520ce0ad42ed843310be45640788ab2821707c430f810b05822332085c48f093242b425c8ab5103e1d4c0cf808b0b520fd41d540b3a0ce1f8c36280550532042c33781cd01661d0c1cd87170ed6120c19181630822142a0f8c2c103e1070e247863d0386053c14c41f18502083c13c81f1055318f424784990b864b9c3e087c320d61d4c25f8137033e015407b8095011e042405982a90ead07c614082b7108a119c0f882b5198107c651c863d091e0ba410781f0856f18f424c820f083a4bac1e5846708b20f942a7428190720a044158cd309321b0c5558cd709b20adc05f8c9b1dd2333c328824d141d20ae415861723821d7c8a1482b891e126410790ad0972207440f906b0ea6067c976809519ae26a44874281858220ac46884990d860a042a7c4670966464492584d9069626742a792e09057123c24c84b9103e1d4c9768101033e025440e906b215a20e4107882b19d6271c408482b9072212c41582b5074120ae24c848f0972207483590ad10e220aa425c20f0866212c42fc499091e12e440f875305e224643b9805504fa20844e6484b891e126425c881f0ea64bb4080819f012a207483390ad22b224643b989cd0ac10f9631e848f0932170c97387c10f860414080906b0ea612fc09b819f0ac202944f183e5143121161788e48907309cc30b482b903a41ac24c8135026e123c40f875325da04040cf8095041e26c42b048218d8a498a40bc75f168d0a0614091429027129c45183c106963332408d2090ac249ea403c499244e488c3b383d120d6347c4388cc08ffb1f9c60146358c7a450a2acc55908ce18d23f3c45908c22fea3dfc4b301d611848c847b992862d4a265cb2d165e4c9459243a19936329424685db074111e608984cb08f21dca314c2391a5a18a23d9c0eb0966450c2308459091e464482f8bfa8f572f742338be48f4b3d047fa843d20011e869478a5c83df125497a827301d507661e584ba816b197c5e6409985e207bc0cf408983b202d404c80888ef72d94595922f16c51d7e05f8e4c8eab123c49e8b5289b3135c26c89c28e9b0f641cb473d8cd22e0225bd1cf00550826977898b041212dc719472b86d6408a36bc8ef1fb9)) (q (ReplayFast.packedGroup 6 0x41420984bf026e015405684ad078a16d410d814d04fa1c8414d8185052a18bc38d86c909aa164c42184fd0bed09461758499003e09446438c8305920aa2128c4991efa0bac068801f08b2119412880f125ce0b243c28e4d191909462328459003e07c663d8e4d191503c6175848f0932170c3e087c325ce41ac3a98101020a12fc09b812b0ac225a472689708197010c247801f01e207c46d282eb050a094436288f515e2032c58282538b86072c3e087c325ce01a43cd827b0445032e1fa824b23f6032c2ec84a70786468c3b1857103ca18941d180f283e3010c6d2825303e103c6068804305020a4417380f107be0a7c25683c50b6a093c5788b050b86072c3e087c325ce1e7c2d1810301fe0d6214fd2e7020e2d3c2e78b0481e3010c14882e7091e09cc4a68b53061a03c43e08b3f20ce39349728b4b234619c415e8b248523007c142cb1508b2119458b8e4d16250a060218281237213bc25e824f169e2d2c1e58e4d167d0a0600f81f104e64bac24a8457162d09b65888b3303d6109c59d425380863804128cb5324e21d4c3e1896c8487094c07941f1803e380458f4119887a3ce2021c119023e47440f881190a4204fc00f821504b613ac10a8427023e1a0420288030a4203ac18182511a6a016446383b307b210c432e86cd0d96191412183ad0086082415c91a506c60a2c72284611729094608f84b11f6a200c02c83b50bba16bc1d2424389c241a488f422b885a10c4202833b027908562d485a683e307c409f8119023e474407541f183e2046410a822b04860f34128930f0b5221ec5ed8bf326062fc2121c48f092a12ec40f8753103a419c11581f1003e090c13688a110a509b65e58d611791090e08c930f03e108ae10a81f1092a046411583cd215a4c042308243247a332a121d30f023108ae2728215845604fc53e801f14de07c408c8a732606085415e8a7a845707c409f81190456090c128821505f609c41e4811902ae0cec8fe4215a61e08545529303153909466c28006848708ac09f848f03e2046496f930f04d908ae09f81f102322ad4115923d157d08ae24a821988be4baa0f8c495003e07c41218251043218241158ce7134e2f8a10cc52104310946247825119d2417c6074251891e0f4436184bb23722f9a121c48f027e090c13682510b7e2b62136c5bf15650946247849505d60b242df85211511090e24a813f156a0a1456e422ba6024c0c6064219891e1b0c4f98bad07a21b4210ac48f042a4a1c56e8199156507c60f88118842b207441490670f961acc1878ab483e3047c257865910aa1df48b782cf086243841ce85c48363117c67f419185922fca0c1c6e7065a0fc46fa85af1091046609f8191036204645558183120e2f74052872923de334a0c1c13f036204640f88aab01d62f7424a91432159046629081b1032212c409f811f03e2085408c9301091e36ac04586810632101c2e687bb07b2156208cc907014a10cc003812f091e29d44548a830b86072c6d592e70f82025404780ff0f3e087410c85b51a6a15343328a9f1476060c08c421583e204fc0758495042a4c040ef92ea842b1efc97541f1884e06420d8c191027e06c448380a503e2090c0f591f723de1cea0f5d2710ea6207c23388bf063d06c609f81b101d6125498e881f0ea649c411541b1827e03ac8dc931c832306c424781910a42001c177825103d6125c10a8bdd244e488c3b383c9079a419c4bc8cc2842b125c2479301042a120418483dd0f824b8c83383cd12f22fa20f5c1eb19ad094629080070322123c0d8813f150629d45648aab0b86225c24b87c125d64b8c54f9067079225e415e8ab6832306c40c8826d04a2001c177848f19ae30bc5ee922d0d8a072c856876f2286098c15e8c9a84db06440d8825117ba48b43618d8519a509460c881b1027e2aaa0c8c48f036204fc0758521000e06440f5930103324c0c5fd82bd17a107ae82f8bfc83231484003848f036204fc5418a75159216fc0c882bd158d06c609f848d03e207ac24b824324e21d9c3a99067103e4c7480584bb08ca0f24075825112f20f4425591c103623322128c9791551090e29080068457007c0758a8d0d5a2ef20f5c01f03761db43a987510f3a207c98e8c7505de148411580eb214630e455a8be7014a072c049872901ba07ac67483cd02ba33342ba8b8c8457007c0dd8753103e4c7463a82ef0ece03ac2558c39156a2f9c65281cb1392098c675806908fe1b0c0d88ce883e314844a68006837749c454d8525179506c638381ba833341e4359419195922a7c0cc829e82b7098c0d8410b8cd2256205cc2d90b1d02d605b808982421014340405d8216326a00fc2c1091e007c330808904f201740ad8007016a118422f8431065a2d1a05ac0b5003e366c2c88279056a022402e815b092a001c25c881d104620a483387270f96257c2e18b3b167a15a46d98b39083e2cc205ac2790486022613c805d003e056c15a848f0112118422f80b50172170c3e0906b10e236cc65640b988660dd205ac27900ba056c247808908be118400f8db317e1022613c801f056a01740c8840f02b61254219891909721dcc056881d103e20a4089906b0ea61f2c05c85c3016a067c04a8250803f09e402e815b0866001c00f91a309de20a43e5881f0ea62074044848f032207c40e5819f25da) (q (ReplayFast.packedGroup 6 0x1b3c16d41738592340c15e8cae820312b4798810082bf2fbc22f890b1801053e0988d1f08d633ca098c461036102ce19689831bea16bc2cf80b323b9032e15e8caa8163118422f8c95030631ea02ec0550072003c107808f091e09cc48b805d180a032c5e982bd180611ac6d581ab17d501761ef8273091e083c230845f0162032c098817317e20cb402e89ec8263060c15e8bce816330440c18bf2811f0bac2478499081e034415485c325ce1f043e1810301fe41ac3a9879b097e04dc8f48561029e052c11140558072003c021805502120bac0688043003e0f7c22b8105162e2bcc58385c325ce072c3e087c3020603fc833879f0b4628140478b5b016212b42da83c4820b0bac021801f092a118422f810502622c745868b470b8627b43e1808b0b4504c60b5818316060b245a440558072003c0218055021304243758b568213118422f8b6303062d1202ac039001e010c02a8043020a245c579410588c2117c57c818315dd0156175848f0b861f0c3a991e90116015437581ef21e20f241e590f7168211845a340558cb20914216843103de1214244833921e20f241eb4039801e015401c4101911a0f1201cc00f008600e49758e01092a2d944d18b568073003c24791b90086380427784b9097a124c1e483cb0072184479883c507822d042f0888c80ab123c02a40b38806014202ec393069e065a02ac40f093212e441487cb103e1d4c3b989190b861d1402a801f123a41648f4803701ee042404189048073010c5a4832d130637d41c9859f111a01e48be8428801f003c247803900ee0404059810500ba333c0988e4d198504c61ae80172381017600f843308be450c661857103ca078c3a382c3170648142a882bd0e020172082c105133e333a082c24b07ea10cc22f9143198615c4117813081670404007803900ee119422c8467003e0fd405992710ea63694409801719b902ce0598c688203003c01c80770932123c00f84b9103e1d4c0808c6b17ba214c04583f504862e0c0c9815d020a16441d541058b523e0a080c00f007201dc24c848f0972207c3a9801f24e22ef4078c8a1033d01de2478043003e2c4459988b503d61d4c59d881f0e0e4c7459a80770976402c1e48465166215c46ff81e5057a0d441a9874705862b7c8eb855080ef109c908403980ee003c2478043007203c46178457199e450c080876720ce109c31d410188ae333c00f8c6b10a6022c1ef843304a2450a078c03908ca116423380f119b6393466440f1803e03c43b3906708ae30c466e8a05084e337a078c89d24e202ce7268c6c8073123c00f80f1093212e440e881f10461e7c3a9879b0e4e00e463589a919a62f7461782ed10a64a0c0e588f70116025404780ff0ee6246466b805507be115c21384ad211a1c746678cd5078a16443c987f50b6a07b42fb821b02ba454a01cc4990972208c393881f0e2a1e6c3a9801f24e231c45de896307720bc432f819f039623dc082808b011e1dcc48c8c75000a0f7c22b8427095a42341d3877f18da31cc1e28591064216d40f685f70aaa00e203bc00f091e010c08080771666334c1398cd70166330c7268ccf228604c615e805c8167117c1e58ccf1b7e1e4203bc101041e003c24780d10086007c232845908ce04c424c807704e60f7c0af8e4d18da2f7c66f89b119ba0bb493887670ea61dc48359067103e49ec90491c5097616e42db85f10bde02cc15e8c9c82bf22746628753102501de24c846708b2083c00f8c7117c6234417692710ece41ac7028ce924f601dc904413196621d7c59a4101841e003c24780d10086007c07884990972207440f906b0ea6040463589a917ba214c941809501fe04c2080c00f091e007c02180f1093212e440f8753103a41ac10780d124e22ef44b1865f033e04040828131902209cc45540f1966622d413687532422207c805400f854e003a057c0f10d8a0bac24784990b8646f43e092e7025641ac83389bd020603fc04784bf026e1b8421e80af115a469a078c89701970bac0e14077a0ce015436286e30dc214ac065806900ee0a641338764819707340e7834880ef1b1414c806904ca046a007c0cb1efa03c4007824f00ee2ff40ba842703bd01de1758131093241ac83384bf25ca1b8c21e85b5141e2fd2007c0cb01e23df4175849901a2093c0f8800f13fa09cc62585c30f821f0c20e92e720d6168c08184bf026e023c00287ef07aa117c0ba8d06801f093c175848f093203442e187c10f861f2420e92e720d61e7c3a987fb07920f2c08180ff097e04dc09580550106022c1398249039612b41e285b5043605340078717229e1cc403b842701e6095c15c81bf02be469c9438cb482bf053420a81850d8e1b240af8d3a8493254c2b041f1819603c412782eb01a207c468a86c50492094c625424993fa0bac2478499041e170c3e087c320d61d4c25f81370252092409541f181963df4078824f05d6123c24c80d10b861f043e1841d25ce41ac3a983c9020603fc25f81370256022c0f88561041e0b2422b8d2304a3278407941f19042281a078cf7d003e03c45e0845908ca2f0c7268bbe81e33df42478499003e36f425d83c904a203c464183cb18ee3934213857318fd03c6068845908ca07c4232845905d6123c24c85c301e21f043e187c70f964b9c0e5906b0f3e1d4c393841b0202) (ReplayFast.packedGroup 6 0x339c835842724f633a202ec48f0072003c0528043011e017457680b514e60f440dc405d811e1bac2478039001e029439480b1084e0174044809501d62acc2308918812b0f7c05b405d8162109c256800f014a1ca404786eb0072010c527805d166a2cec05684ef1662208c1e580948163003c0528729011e1bac24780390086484405880b501d62ad47748a9d0b7e0af455940b58dd602941ef80ad016e2464202895b0d4902c60528a4f017e02d2047c039001e0294021801f011e2bb45de8bdd24e207ac3b38be520d6109c93d8be6811f123c01c800f014a010c00f87290162023c5278aab0c6607ac3b38ab320d6109c33c408f803e010c0078039091e029439480b1017e02f4256842704da126406583cb011e354c3b3408f891e49c444e8cd5011e24642308cce8197123c0dc40bd803e484405a81370eea1de43a987a3115600a405740b5960205bc59e40b1814a2a345888c6b017e12641dc81cb123241dc2338c75084e31ca057c3b924e230ba056c3df02ea02da04ac55307be1fa439385fb0bfa16d42c883bf077a0d041908386811f13c412c4039808612cc0a382eb001e02948e682a705d6003c021801f017e00e457b8ae915ce0c3497387c1020e0f7c8338af1140a02dc0448afa807302fc24780a5008600e40478427061e1f043e187c70f921e7c3a987e90ff647a4938808b012a2d8c5a7928712162d5a04ac3df091e02941d38321016a2d445829287039608745a585b5133a3dfc59f8341079611ac3f5408f891e010c00f8b1b0772072c2e184270f821f2458e879f0ff64a1c10e8b170b6a1bac4ce8b1504d62c4a01cc48f0086007c2e187c10f861f2483387530ff647a4045808f053e263437592f5007212e40848105140a2c1a047cb1b163e28141dc40558b521bf431340378292260a007c0430966051c0078da5006d003e0218095242200dc007848f011e1bac0b18055091e1a9425c881f0ea603c204ecb3d091e4c3c59d85bf0dd62cd204ac2a7006d023e007930f006d00e697a803916b501561fa923a807308645a440378072003c01b805502021bac66d4055806e00e4007805501fe0f7c256890b1e620f041e28bdf0bc2117c0578bda80ab00dc04a80550072003c04783df095a242c79883c1078a1784057816b0d49023e04e86eb011d02761ef8172811f123c068808f198a337c47980ca811f02743524037801e025402a84990072034424784b9103a207c8358753006e067c047808b0dd60f7c84684f919b621c4650859f0266126425c881d186a419c674810312b606ca01bc499091e12e440f8753003e248c5de8bad10a64a0c01b89190ee602b405e408f80aa126424784b9103e1d4c007819f0116023c1ef908d09f212b4073408f81a20154047800f0932123c25c881f0ea6067c045898d10461c9c04a803907be42342c8810312b602c2047c499091e12e447b808e820745f427d8876815f0f7c44640958072003c04a80af0202184466d410188c2117c6738183199102be04a8039001e02bc13980ff891e1bac5ef816308be060c5ed40af812a015401c800f04e612cc07f870f0dd61a9419683f1073210ac3da80ae81ff083c06881830dd6032c04ec2bd0139032e247849919be331404781d8813b117c6668ee919310256139809c811f20748359209103e1d4c24782f10cbe067c04a808e813b0344007803900aa083c04e848f093212e440f8753103a41ac00f8c71138233a44299283020603fc408409d891e126425c881f0ea6207410780d1003e032c04e8bbc81970f7c4118727103e1d4c40e906b091e083c06882f10cbe067c01b808b13da423427c8591015e256c0589209011f03dc04740b199d6107c66640af890a12241eb409d85de214c941810301fe2f9c047d06b0d8a26f440840558072003c0218aed00aa017602e8b01011e2cf44858b3508c205ac59d408f891e2ce4502911911020f2c3a98b310356067a02ec273167248441ef805d07962cc419689ed130637d41c9809d0b3e4774446867e80bb123c25d881f0ea6067c48b808b166a27b422f8b3080ab010c01c848f16722bb40078055160223dc59e84ad07be242c1e28b350b6a13bc40f88230ea61c9c0cf808b13da42340b58b310b222cec1e585f480ab09cc0218aed003e2c4459c848f242212e440f8753033e022c1ef89ed074e2cc43a383cb000605741238ade8073003c01c808f00aa0bac24791bd23d2022c4f6815e80ab003c01c805500ba023c00f80af05d6007c05883df0c22314c64585c30f86168c04590f702d6053a058c01f016215dc1ef84ad1e620f041e285e1111a117c0658130815f04043088c53191602bc690410188be02c41ef810102e70cb44c1839309f645f48ee41019a0202bc620408f80ba015401c800f011e05cc0c282e503220cb41f88df502020e4a0c8c90b17d506160b9846108be0f7c2568f3107820f142f0888d02d62fc20b9c2eb093206140b983f123d630141648bb282e70bac24c82e502e50616175849908be05cc19683f1072627b41a7803b02eb10148ee417383222eba047c00f0072015424785c30f861d4c8f4808b0f8241ac20e83cb07920bac24c808f21ee0e9c164833902e605d4256908d01cf0f142ee80e71f6905d63758cf682e70e9c19c90f7097e1264230887102e605ac5c7908d02aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec1248093130603c41bc824f076a037469a874f0cca03fa04cc0a50632024c0f08099106216441e483cf074a0eac12783310109107629081b1027e0c64048822f05da17ac1cd8185083a098c15e829e883b1b140e587bd08ee1dba1b4c41306d23aba20ac0031f5238e473b441382a210441bf83671d4110461c183810e5505460a88e7b070a0dbc80e43fb8cda1cf2105c2f70b42082a18dd0bd20fe1b6a080c10114b2050418d410182020c6c558841115b60fec56c9303249e253400086651e962b121fdc31b0e1207e418d41019562104456d83fb15b204449618100882323ec18d43fb822240e418d43f5a00e36e2163c24b0e12339a10ec2cb058e237c10e43f187e24c6c74243f18b0e0dec1b78fbc87db0fb408443e5828229221eac08909150f4e1f088b087a31c2c43343cd9306266a170c3db0946223c27d83c485ab0f6c8b681fc840b006c43c888e804301ac01082e105aa025c2c8820525110f2e09084870912048c0158063089d0f0e17581bf04ee02443b4821a86f30f2407840679036019c44c41c18af6443c33d413186f21f3485382fe822304440988b1a822304440e0422388021284465848a838307e41114007800e07021dec0070e450ee6003932a874f001c89943a1800e16221cdc00710a10e1e0038ba086eb001c779408d800e0232037c00700dd0d8e00387ac86b3001c5504351800e2a1a1a4c00717690c8e0038b08863f001c1e9431b800e2b4a18cc007155d0bfe003846c85cb001c23742dd800e11ca16dc00708e90b660038d04859b001c61342a9800e319a153c00719510a7e0038c9e8533001c65e4295800e32fa148c00719d90a160038ac28503001c5a6427f800e32c213ec00719a109ee0038c4884ef001c6874273800e3442136c00719e109ae0038cd884cf001c68d4265800e346212cc0071685095e0038b5e84a7001c5ae4251800e295a127c007198d092e0038ce08493001c6714247800e2f12122c0071529090e0038c80845f001c6374223800e323a10dc007192108660038c928427001c53c4201800e2f520ffc00717c107ce0038c0683e3001c5fb41ef800e30220f6c00716ed07ae0038b7483cb001c5be41e3800e2e1a0efc007174907660038b96839f001c53341cd800e2e420e1c007174506fe0038ad48373001c62841b3800e31620d8c007186506ae0038c5a832f001c6864193800e32ea0c8c0071a4906160038ce48307001c6934175800e2b5a0b9c00718b905be0038c0a82d7001c67c4165800e33f20b1c00719f5057e0038aba829f001c63c4137800e30fa099c00717d904c60038141191d04460038c8f02221bfc64b41118dba001c6388c9710d6323a084c709098d00660038018820b001c0a2801881ff1c9408740fb8bfe36c2074c11102ca03a44ca8377202503a61c18a6481cf001c5f08f1f18dd02fe0038d32816f128c2454091800e024203dc35d00f502be2318de0813f19cc05f4043893a213200fc007011a2aba003c09f0c2e001a007cee91539001e0078007062e03ea003c01f01d2041406880070086039a003c0b7091e125c07d800707a212ec40f8753015e125c38f4043816e03ec0038043189503a607f80e9020b042400740ff813e039a074c0b701f6001c04f80431505007e05b801f18c2007c05b80fb091e12bc003811f001e027c49380e9151612541e884bb103e1d4c07f40f1874a0cec02e40b781e2034407d8007016e48843e18753001e03a407d84af000e047c24780fe816f003c07d80b7000e0c5c068800f124e0414084c01f096607ca082c48f13e6010c66940f1816e027c0078927091e16fc07d8497000e03c417382c9062e249c56c8043256a2b12078c09f001e2acc95a809f001e249c0218aaa816f03ec003800f013e02dc08482e7124e1254074801f091e041438f90f901e2229c69140b7816e003c084c0fb003e12cc9559091062e083205bc0fb000e027c0078927003e200405b4105803e010c5644101856a2a8a078c01f1a2a003c22c8926803f007c29080fa803f027c2e5800f099e027c00790e9020203c4084800f01e2249c84880e30c7e0414689801f12c104160788927059a2b1c0828860821333540079271124e04163a9821281e3027c07880fb001e0406074800881ff133442940f1813e039c23084ef237203ec07f80e7091e09e4943881f0ea603c41e891ef03d6334a07fc0e704f23af440f875301e2003c411875101f610cc2d540fb813e43a2078c6331555039e493800e816f02dc66b40e5895e032e96581fe817f13b456e40bd8b5e167c2ce40b788b2258204fc09f001d02d6204921881630bdc46a827f05ee279a056c2ef10d90176257805c813b0bec49540958242195a047c3b91835022607d827680ef047c17f405d823e1df202ac55f0005010e98e92b1103d00e6416828a803f11642308d12802f174433f8186801f010c874805d091e00e40078077016a029400f8089002e17541ee917101ca015200bc017011d02261ee80a5002e02c203bc00f00ba00e40218077012a022404e408f891e02b404740b18b52123c93d89190eea1eac3a99281033d02b666b81eb19d5023e635820118e501762478039001e0294021801f00ba2f8c59c8c710932023c66986eb016a336c55890ad08be118466484d119cd023e93881eb0ece) (ReplayFast.packedGroup 6 0x1bf40ba82eb0325065e00c831905d606fc1ac80ff03660a1487f824504c6065c00c823d01d619b4829821504a106ce07f92a50c7e00641ac81b31aa2187c12241b386320bac0df8359032f05d40c9d2c3030609420c8c01906b2006411a824504c61c1c00c930f254a38dc1424183863205d41d391f302d7126c006800082b706ec13940ff8032040407f8091022103fe00c823b04ca040407f819302b60644105824b0332060a0adc01904760994080808d01fe064c336815b032e08243e28725036618fc36586a908c6260c0b541b38032040411d826501fe064c12586f104a61a6c1cd820909621f0c0ad8197212208ac0f981fb036508ee00c81010496024408882e706161f0c3a992710dd6065a105c6fb01190826187824a83f70b9c10440ff81fe006408040ff81fe058615e839a81ff092c00c8101011a0ad415c811105ce0c3c3e1875324e2065c6f180eb03f6094c08f84b100b203fc0d9816105ee07cc104c0930b4505860d9810102c21b6c848859106c60dd44214161814a023436590eb075a0e9404583a881ff12c40b0822b12621b3407f41fb82020bf4021849d236a06cc052861d095a179c1e380b1257e0f1412f82d32185078e78d85f31e3905460a8841308220da474f40c381862e9a0cac4db0639055e8c38f5e82631a4c42c9112818704440ae8c0c816b49a40754069861e098c6d587c108f601a204ec00d01d501de5fd815d1909018629791a0805f13147bf401f811e49c413d400d8282003200ac4190261003600f8077214600bc00a8007027e0bac006824504360864154839b0cd645c48f9808b008f11dc6d5400d80ee00bc00a811f001a4744023400d80ee428c0038521001a01840d582cd139209ea030c2eb061601843e192b104fd0186175830b0f821f0c6bf875300c100368518015000e003425591731e9a0d5489b843080ef428c003802f0956047c86e844e803f04fc003802f002a003400f8319045e09241cd9235089e09f415c81e3050e0c5c0ff4061a4e209da00fc2eb005e0054003813f001a047c18587c30ea601841229271003d01861cd83dd23f9011e17582190ed209ca017c13f01220c6415a8521002a001c09f8359074e00bc052805c805f04fc003801502ea06fc290819506a1005609f852100b223744bf82ed014a199402e805911ba25fc0068007023e0054017823b08920824023402f805e0714255801512fe016446e800d000e047c2248f4d07e2011e0b1814f054e2724148402f80b2237400382c4802b047c09f800700b2237404e897f117a00bc046400d800e04fc290801500b223744bf868300c2050405280c301921994176805d058a011c1a59219117a102403b800d21be01144a3838f0b3a071c105825a80bb024415f835106b20ee417589ae808f017419d811f027e001c00a805911ba0504290809d058a0174023897f00c21a0c8f7808d067a1914331909104b6071a02ec0150606055c8ec82d10636017402c409d837e0d6412289c9003f08ec14240158282001c09f85210956027400a80b52146007c18c8351037e0d641d38175032b0bac18387c120ce383c36f81950201007e003809d008a45c41cd4015a432486c19b8407003e0ad40ac80150735056620e8318803f0d2c22986550a7247e41f1839b0e1e007c0808351037e0d640ba906110dd02d62558521027e001c05a815907760ecc0fd444f845e107e14f827d139209220fdc4ab0a4204fc003815906aa027402281fb22920eac20388930272096c1cd870f074e40020acc4530caa14fc7bf889507920e6c1a881bf02020d640ba815902bd02d604e800709560ad405a92e11e9a114c203868f008a0cf433182c122e21c3c36940b5813a01141aa83b3016a101c161c2c1075502d6255925308a10276003841f02a6102405a92e106aa027444591950585107e00384ab21463ca4167841f08831bac18d441f8696486c8f590db0ca90b0e44590470b060cfa072c31701c90b062d78840818f1d4c9388290800f001c0a084ab22e60b0416180c703bf078c0f6894d03b1031e0038141107612ac8b982c30a421d8416082bd027e031c0ef841d848a253414241df857a001c0a08521027e0b041618761095645cc41d80c703d60de40ef808f129a09ea1bcc3bd129a0a420f5c2a9129a09fa0efc2c30a421d8409f909d04aa229c12e40c783620c64117829f049e09f40c08073020e397a003c2c30a421d8416082bd23ee04fc33286b70d72050420f800703be4af406381b1053e093c0c08938818f4af4161876105820af4063813701d2471c2a841df8a4204fc15e82c3058219940a08379083d031e95e841c800f19940f181eb03ca001c0f681df05d6488406387c0883b1074154894d0dd609fa20ec181083a24e41de441f863209141a88359039e10761738309248619221bcc6b707ba0232176c2ed027e0c62176c091045e14840d884ab120e47dc124886504fa272493886e5053e1d9c16582610d1a1e7c42b41fb823e112c3ae40ffa57e194c44f4099827e14840d8841d01fe0a7c02c8319012208bc13181cb01260bb4052809908f621f40fd87b70e96379207fc41d023e04fc29081b1095e072c02c8099092209f47da80ff029207462d781d081ff04fc2f5801f0632047c20e80590a4206c40e58099092209f411d80eb014a)) (q (ReplayFast.packedGroup 6 0x1bac0148cef018e2afc7628029016a037c4028bf281bf037c05a830101f1037e01480b5021e037c63e82f710de4aac2d987c3098a1d4c9388cef116604da06fc029016a043c0e9901919de124495585b309b236ac26282f3067e496a014c0df016a031c01480cb9ff60fcc2d48d4d0e164a9425180ca805300a405a886b168904ce1ed82d5075608143264079a12216cc17b8079075500a601482eb061a1f04833815880f30e9405090eb063500a606380b5005221ac5284029816a0bac18687c1200e0bac18687c30ea61f0483380b500f247a48a6802905d60c343e18753016a01e48f48491167e0f6c25187c70ea21f0483380c70b6a0f1405280dd0bde002c8e8815301d501e6045809303fa16cc577402980f204cc570852116e216ec0a78b6b05d2170c0e587c1052e1e7c06092990051053e03c813315c214845b880c70bd60974175830d05921f0c23b875323d2022c2384079818e02d4175813310de1f043e190670ea6053c0ac8a5115de14949098b3f08ee0b243718b030b6a1ba40ed807901d61acc87180c10576045a03cd07306aa01e20acc0b507b6128c063809d016a054e8718109022d053e43787c120ce031c05a88ff0b66045c87180eb029e02840fe414f816a4aac26285b305ee04de22083a482670bac48980b481bf050405a40c7828a02d600c815f018e0ef4173830d0f821f0c82f906b03f6124409b829101be030429086eb016a03aa06fc01902be031c1de82e703c20c343e1905f09220a440fd813708ee037c3eb861d0bce14840a4865d067209641d68429236a006c052867c81bf00640af80c702ca037c1cd905f09220a4437580eb0332053a06fc01902be031c1de816501ce045c9818ec504da1bac14840c780320ef409982f701be059406380e7022e4c0c910826d0f861d4c8bb927105224afc32984e6818f00641de82e702be0e6c18687c3256a031a06fc13300320ef417380df04b20c243e1875324e20a44071c00d0011037e09980e3026e00640af83bd05ce02444268477093a37f413686eb01bd038e17b8019077a0b9c27f811701c603fc18387c10f861f1483587530e4a16cc8489271126218fc1488079257e194c37685e3117207341c380eb1e4a1a9c33288691a6a09620a7c2bd018104c624f90670dc2438c3328f4b01d5045e0988117157904c60a78d031996058c175813119fe0c343e087c3200e1d4c5a3852118860b2423b921323d22fc404593208263058c0988b4702a63fec5f841539996053c68183f502c5053e47d8162826305040b14117828a058a087c1650282333467b8165169212740a282eb157e2134838886f188a02943e1875309460f6c1e0864d0bbe179443c8011022a33bc08786f6822b01e4848801b09f2358c1eb410f89224b5a073c5eb057a4a1400940e59cae10f472840df829e041c14840c199320a9c06087dd19590306153869b01822f3c06f86ff195e0c3c3e0906721c6329c15386ff195e0bdc26285b32122401c0fe83a51646028428d811f0636406447c40df81824aac5e740c1854e07e415386ff195e170c3e0906721c6329c06f8b23018246b443f91c481bf0a9c37f8caf0b861f0483390e3001a329a060c3db054d02d64388258815f03140ea405d804e0e92024c091000f051c18c82eb000e02bc0c18007015e012416281cf06b20c6405a87c10f3e016405280bf06a201740c0821e817f033402c40b590de0c62024c0af06320bac0038183057e02bc003800d063206fc1ac824501ca17ac4e4828509620bac08f80010cda04540af80590092477442784050c7e05c412d822d038a353c3fc80c0809309141ac8319037e039400080590cda0bac08a815f13920a1418184b1048a0d64175811f07aa411c43981c900d2022c0248152815f0ae400381bf039e0ad412280af016a3be41a18001055626fc14285190f52097c09840af856a02bc05ac17502d6091418c82eb000e06fc0ac9303016a47ca057c2b5048a073c0038319037e0164057866505561a3400089bf050a09c437e80ff061e1f143928f25021e18fc0af8431238e0cd419980c1055a097414540af85f606fc69a873f0562062c13086e5050a378c00083bb0dfa16d40e78319037e03fc2aa830f0f8e1f1439387250bee17ec2c883c90db6239c31f80af02bd001e0a380bf057a133c0ba835906320bac00340bf817e35a41a840bf828e037c94f817502d602fc07f821305e20b2418c40df86b2084c0a3842702ea0c642e187c1001a419c3598000817f0af42f58190800f418c359800701d502b6385831080e70bbc175822e802703fc0c880e521a216a40688091015a039c0be8707114e38445b68117254a02fc16782d302ee18fc32783070f861d4c0ad81930276076c02885650c420f241f7801303da07646a881e48027034405f83070f8e1e5c3a887c10f5e07ac1bc807301be03840528f29047e03ac0bf85470ce206bc009829d03d2098c123419383be09540ce86bf051505f604882c481cf024407340ad812202b4073d30f058902b6117829f04c609f422780ad114e039a072c19101fe064c6c280e4817f02fc177822e81cb047c2d480d1062e12bc00683dd22e211f407292cb22fe485400d8045254a4ba443c87db0c1605f448d417382e607ec0b74193a1a2064600c835901fe0c640c881bf032e) (q (ReplayFast.packedGroup 6 0x3d747af806f1eae0e2400180392166077c03d873522ba203441e81ed03ba106c2f981571eca08f47b040399cd63c5401881c31eb23c9c0278f5d04122024407807f0e72226401c807a83bf06940ef40398526069401c406d883201b20f9d2510e661fcc10a41eb871607960298f588387014c735406d83da429c0f9405b8d36016c8598f2680b73d740df805b1cd610cc036405b9eba06fc7af86a11ece016c2198f5d1cd63d7c0298f590a8a070c3518f691eca1bfc3ad41c39cd6014c7ac84331ebe3d740c181c3038e0ae43ed869507c214842f3892f0006055c11d41c39cd6014c7ac8f5f0386077e40a828a83873d74793843700a63d640c181df05563d3c1be81c31eae0e2400141df96fe044c0a08ae483870a4c15a814124f22e2c5bc8ae50f260b9c8ae925101ae41c202dcf5d1e4e10ec7ac85451ebe10cc0e186a31ed23d9487a86af234a3d8c1498f4f0a461b2c02d828b1ec2465c27b85ed0f1620dc10f41c39eba3c9c21d8f5903860aac3ed82990a42044c12b41c3838e0a2c0e1406d9e4e013c0298f5907163d5c01a838d000614ec7ae8f15083201b40ef8f650fbe1f6439c927d01ae3da477b80ef07763d847b185ef0da9077e35c86310ac6143c87285c900a101b67ae81a50572165c8a88f6480a73d740d98f5d04e20d04036805304a602d2029c06d03be06940f280531eca455c0a2825101d5014e02981ea84a713147b441df80a63c54018807b0e5e44247ae8f270876077a0dad3170e9101b67b4805300da3d5c0f281b51eca07ae7ae81eb08363c520f5cf5d0426202488481de836b1adc1a08f5d0a3609942078213101244240f585270a5a14d47af8f631e9e0e3c12981b484cb18c413641e580a60d047ae8f6708723dac3f2873904ca034493e80311e2901b61a08f5d06420e4c0f283f900da3d9c21c826588a603aa036c34106420e547ae806d0d361ac47b284170fbe429c0f6406d86820c841ca8539072607941fb803500a63d746d78265034a15bc2cb807b1eca1cbc39a86312212203402882750d7607ac1098f4f0a5a103c7b186630b16163417a806d055e413a13ac2711eb909961a08321072a3d748ab8f65082e1f7c3ea880d050107961a08321072a00d40298f5d03ca1f3c3ea87d92212203439c8f6b00f649f47b381a50a72099413a90e51eca105c140c271042509d61a08321072a3d74884839300a618147b1852d03d609c621d8f2684cb15c435a808c83cb0d0419083951eba1f7c7b281e50d361ac41d08f6683cb0d0419083951eba1f7c7b2839303ca069412c826484db031c33142658a1e3d742bd91571ece10e47b587e1101a084c20780c7245507967ae87df1eca00d4029807b0e5e44247b58f671ed207940ef852d0866445a11ec58b047909761ef800684b318647b4425582621f02129c1bd016909461fb80ac849f1bfc0be88c08197094412780cb05010946599828104a223ec5a94251850209440a28a5284a32d3c1288af10b861f1c3a887c120ce0a04251905f012611dc37185b50c9a029406e81d507da26045a890e316950946175828105ee0c342d988ff0f821f0c1ed81fd074a2d4483387530116028418d90e323d22d2c23b8980849f0514140424b8d0e0b02122c17d206508fe2888718847b14fc03e423b96c6339c07f84a31f5a0bac07f830d0f82401c37f8d2a83b704040ed817d14d108d6531924f14d508c6117821b1ef20862115c1d9037e0b6210fc35d0ab908561ae831e84270d7417f420986ba0b72102c35d065107ce1ae832483db0d7416d41eb86ba0d1a0f2c35d0689077e1ae845483bb0d74264402986f600a20edc557005101c6038802883b311a401441d5879e00a20e7c377005107361c08028837f118c01441bb88b600a20dbc371005106ce1b78028835f0db4014419d86d600a20cbc3670051064e1b2802883230d84014418b86be00a20c1c385005106061c1802882ff0dfc014417d8aa600a2030c27524a9015e02b806082ef13cc0634175a072031a0b8c05700c21e3c15282170a5e16142e3416b8a8222320b2c2f90461058e1b9802882bf041412e406d8db201b436940cf894e0efc1ab8deb03ba033a0adc70f02b317ac0094153887e10ec21c8f3e82a314e4918414f9e6e10fc21e8fd8826f102c1264117836e1f4208acf031d0e035c7ef410f8ca630a2074c0e9073200a2081c0290b0203a207cc103049a45f206fc719113615e2063c0190091027e04f80008183244409c40b5872e0544014c029049e02d447d8ccc816b037c01480c1016a031c5988117049e2aa407c870b098a33246bd8c2d09461bac66286691cea02941e0864d0bca177c08a887881f300a40fc824e818300a412780c102822cc206fc0290282093a060c0290182331405a8aa91986124412780df199235ec61683db200e1d9c909889d17b60bd40e985b305e604da06fc4a11201031e01487dd049d0306014824f018222043ba88ce818300a466180c701821d4c15a889c818f0ffc24f8029049e19c443881130b621ddc2da90ab088e0d0437440b5805205141274029816a051401480df157e031c622810f016a00345a482eb10de21343e184770ea61e6c8f489330b2200a406f8abf018e31142d98bf305d2024c89740df91f602d2063c0c707b602d2063c0c7098202d2063c029021e) (ReplayFast.packedGroup 6 0x16e1ed8db110761e640fc405782ba005202ace8f01ae3f9a029c0c5016e04dc374404d86aa0302020c3a30c1a03a201fceb51d7606bc7514039849226fc13e403587f62dfc3388ba8806700d401c853b007e01341d980330ec60ebc1d882390082396c7458e731cca085c0298055035606e435c843d1d1d015669f83e707d2122c0758403087a3a3c35c869705720472029ce5b1d1639cc10b823900a606ec32681b8808300a402083b10a761d8c1d98e790d82186407a81a50af2460c7e484f51dfa3f1c7e28f931e6a161410b8171031a1b740ca8fca808300a402b86b90082016c1f587a501d501061d883b30c9900ce01c804d076600fc29d8035002a0ec40208029006601541ee864d00b7023412e405787ba016a02ac53b0d82186407a9183085d00ce01983b1076614ec0a580551cf21b0430c80f5034a06f42bc91831f9208e47c984f51dfa3f1c7e2852f042e015c2c28c4d0f1a1e043b5864302d101561d883b300a9016e8c18fcc80ab19347e6839f1c460972020c0411cfe14441ee805b0af1010621980411cc1014e74580531cb501060208e8880a708e4739821700b63132020c4190082140c172880b216a0caa026c03f007200540338055039a3a2402f80531a7e144429d86c10afe08fc0d28e8b05120134729405f80ce144401c853b00bd01560338511007214ec02a805f904e017c02986c101be15fc6d282b902b5017e32681f90d8208fa02ac015007e019c28880390a7600d402a855f040e014c3608579015a07ba02acddb00ce1444026c045104900fe01c853b006a16442868097007e01542bc860d009a017c25380c080cf019c0e681631cfd019e74180291f7d017e92b8266809b14ec28685790bfe183421981bb104e495c8be804d04ee0e8c2154055807200fc3608052807f143429d860f024a3b6201cc055007206cc0c88e7f073a00e40d98055032239fc1cf8035002a3a24103803f00b71b04748403f8366064473f839f1ca607a4288855b1d1614b401f909b0af21604747853d034a10e4739816700be0e4201cc05500723a0201fc3e703dd00e60148fbd006a0e740148fbd073e081c2828fdb0d8213140f74035802a052c34d8035007206940de805500b600fc0d980291fb23e547de8533073e156c7698fd7073a3f54282850302ce1614303877f0cce1c4a01fc05503b21a6c7398e811d1e00fc73f839f0ab6394c7458067073a3a22033c53500be052c28181670b0a1dfc3c589370cce465a02dc055037e1a6c00a87f100b639cc7408e8900be14d40c88e7f073e394c1c8816680b71a6c29c81b300523ef442e914480ab015474181b31f9d01560cb81cd1d01014e74881cd1fd1013613480f3000d00e601c81cd03663f3c73c8fda80733a040cb8038806b1a6c01a91db009a07340148fbf1cf23f32026ce7f02c600e67418e791d2100d629d869b002a06940de80351ce600e473f81630082142474183b31cb601342bc850d0a1e3a24746805307623a2a029c14b0a5e015c2c2878d0f2a19048dd404d8c323a4201ccd3f0d36460c28885eb009a0e8c0228e89067e014c72d80391d1608fc748404d8d3601347419183037e394c02a83bb1d160a24744860d1d2101567298e5b04d203cc04180070002141c745823f062101368c1839f0766156c3078e531cb63a2c744816720fa015a01ac1bd034a1a6c0e68029006a01347c98f970c32460a026c1a5037a00d401481cd009a3efc29d861901ea3f2434f8fcb0d36375c29d86190af2136c15c844b0d2d013600a853b0d36460c288823f0bd618643068fe31bb63f842c28503009a011419f80531dfe015c3c687410b29014e8e88826809b00547f085031fc61614297869b02963b5402a81670c0e1dfc14988470e2618ac33385c123ca3f9a01ac029039a1a6c00a8fcd1fd23e848c1839f0766156c3078edd006a3c2201cc58500ae14bc10b8220806b0134398872f0f021e2c0b380571ff100567ae8e6b00721a6c00a8183039a06cc0148f5f00063d647ab853b04b2451200ac0151cd6013c79340159cd600547af803503d63d5a01ac3211eba00e401a8f670d3e3d947b480151ebe39ac0298f59071a1b2c1d240359cd6079403380151ebe00e402d869b1cd63d746d7838b071a3d5c01a859700f63d9439a850f101a084c20782650982112c2b14067834a39ac0f280151ebe00e402d8e6b1eba0e2c7ab80671eca1f7c20b87d5101a084a033c0151ebe0e348ab8067098209442b14067802a3d7c29c86310a1e0144735838b1eae00d401c805b0d363d74132840f0426202c85a82050a0216647b0401580723d742a586a11ece019c0ef8f5d0072019c02d806d07123d5c00a8f1480db3d7401c86a31eca1a847b380671e4e15142a5805b0d3639ac074851b1e2a00c407b807b0e5e1cd403f880d0236084c149840f226e1304132406783ca39aa01cce6b1e4e013c7ae81c31eb23c5401880f70072060c0e680291ebe000c7ab839f076614447648ef70106034c0339085034a06f434c814d1e9d019e7358f5d0072060c7af80291eae0734001839f1d92070c7ac83b31dee034c78a8f271ece42cc03681a5037a019c14d8f4e80db39ac7ae803903063d7c0e680031cf23da201ccf151cd600c40e18f591eba00e41c5806d1ead00e67358f150062070c7ac8f27009e)))) (q (q (ReplayFast.packedGroup 6 0x21ca034c009003e03fc01c820b01c6002420f8049801202441174009a1a2007c06380ff011a034403980490df60c3c3e187c50ea61e6c392800d01d6148403482a90436023c066866d0012200c060824722ea024c0e58dfa80d30124868808d0df60c3c3e18753001a1484938808300d206ac13b81fb001207ba041c75324e21484006801f025e020c13f81fb00120802034c0c721a2007c024811f01fe03440468073061e00340758681011214843e28725060612c433680c122de033c0e480690116110c06440cf87b221cc17186cf22da264a066c0c70486047440080da8193023407f808b0126046c1a44049811a0344868800d01d612bc0638073061a1f0c3a9870f023e122c064821924e209cc10692b5080a215409e804881930c343e090670d66007c09780ff052a38fc290808280b73c1406b8fe48033050c1a58e4d0192033402d801901be07f416a8045034101f6881834f03e900be0178aab019609f403e87dd19a901f604981d50d12029413e817d1e8620d2017c14104f900662048748800f001c1ed82bd000e07e40178019002646ba021ceb11d6e05fc7544019805e040c008813f0032186c01091ae805f001c09f800d080e01f402c80190c3618340178db5019e0d540288511008501f6203810300fa02d407482b506aa01140cd81370d9e0eaa09bc1370db5040e003814d262e01f409f87090e16006415c8103063642f417b82d504be053c0ed81558dae054e0c1817f1d05053e7438fdf039a3faa0a6c96b235e052609181210055051630d804280fb001c03e93190802129c839842b21d60ae4114801280fb49dc3478007080225ac98c813f094e0f9c1d8844b20e610ac03e839f057226ec12f806a827f051400341378d96092a003c2bd0dd6001a00cc2b90b01001e00c8006826307340cb81631d25049601e8002817f08d452340378b0200cc84d4013802600dc70c81831a8900de0e6817f1a95004e05f8d46800f001c0098037073503f616092e881e329a43348a6a8133027400380f10e16040404c86ff061e1f0c3d387c10f3e049454d901901fa2b242488dab0116432c098817d03b20afc2c0825f1fd504c64ce8e4d066216d405280c522762a2a092c9090dd62b22078c1f9000d02665538007098205041e48a4d013204042e187c70e4e412c127409d800e29ec53980f1013a29d409286ff14f9027653d809d000229cc003813714fa406453792210f8204c40068a48826f088c00340f194e602740008a7b05d603c453a800714e612840a084c714920f240928a7d1df20264538810113920c2c53787c7216e1c9c2c88f8b057e297a092c007028229244a692c314de0ad453840f194e6001c87f8a6f0282088c5248a7d04aa488204eca73013a29bc53d800705ea03c453888a521aa29f2078c09d14de1bc452480f1033229f2078c30302ed027653d8007013a29c4336826320a60f9204eca7b000e4c0c4df8a7d14ea129437f85190cea0404263866524421f1439283e1018102661f383eb236d020e19182cd003f00dc15e813f000e0e6c00f85a921460f74078404982e6086201cc09903fd007e00f813f000e00dc0b0401f81060344009c04900e6051c00980e7024a007c01c809c803f004c0a38049000e01cc6b480e7024a0c1c3e18753003e49c40fd831703e10496118809c823b090c2928246802717ac01b801282370344024824700e607fc18487c30ea649c40f887c50e4a1f04833800d01d638fc0b786fb006e07bc100866d13da030202cc05900661c62087c153029d00a67e68e9100523fd207ac2cf1ccd019e033900d1d2a06cc801406780ce00a40c9901a80cf3a740c88ea48067071407a85110ade00cc0338fdc8067043c00c8032821f0fa4019c513038a14442b5856f0ada010c0198e851f82064c7e8810f000e0e6c4948146821f13147fa40f58792144428683a481bf0f6c1d240bf9c2a060470f40b198ca36a4635407f9e5639a40d38f32806b00d442d405d9e7a3ce40bf8f3a80b3180c2c0404380ce3f047ee81cf1d0900de00c82bd01be001c02480431bc603ac05f805900ba260c1968037021e074202ec4ad05fa017407f81d502fa0c3c3e387c50e4e1c942fd8dd90181017625682fd0542175444a868b24290166175821b03560c1c3e181fb016207ba021cd69000e0af402484ad01be0bac02c86650d1a1a14075805d129a09ec13b8043060e032c3e1811f03f607c40a482f72122110c31f8027132245d4115405d85d6086c121845d060e1f0c3e287530e4a14943548801048d016600382bd009212b406f82eb05fa0a8437c80ff078616d418787c30f8e1d4c393801f00b2090c24885250256091c04585b30756264c1e4807e80b3012400380df057a0c3c3e187530b6a12b493881fb03e20bdc2d990910c7e03d4065811f00b200348818443076a017207ac30f0f861e9c3a987c105d621340558477043a04ac045828281bf0af400c8049045e092406f826b0d1a12a46f1827d24e21b943b382cb04c21e7c42b80f39ad206c206fc2bd0032379c07f8049045e00e405881ff0132051a05fc0bf028d03060be81bf0d5502b600c8006810704fc003405f837e05f47f5403f816a131401f805f036606dc822407f82fa17ea037d2cd1a9901b637f83db0cea052416f815480bf3a8c81481832049) (q (ReplayFast.packedGroup 6 0x2d4075851102a2043a00ac0cd01e60694027806500aa008400a80c680430484035803b00410056082807b034a01540279205105a152405b8081065e0cc400a80b9081625ea00ac1a5009e481441682a305f200540e98872802b06940278081069603ac90280cd00ce1524077806500f6039c198832d016e03cc39b87d7105a0a8c02a82b5057a0054042840d046e031488181650d9e010408080c300b61b5c3518114808300540f1804100b61b5c08a86a3083601da020c09d00ae01045464085819a008c03080a3058502060d2804f240a20b400380f080f7069402780cd01de03a2033c04f022e03fa02ac04f240a019406680f3044e218c1128db4809f050439f8142806b0e4c033403182a63a140c08fdc804b00d4742854b020a04747fa83c9030203a4198808500aa3fcc34e8ff11e323cec012803101ee013c00a807b02961cc43c087170f1202040f080a30d963fb2042c3c9006a04640828017174e29a42f886d707763fba02ac1190a8a199401a8ff51bba037c02a844b0eb5015601a8e85023a06042a583c901d20cc406d8105212202fc36b80d9010a3b5a01ac0cd02a604641a5834f069a152c074832f006a041401080b701d6046c84880df01a6015431b869081a7036c21e84350d422e2c572817b16dd0156066815302320d2c1a7834d0a9603a4197803501e6046c00b86f5020a008406980eb01b63ffc74786a303e62e2c5728055112100d606681050042005c37a811b01e6036c88180510cc6037c16082b5031a1a444c98deb006a44ac02a8f0681a7041407580d322063ce406f843d0d223f9a069ce8301b604148948fe5171629a45728b9910de0bac6e3841b0f86034c6ae411d9fba02b47fa41198a961d3400f40ff82ee05e4024405d887a0172078c763028208cc0a140e781e610540018227031501fe0d4807f087a3ae47d881a71f0d038e29d803281a3024c60840bb81a202ec0b140b9827202e2067c10501d5024606d8a4e802f05c400b404185d201047bc8ac9137e2a6a020cac7129a2a6200bc0cf01ce046c07f801700820474074876301b604140718091023205540a281c7007203c20a2c9a10f6104662d68102812303fc00b81050082047404880eb0232051400980e902ce145c2cd83b702ae03940e681811fd5055e06c814f02fe3a1208cc0ff002e0414020811d0122004c07480eb02aa059c7ee85170b360edc08c817282ab005c0a2c6150205047608d860d0205010600b81890286180408d401781fe005c05a80e7023601640c2401781fe010407380168083041409980410235005e06d810501fe16b404d80a101e6055c00b81210056018c00980590789005e1d280f3003a005c24540f181e202fa07fc0ff03220514375811d02aa011404d8169a58a13c401f8357005505560678037031104760a28191019e05a437580db006e001c0c4851f01fe047421180cf020a45a4022801b258a47ec1e281a30c16150c145814f02aa06320b3c1670c490516067819102ae0514074419181fe238c3ac811c831b29a45238a6114c64b0c535405b80b63a32072c0e51ca9062e74181ad1fbd061607989b3028503c6078800082fb240c0814177819a0e9200ec103016e011419f84db09ae0074206417382e640f40c18eaa82e705fc0e68eb881df14ec066811b0d8203bc1374131824247c200fc01f026104ee29b8032803f04ec0d9801e82773a040d78e8682633fac74281b71fa10236046903680cf019c098806702763a5c0c58e9e8277019c0ce81cf200902e6028813b0171059e1dd826881f703fc15a80fb09ae14441c981730caa038c01940fb81f6114c29c82bf0af503ee07d80e302e503ee15a80ff01f614e432a40fb81fe11340b386031efd02f646d8032809b0bac185813d0f8100de01b804d01f605f2026c037017a004c05a80ff009902f601b80ff0c1a047201bc0ff018e02f40bb86c1006d05de05e80ff0026122c20382c106aa02d205ed2bd02ee03fc06386c10a1a137415c834b08a602f432a417d81fe02d40c280130916101c0be4185816a03a407f817706620d4c16081f5122105f61aa82c082ef23ac8fc4037806600dc4614019820a097a004c019001105ce0da800880a7014c004406d80da00220b8c3d1001105be16b8008826704cc004416992de00220b3d3170011058e88d8008816f02dc004416185aa00220aec3d30011056e47f800882b30b840044109821200220abd2570011053637b8008828f1c0c00441438dd200220a0c88f001104fe3868008827b401c004413789820022092c64d001104760f38008823707e4004410383fa002207fc4a1001103ce251800881c71c1400440df8dfe002206dc141001103461f48008819f0f9c00440cd87b60022064c7090011031e2638008815b131400440918986002201cc1a50071023e00484a306720f5a046cf491e4604948214089856e335a007c00f1569020e24e82eb132e0c2c6b587c302261d4c65b8bd90a4a2a9a039c00907b616bc3f6406987c20022024d0cb001100fe01f8008806716040198578807303a43d8828a80130024056401f83063f4a004c01f02b2002200fc01f21a1002600480d101e603440a380ff00120124046920f0d7a00e2024c009003e0a7c07f8039023e012413c807301a201a40c2800d095e03ac72381c907aa) (ReplayFast.packedGroup 6 0xc343e087c720ce1d4405c8af900ea025402f8477014a1b8c2da812481730034007802105d6002418687c30ea61f048338b67016a02ac0058ae5019a01e42d98ddb02060904045927f161902d6006802105d6018c18680cb0f8612443a9809523d22be404585b3020500060688000802f005c07140b3802e02f2057c0170275020e0828082805f0414017407981e601e2056c105026502ae0ea800081530454000407180e20002053c10502c1028e00b8158813f02a4000409d81e63ed204cc105002e08b204ad05f0001006e082801a812704148c74091820a4582047c1051a99021629280008103358c000407f802e462203ec105002e0a3203dc017230501de053800080eb024c000406f81560002036c0d5000101ae00b8ce880cf005c68a406581c2000202fc0dd0001016e06b800080ab005c669404d802e32ca023c01716c9011600b8b388083005c0884035802e2bda019c017020a096a007c021002e00345b18009009a34aa006c00d002e0b1c08d400d801a00840078001020a0bdc0b785b319d6040c0058d7b027a022c5c58c370ece390c6ce8ca302da3ba463980eb025a1bac66a400f804200345f2800f000201a409b8ceb00c604f47058cd4801f000400b8be50126075408d80cd01be33ac6bd813d0d1230dc3b380a50a4a049466a813b01d2004c02d400d80422cea000c0010013033409b4001801a000400783390a2a10c2000c017020a00d4066800b001a002408089830042366c019811f1a9a1bac00081bf15ba296c54c8a6905d615dc24d82c9154a390c544403381e604144c180cd0065003e08d80c9001d00d60828017001a04040108063002a16bc007401581e6041406680150067474403c8132802b005c70a82110bde17cc713813b1c3d003e006811b0d9610b400b81050012046c2d9809d05d21b2c00680cd0806101407c843106760314032400d81b60034007801501e6033401b81770206022c050809b006605740b440338012192c0654015820a03340048037020605840458db50b6a011c269400d820a2b240078009002a29f40198add0b8602643e18753001649c40068a6a806704140048175129a2a6a00ac10500122b2424885b3062a040a007c105001e2b2400080db14ba00540058a6b057e010200ac10500021274462800914fa0ba42e1817b1b8e1f0c08681130ea62a9c00a8819041e2522007c0db01e60414004811b019a000400780cb0066292408490910b66296c31f818e806704141748f790192296a007c1050012046c09e87c10b86003c064809c801f003c0798105019a042484885b302ee040c28d8045120600a405280c51cea025404f402981e603341e283c100fa0932007c01701e60414004813d0f82170c0008ee9019a002c084809d212216cc0bb81030a36061c8c48663057e0ad4530400d85662a6a004c0db020a003c55a8009000200845598a4f21c6359c44180a5215603cc082800d00d200840078ab500120004559866909360f141e0834101da2aac4c1859f00a9003608280170042003c55a800900022acc334810121c6220c39280c0801304140078ab5001a00240ae8a4e80130024006c0070019003e036800d819a041400681371569003608280cd0052003c075800d0dd600dc5278aab020605dc09e84910116240c3b3819f212229ca007c1050dba003c0484029820a024408286dd02ba003c0004015802e041412d8035000e03ac019801500be2a2200ac0f3000e03240848def002a00a202fc017020a0bac06d810114b61274164806d15b900ce00b810502021a6c0df805f1fea00cc29d8059028500d60798105002e01a4084809d05d2096c03780db026e0194011c0f3020a005c0348103016e05dc0b08187006a462401183cc80cb005c08280db006e03ac0ac80a51b8e29747bc8a5a80c701a4059405d81e620fa02dc0cd011d014e03480528033005c00c4057802e057a02ac06902d5014e00b81c0809f16cc4c14041820a2b2454d89bf02b62b7201dd033015a411201cc069257900d60828dc4805740d40c18ea88043032408d4015873a1b4c881851b091643ac210400b834a03cc066800b004200d4015801100c60d3c0928039003a041400a8030803b145c03a40158042046c005802b00c604941a78357034a03cc01a8015019a0eac9938da7003a023c89f4039819a03cc26d833f00263ed2015c1a501e6002c010802b069a0cbc1988017007204140af825f007613a40fa84b522063e7c057403b80a2224c6f5403980420694079800b006a00ac066801506620a2c01c828f212100d68ed813f064d00c6018814e805706940058021019a005c0828327002602dc28e802b075613e401b835b10f203ac271812508420cec33f91e3006a01740b9403580623faa015c0f3004206940058017064e005402280350516051428f809b026200aa01ac021008a002c06681a5002e0c9c00980b70a3a041400a932704be06a420a809b02fe00ac03f882f01d5008606680e9034a03bc005c00b0286050408d80cd034a00841d584f9009202d48b18ee5028e0cc402985e88043033401a80cd016a04140a080cd22d2011406d8017028603cc288853702a2443c2be86f3028e02dc0299189231e235c206400b8282046c06681a5024604840058591075605dc022802b018a02ec00b83cb02be))) (q (ReplayFast.packedGroup 5 0x1aa002c0ad019a050409288790022006c024814d0102027400e40038042000400580cd0dd600240598013000e00dc074803f016e040c053851f06aa112c203890301fa000c05580230082010c3238005009a26ac03340038002000c04680250d3a00aa012cf211e8e40ec01e803a8047073402d81811e1d006600a80010032167c097811b0d9e16440058069026e008c01980a30126021c04b80a5012227b401b80cf00ba12746b382e300520ae41824023804200640398069026e008c0318037004a049402982b90b6a033c15f8030804b00040348037019e127400580a51ace00a415c8001019e359c24e91b5011236a46524023803201cc0348023028604941a682c100c248fc0624023849a0184034874d01d20d3c1dd8331074612da00cc021025e002c0348137014e023c4c18177028204947268023069a01ec2da85df019e137c01882b90032009405440318002020c04489bf016100be01b8102805b00841a580fb0071005600a811a804f00040558244802b000401080cd005a009c06f85b3212201e40bb810312061bac06781bf002a3854035889100b6351a013c0210b6605dc198804f00e6424406f802d0016033401380a5005e0d2c1e5803901f623e2017c0cf093a00a4448800119ae11144df8ca5056631d2014d1b51719009e01085b30206026c0bb8331009e01cc84882f702820494014834d069e01fc0288149004e075c15f8d5b00ae0a3c07a402d8002008400586dd093e16cc17b909102ee040c28d80a1005a260c0ae80cf0cd2438c6b38883014a01bc8558141024a00a41a0807f01da009c15f8b72805b00042d98103014205dc84882f7019a0c6c03c86eb019e19a46b381bf1c5e029487a8124801f1244094902d0849003600b80af028500165ee8cd7005e0152000c0db00ea0034010811b0002001418587c10f8604f43a9800f1306040c045881901be345a007c075001a003c002830b0f8e1c9c010811b019a164401b804b019e371c052805b00da04942da85f70a9600b407480b707461fdc072400585d60032000c00d05d6003c0558075001a0c2c3e387270ea2012c081808b00be029409285b50bf603340108141002e00c4032807100ee1f0c3a987c120d6002c00081e10256049c23b847b026a26f4002877f0f1207da025c30b0f8e1c9c0668591006e17e406785b51b8e0294092400180ea0034007830b0f861f1c39387510ea61f0409e80cd0042012c09b8000809741ac05580cd0256049c02f806508ee11ec052806f00e204d44de8141024a03dc00b85b5013e00c42fd807d0f26060c0258fa680eb0084006800f05d602d4055800916ce) (q (ReplayFast.packedGroup 3 0x2c15f8ade801b000c009830f0f861d4c0068b5b002a2c7c80c80cb0022206200ac003061e00345ad87c30ea649c437580ca802721bc00087c120ce438c06786e108ee1f0c3a982eb0256004604580cd005d00360018001008e1f1439287c30ea6030403180cb010a117457d88011321001600280010006036c00680cb03b2009c0228491012a00d42d9909102fa03a2006c0010006036c37580cf037e009c02282eb026e000400180451ef2011a003c003000200840858202800b00840064003802a0064010811b00060014003814300b2026400f40078002008400180cf000a02946b381bf019a005c01381371122) (ReplayFast.packedGroup 2 0x36c00480cd0016001400091ed019d00060008003001600142198669000e2cf418787c30ea6018c0659271056a2c7a005c0cd00060004005800d000a1bac065802d06264864588832107fa0bbc3238107001d002e00680cd0002000c067800500c6032c4df8b110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37455 : (runProg 6 (evenMask 217) (s37455,get4 s37455 0) p37455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h64 h76 h80 h92 h96 h102 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s37455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R (R Z7687 u24 24) u64 64),(R u1 Z3 1)⟩,⟨Z1140,Z4662,Z1140,Z1140⟩,⟨(R u109 Z2110 109),Z5495,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2868,(R Z6566 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z194,Z3882,Z194,Z194⟩,⟨(R Z1328 u28 28),(R Z4815 u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2307 45),Z5633,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3032,(R (R Z6820 u24 24) u68 68),Z3032,Z3032⟩⟩,⟨⟨(R u14 Z466 14),Z4266,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1594 93),(R Z5224 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),Z5785,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3295,(R (R Z7111 u24 24) u108 108),Z3295,Z3295⟩⟩,⟨⟨Z941,Z4459,Z941,Z941⟩,⟨Z1836,Z5362,Z1836,Z1836⟩,⟨Z2679,Z6150,Z2679,Z2679⟩,⟨Z3489,(R Z7546 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,(R Z7775 u64 64),(R u65 Z27 65)⟩,⟨Z1175,Z4689,Z1175,Z1175⟩,⟨Z2158,(R Z5521 u96 96),Z2158,Z2158⟩,⟨Z2887,(R Z6631 u108 108),Z2887,Z2887⟩⟩,⟨⟨(R u102 Z292 102),(R Z4006 u96 96),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1385 u28 28) u31 31),Z4844,(R (R Z1385 u28 28) u31 31),(R (R Z1385 u28 28) u31 31)⟩,⟨(R u109 Z2409 109),(R Z5659 u96 96),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3060,(R Z6850 u68 68),Z3060,Z3060⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4322,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1712,(R Z5247 u96 96),Z1712,Z1712⟩,⟨Z2575,Z5859,Z2575,Z2575⟩,⟨Z3327,(R Z7266 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z986,Z4512,Z986,Z986⟩,⟨(R u102 Z1966 102),Z5408,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 Z2769 126),(R Z6254 u75 75),(R u126 Z2769 126),(R u126 Z2769 126)⟩,⟨Z3538,(R (R Z7577 u24 24) u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R Z7814 u64 64),(R u1 Z45 1)⟩,⟨Z1228,Z4726,Z1228,Z1228⟩,⟨Z2210,Z5547,Z2210,Z2210⟩,⟨Z2950,(R Z6670 u64 64),Z2950,Z2950⟩⟩,⟨⟨Z340,Z4038,Z340,Z340⟩,⟨(R u92 (R u76 Z1455 76) 92),Z4883,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u80 Z2470 80),Z5702,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u92 Z3096 92),(R (R Z6883 u64 64) u68 68),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4354,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1765,Z5271,Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R Z5990 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3382,(R (R (R Z7342 u24 24) u64 64) u75 75),Z3382,Z3382⟩⟩,⟨⟨Z1028,(R Z4537 u96 96),Z1028,Z1028⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5436,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R Z2808 u39 39),Z6394,(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3614,(R (R Z7645 u24 24) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3852,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,Z4787,Z1254,Z1254⟩,⟨Z2248,Z5583,Z2248,Z2248⟩,⟨(R u126 Z2991 126),(R (R (R Z6752 u24 24) u68 68) u74 74),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4226,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1496 93),Z5198,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),(R Z5743 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7029,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z901,Z4422,Z901,Z901⟩,⟨Z1820,Z5306,Z1820,Z1820⟩,⟨Z2653,Z6062,Z2653,Z2653⟩,⟨Z3427,(R Z7507 u24 24),Z3427,Z3427⟩⟩,⟨⟨Z1095,Z4572,Z1095,Z1095⟩,⟨(R u103 Z2061 103),(R Z5459 u96 96),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2830 103),(R Z6470 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3647,(R Z7662 u24 24),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3725,Z7738,(R u1 Z11 1)⟩,⟨Z1145,Z4670,Z1145,Z1145⟩,⟨(R u109 Z2122 109),Z5500,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2874,(R Z6575 u108 108),Z2874,Z2874⟩⟩,⟨⟨(R Z244 u101 101),Z3886,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u92 Z1335 92),Z4823,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2324 109),Z5638,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3042,(R (R Z6824 u24 24) u68 68),Z3042,Z3042⟩⟩,⟨⟨(R Z483 u12 12),Z4286,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64),Z5230,(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64)⟩,⟨(R u49 Z2532 49),Z5840,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u126 Z3302 126),(R (R Z7117 u24 24) u64 64),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z959,(R Z4470 u96 96),Z959,Z959⟩,⟨Z1845,(R Z5369 u96 96),Z1845,Z1845⟩,⟨(R u49 Z2693 49),(R Z6178 u74 74),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3496,(R Z7556 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R Z7786 u64 64),(R u65 Z31 65)⟩,⟨Z1182,Z4694,Z1182,Z1182⟩,⟨(R (R Z2183 u108 108) u110 110),Z5528,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z2891,(R Z6639 u108 108),Z2891,Z2891⟩⟩,⟨⟨Z305,Z4021,Z305,Z305⟩,⟨(R u92 Z1393 92),(R Z4849 u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2420 109),Z5667,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6860 u68 68),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4330,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1736,Z5253,Z1736,Z1736⟩,⟨(R u49 Z2579 49),Z5867,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3337,(R Z7312 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z993,(R Z4525 u96 96),Z993,Z993⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5416,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u126 (R u102 Z2774 102) 126),(R Z6282 u75 75),(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩,⟨Z3566,Z7606,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3820,(R (R Z7829 u64 64) u108 108),(R (R Z87 u68 68) u74 74)⟩,⟨Z1234,Z4769,Z1234,Z1234⟩,⟨Z2229,Z5567,Z2229,Z2229⟩,⟨(R Z2967 u62 62),(R Z6686 u64 64),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R u103 Z344 103),Z4047,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1472 29),Z4888,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2490 49),(R Z5713 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6947 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z830,Z4367,Z830,Z830⟩,⟨(R Z1791 u39 39),Z5276,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),(R (R Z6003 u68 68) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3390,(R Z7375 u75 75),Z3390,Z3390⟩⟩,⟨⟨Z1042,(R Z4542 u96 96),Z1042,Z1042⟩,⟨Z2030,Z5440,Z2030,Z2030⟩,⟨Z2815,(R Z6422 u108 108),Z2815,Z2815⟩,⟨Z3618,(R Z7649 u24 24),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z147,Z3857,Z147,Z147⟩,⟨(R u29 Z1267 29),Z4796,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2256,(R Z5598 u96 96),Z2256,Z2256⟩,⟨Z3005,(R (R Z6773 u68 68) u75 75),Z3005,Z3005⟩⟩,⟨⟨(R u80 Z387 80),Z4233,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u29 Z1502 29),Z5209,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R Z5749 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3243,(R Z7058 u75 75),Z3243,Z3243⟩⟩,⟨⟨Z907,Z4429,Z907,Z907⟩,⟨Z1824,(R Z5316 u96 96),Z1824,Z1824⟩,⟨Z2662,Z6082,Z2662,Z2662⟩,⟨Z3452,(R (R Z7511 u24 24) u64 64),Z3452,Z3452⟩⟩,⟨⟨Z1114,Z4587,Z1114,Z1114⟩,⟨(R u103 Z2065 103),Z5466,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2835,(R Z6482 u24 24),Z2835,Z2835⟩,⟨Z3656,(R (R Z7666 u24 24) u64 64),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R Z7747 u64 64),(R u65 Z19 65)⟩,⟨Z1160,Z4675,Z1160,Z1160⟩,⟨Z2139,Z5507,Z2139,Z2139⟩,⟨Z2879,(R Z6598 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u14 Z258 14),Z3955,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1358 u74 74),Z4831,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5644,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3046,(R (R (R Z6828 u24 24) u64 64) u68 68),Z3046,Z3046⟩⟩,⟨⟨Z529,Z4296,Z529,Z529⟩,⟨Z1659,(R Z5236 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2551 113),Z5846,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3317,(R (R Z7157 u64 64) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z968,Z4490,Z968,Z968⟩,⟨(R Z1865 u108 108),Z5377,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2734,(R (R Z6206 u74 74) u108 108),Z2734,Z2734⟩,⟨Z3503,(R Z7566 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R Z7795 u64 64),(R u1 Z37 1)⟩,⟨Z1187,Z4699,Z1187,Z1187⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z5536 u96 96),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨(R u113 Z2921 113),(R Z6647 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4026,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1412 u75 75),(R Z4855 u96 96),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2424 109),Z5688,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3080,(R (R Z6866 u68 68) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z742,Z4345,Z742,Z742⟩,⟨(R u102 Z1751 102),(R Z5258 u96 96),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2589 49),(R Z5954 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3352,(R Z7324 u75 75),Z3352,Z3352⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R Z4529 u96 96),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u103 Z2009 103),Z5424,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u126 Z2778 126),Z6362,(R u126 Z2778 126),(R u126 Z2778 126)⟩,⟨Z3574,Z7621,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,Z7844,(R u1 Z91 1)⟩,⟨Z1243,Z4774,Z1243,Z1243⟩,⟨(R (R Z2238 u75 75) u108 108),Z5572,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z2976,(R (R Z6715 u68 68) u75 75),Z2976,Z2976⟩⟩,⟨⟨Z353,Z4202,Z353,Z353⟩,⟨(R u93 Z1485 93),Z4893,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2497 49),(R Z5733 u96 96),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u126 Z3202 126),(R Z6970 u64 64),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4382,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1799,Z5295,Z1799,Z1799⟩,⟨Z2643,(R Z6018 u68 68),Z2643,Z2643⟩,⟨Z3395,Z7493,Z3395,Z3395⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4551 u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2050,Z5447,Z2050,Z2050⟩,⟨(R u103 Z2819 103),Z6434,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3633,(R (R Z7653 u24 24) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z154,Z3861,Z154,Z154⟩,⟨(R u93 Z1292 93),Z4801,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2266 u12 12),(R Z5604 u96 96),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3018,(R (R Z6805 u64 64) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z399 80),Z4242,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5215,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2519 113),Z5774,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3258 u125 125),(R Z7062 u75 75),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z922,Z4445,Z922,Z922⟩,⟨Z1828,Z5330,Z1828,Z1828⟩,⟨Z2671,(R Z6102 u74 74),Z2671,Z2671⟩,⟨Z3458,(R Z7538 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z1122,Z4651,Z1122,Z1122⟩,⟨(R u102 Z2069 102),Z5470,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2846,Z6534,Z2846,Z2846⟩,⟨Z3690,(R (R Z7670 u24 24) u108 108),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R Z7767 u64 64),(R u65 Z23 65)⟩,⟨(R (R Z1169 u24 24) u31 31),Z4681,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2151,Z5515,Z2151,Z2151⟩,⟨Z2883,Z6606,Z2883,Z2883⟩⟩,⟨⟨(R u102 Z277 102),Z3990,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1376,Z4835,Z1376,Z1376⟩,⟨(R u45 Z2386 45),(R Z5653 u96 96),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3050,(R Z6842 u68 68),Z3050,Z3050⟩⟩,⟨⟨(R Z534 u12 12),Z4314,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5242,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z5853,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3321,(R (R (R Z7231 u24 24) u74 74) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z980,Z4495,Z980,Z980⟩,⟨(R (R Z1870 u68 68) u108 108),Z5400,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u126 Z2762 126),(R Z6226 u74 74),(R u126 Z2762 126),(R u126 Z2762 126)⟩,⟨Z3527,(R (R Z7571 u24 24) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R (R Z7802 u64 64) u108 108),(R u1 Z41 1)⟩,⟨Z1197,Z4709,Z1197,Z1197⟩,⟨Z2197,(R Z5541 u96 96),Z2197,Z2197⟩,⟨(R u113 Z2934 113),Z6655,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z332,Z4031,Z332,Z332⟩,⟨(R u92 (R u76 Z1447 76) 92),Z4862,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5693,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u92 Z3087 92),(R Z6872 u68 68),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u80 Z758 80),Z4349,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u102 Z1755 102),(R Z5264 u96 96),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2603 113),(R Z5974 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3359,(R (R Z7335 u24 24) u75 75),Z3359,Z3359⟩⟩,⟨⟨(R u92 Z1020 92),(R Z4533 u96 96),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u103 Z2021 103),Z5428,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2792,Z6378,Z2792,Z2792⟩,⟨Z3594,(R Z7631 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3841,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1250,Z4780,Z1250,Z1250⟩,⟨Z2243,Z5577,Z2243,Z2243⟩,⟨(R u126 Z2984 126),(R (R Z6730 u64 64) u68 68),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z366,(R Z4211 u96 96),Z366,Z366⟩,⟨(R u93 Z1490 93),Z4898,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),(R Z5738 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R Z6979 u24 24),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4403,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1810 103),Z5300,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2648,Z6030,Z2648,Z2648⟩,⟨Z3413,(R Z7503 u24 24),Z3413,Z3413⟩⟩,⟨⟨(R u93 Z1082 93),Z4567,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5453,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u103 Z2823 103),(R Z6458 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3641,(R Z7658 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z164,Z3868,Z164,Z164⟩,⟨Z1307,Z4808,Z1307,Z1307⟩,⟨(R u45 Z2298 45),Z5612,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3026,(R (R Z6811 u68 68) u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u1 Z420 1),Z4252,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1590 93),Z5219,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z5779,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3263 u125 125),Z7087,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z932,Z4450,Z932,Z932⟩,⟨Z1832,Z5349,Z1832,Z1832⟩,⟨Z2675,Z6130,Z2675,Z2675⟩,⟨Z3464,Z7542,Z3464,Z3464⟩⟩,⟨⟨Z1134,Z4655,Z1134,Z1134⟩,⟨Z2074,Z5490,Z2074,Z2074⟩,⟨(R (R Z2864 u24 24) u64 64),Z6546,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3710,(R Z7678 u24 24),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,Z7733,(R u1 Z5 1)⟩,⟨Z1142,Z4663,Z1142,Z1142⟩,⟨(R u109 Z2115 109),Z5496,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2871,(R Z6567 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1329 u28 28),Z4819,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5634,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3037,(R (R Z6821 u24 24) u68 68),Z3037,Z3037⟩⟩,⟨⟨(R u14 Z476 14),(R Z4270 u96 96),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1595 93),Z5225,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),Z5787,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3296,(R Z7112 u24 24),Z3296,Z3296⟩⟩,⟨⟨Z953,Z4466,Z953,Z953⟩,⟨Z1837,(R Z5366 u96 96),Z1837,Z1837⟩,⟨Z2680,Z6154,Z2680,Z2680⟩,⟨Z3491,(R Z7547 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,(R Z7776 u108 108),(R u65 Z28 65)⟩,⟨Z1179,Z4690,Z1179,Z1179⟩,⟨Z2159,Z5525,Z2159,Z2159⟩,⟨Z2888,(R Z6634 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R Z294 u78 78),(R Z4007 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1388 92),Z4845,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5660 u96 96),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3066,(R (R Z6855 u64 64) u68 68),Z3066,Z3066⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4325 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1732,Z5248,Z1732,Z1732⟩,⟨(R u49 Z2576 49),Z5861,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3328,(R Z7270 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z988,(R Z4514 u96 96),Z988,Z988⟩,⟨(R u102 Z1969 102),Z5409,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2770 102),(R (R Z6266 u75 75) u108 108),(R u102 Z2770 102),(R u102 Z2770 102)⟩,⟨Z3540,(R Z7596 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,Z7815,(R u65 Z67 65)⟩,⟨Z1230,Z4727,Z1230,Z1230⟩,⟨Z2211,Z5548,Z2211,Z2211⟩,⟨Z2956,Z6674,Z2956,Z2956⟩⟩,⟨⟨(R u103 Z341 103),Z4039,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u92 (R u76 Z1459 76) 92),Z4884,(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u80 Z2471 80),(R Z5710 u96 96),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3099 u108 108),(R Z6889 u24 24),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 Z812 80),Z4355,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1787 u39 39),Z5272,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2614 113),(R Z5994 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3384,(R Z7362 u75 75),Z3384,Z3384⟩⟩,⟨⟨(R u92 Z1030 92),(R Z4538 u96 96),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5437,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2809,(R Z6398 u64 64),Z2809,Z2809⟩,⟨Z3615,(R Z7646 u24 24),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),(R Z4788 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2250,Z5585,Z2250,Z2250⟩,⟨Z2996,(R (R Z6766 u68 68) u75 75),Z2996,Z2996⟩⟩,⟨⟨(R u80 Z381 80),Z4227,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5203,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2512 113),(R Z5744 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7037 u74 74) u75 75),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z902,(R Z4425 u96 96),Z902,Z902⟩,⟨Z1821,Z5307,Z1821,Z1821⟩,⟨Z2654,Z6070,Z2654,Z2654⟩,⟨Z3428,(R Z7508 u24 24),Z3428,Z3428⟩⟩,⟨⟨Z1101,Z4577,Z1101,Z1101⟩,⟨(R u103 Z2062 103),(R Z5460 u96 96),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2831,(R Z6471 u24 24),Z2831,Z2831⟩,⟨Z3649,(R Z7663 u24 24),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,(R Z7740 u64 64),(R u1 Z12 1)⟩,⟨Z1146,Z4671,Z1146,Z1146⟩,⟨(R u109 Z2128 109),Z5502,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2875,Z6578,Z2875,Z2875⟩⟩,⟨⟨Z247,Z3911,Z247,Z247⟩,⟨(R u92 Z1337 92),Z4825,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z5639,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩,⟨Z3043,(R (R Z6825 u24 24) u68 68),Z3043,Z3043⟩⟩,⟨⟨Z524,Z4290,Z524,Z524⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z5231,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2548,Z5842,Z2548,Z2548⟩,⟨(R u126 Z3304 126),(R Z7145 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z960,(R Z4471 u96 96),Z960,Z960⟩,⟨Z1847,(R Z5370 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R Z6182 u74 74),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3498,Z7559,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,Z7788,(R u65 Z34 65)⟩,⟨Z1183,Z4695,Z1183,Z1183⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),Z5529,(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,⟨Z2893,(R Z6642 u108 108),Z2893,Z2893⟩⟩,⟨⟨Z308,Z4022,Z308,Z308⟩,⟨(R u92 Z1395 92),(R Z4852 u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2421 109),Z5668,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6861 u68 68),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4331,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1737 u38 38),Z5254,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2586 49),Z5870,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3339,(R Z7314 u75 75),Z3339,Z3339⟩⟩,⟨⟨Z999,(R Z4526 u96 96),Z999,Z999⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z5418,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨(R u126 Z2775 126),(R Z6286 u75 75),(R u126 Z2775 126),(R u126 Z2775 126)⟩,⟨Z3569,(R Z7611 u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3821,(R (R Z7831 u64 64) u108 108),Z88⟩,⟨Z1237,Z4770,Z1237,Z1237⟩,⟨Z2232,Z5568,Z2232,Z2232⟩,⟨(R Z2968 u62 62),Z6690,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u103 Z345 103),Z4190,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1477 29),Z4889,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2492 49),(R Z5714 u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u126 Z3195 126),Z6951,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4369,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1796 103),Z5292,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2628,(R Z6006 u68 68),Z2628,Z2628⟩,⟨Z3392,(R (R Z7381 u75 75) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4543 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2047,Z5442,Z2047,Z2047⟩,⟨(R u103 Z2816 103),(R Z6423 u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3619,(R Z7650 u24 24),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z148,Z3858,Z148,Z148⟩,⟨(R u93 Z1281 93),Z4798,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2259,(R Z5601 u96 96),Z2259,Z2259⟩,⟨Z3006,(R (R Z6794 u24 24) u68 68),Z3006,Z3006⟩⟩,⟨⟨Z389,Z4234,Z389,Z389⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5210,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2516 113),(R Z5751 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3244,(R Z7059 u75 75),Z3244,Z3244⟩⟩,⟨⟨Z908,Z4430,Z908,Z908⟩,⟨Z1825,Z5317,Z1825,Z1825⟩,⟨Z2667,Z6086,Z2667,Z2667⟩,⟨Z3454,Z7523,Z3454,Z3454⟩⟩,⟨⟨(R Z1116 u24 24),Z4588,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2066 103),Z5467,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2840,(R Z6486 u24 24),Z2840,Z2840⟩,⟨Z3663,(R (R Z7667 u24 24) u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R Z7748 u108 108),(R u65 Z20 65)⟩,⟨Z1161,Z4676,Z1161,Z1161⟩,⟨Z2140,Z5509,Z2140,Z2140⟩,⟨Z2880,(R Z6599 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u14 Z261 14),Z3982,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1360,Z4832,Z1360,Z1360⟩,⟨Z2382,Z5646,Z2382,Z2382⟩,⟨Z3047,(R Z6839 u68 68),Z3047,Z3047⟩⟩,⟨⟨Z531,Z4298,Z531,Z531⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5237,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z5847,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3318,Z7165,Z3318,Z3318⟩⟩,⟨⟨Z969,Z4491,Z969,Z969⟩,⟨(R (R Z1866 u68 68) u108 108),Z5378,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2747,(R Z6210 u74 74),Z2747,Z2747⟩,⟨Z3505,(R Z7568 u24 24),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R Z7797 u108 108),(R u1 Z38 1)⟩,⟨Z1193,Z4705,Z1193,Z1193⟩,⟨Z2189,(R Z5537 u96 96),Z2189,Z2189⟩,⟨(R u113 Z2927 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4027,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u92 Z1441 92),(R Z4856 u96 96),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2435,Z5689,Z2435,Z2435⟩,⟨(R u92 Z3082 92),(R (R Z6867 u68 68) u108 108),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4346,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨Z1752,(R Z5261 u96 96),Z1752,Z1752⟩,⟨(R u49 Z2590 49),(R Z5958 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3353,(R Z7326 u75 75),Z3353,Z3353⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z4530 u96 96),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u103 Z2010 103),Z5425,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u126 (R u102 Z2780 102) 126),Z6366,(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩,⟨Z3575,(R Z7622 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3826,Z7846,(R u1 Z92 1)⟩,⟨Z1246,Z4777,Z1246,Z1246⟩,⟨(R (R Z2239 u75 75) u108 108),Z5573,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨(R u126 Z2978 126),(R (R Z6719 u24 24) u68 68),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z354,Z4203,Z354,Z354⟩,⟨(R u93 Z1486 93),Z4894,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2502 49),(R Z5734 u96 96),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z6973 u24 24),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4393,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1800,Z5297,Z1800,Z1800⟩,⟨Z2645,(R Z6022 u68 68),Z2645,Z2645⟩,⟨Z3397,(R Z7494 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u93 Z1070 93),Z4563,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2052 u38 38) u39 39),Z5448,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2820,Z6438,Z2820,Z2820⟩,⟨Z3635,(R Z7654 u24 24),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z160,Z3862,Z160,Z160⟩,⟨(R u93 Z1293 93),(R Z4802 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2267 u12 12),(R Z5605 u96 96),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3021,(R (R Z6806 u24 24) u68 68),Z3021,Z3021⟩⟩,⟨⟨(R Z402 u68 68),Z4243,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u93 Z1531 93),Z5216,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z5775,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3259 u125 125),(R Z7064 u75 75),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z926,Z4446,Z926,Z926⟩,⟨Z1829,Z5333,Z1829,Z1829⟩,⟨Z2672,Z6114,Z2672,Z2672⟩,⟨Z3460,(R Z7539 u108 108),Z3460,Z3460⟩⟩,⟨⟨Z1124,Z4652,Z1124,Z1124⟩,⟨(R u102 Z2070 102),Z5472,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2852,Z6538,Z2852,Z2852⟩,⟨Z3691,(R (R Z7671 u24 24) u108 108),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7769 u108 108),(R u65 Z24 65)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4682,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2152,Z5516,Z2152,Z2152⟩,⟨Z2884,Z6610,Z2884,Z2884⟩⟩,⟨⟨(R u102 Z283 102),Z3998,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1380,Z4837,Z1380,Z1380⟩,⟨(R u45 Z2394 45),(R Z5656 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3052,(R (R Z6847 u64 64) u68 68),Z3052,Z3052⟩⟩,⟨⟨(R Z536 u12 12),Z4316,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5243,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z5854,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3323,(R (R Z7232 u24 24) u74 74),Z3323,Z3323⟩⟩,⟨⟨Z983,Z4502,Z983,Z983⟩,⟨(R (R Z1894 u38 38) u39 39),Z5403,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2763 102),(R Z6238 u75 75),(R u102 Z2763 102),(R u102 Z2763 102)⟩,⟨Z3528,(R Z7572 u24 24),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,Z7805,(R u1 Z42 1)⟩,⟨Z1198,Z4710,Z1198,Z1198⟩,⟨Z2198,Z5544,Z2198,Z2198⟩,⟨(R u113 Z2939 113),Z6658,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4032,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u92 Z1448 92),Z4863,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5698,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3089,(R (R Z6873 u64 64) u68 68),Z3089,Z3089⟩⟩,⟨⟨(R u80 Z760 80),Z4350,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u102 Z1756 102),(R Z5265 u96 96),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2604 113),(R Z5975 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3372,(R (R (R Z7336 u24 24) u75 75) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z1022,(R Z4534 u96 96),Z1022,Z1022⟩,⟨(R u103 Z2022 103),Z5430,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2796,Z6379,Z2796,Z2796⟩,⟨Z3595,(R Z7632 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3843,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1251 u96 96),Z4781,(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨Z2244,Z5578,Z2244,Z2244⟩,⟨(R u126 Z2985 126),(R (R Z6736 u24 24) u68 68),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4214,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1491 93),Z4900,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),(R Z5739 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R Z6980 u24 24),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨Z883,Z4404,Z883,Z883⟩,⟨Z1815,Z5302,Z1815,Z1815⟩,⟨Z2649,(R Z6034 u74 74),Z2649,Z2649⟩,⟨Z3417,(R Z7504 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R u93 Z1083 93),Z4568,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R Z5454 u96 96),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u103 Z2827 103),(R Z6462 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3642,(R (R Z7659 u24 24) u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3875,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1315,Z4810,Z1315,Z1315⟩,⟨(R u45 Z2300 45),Z5613,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3028,(R Z6812 u68 68),Z3028,Z3028⟩⟩,⟨⟨(R u65 Z452 65),Z4254,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1591 93),Z5221,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),Z5780,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u126 Z3291 126),(R Z7094 u64 64),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z933,Z4451,Z933,Z933⟩,⟨Z1833,Z5357,Z1833,Z1833⟩,⟨Z2676,Z6138,Z2676,Z2676⟩,⟨Z3465,Z7543,Z3465,Z3465⟩⟩,⟨⟨Z1135,Z4656,Z1135,Z1135⟩,⟨Z2075,Z5491,Z2075,Z2075⟩,⟨(R (R Z2865 u24 24) u64 64),Z6554,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,⟨Z3713,(R Z7680 u24 24),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R Z7734 u108 108),(R u1 Z7 1)⟩,⟨Z1143,Z4664,Z1143,Z1143⟩,⟨(R u109 Z2116 109),Z5498,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2872,Z6570,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1330 u28 28),Z4820,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2318 109),Z5635,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3038,(R (R (R Z6822 u24 24) u68 68) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u14 Z477 14),(R Z4271 u96 96),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1604 u96 96),Z5228,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2530 49),Z5838,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3298,(R Z7115 u24 24),Z3298,Z3298⟩⟩,⟨⟨Z954,Z4467,Z954,Z954⟩,⟨Z1838,(R Z5367 u96 96),Z1838,Z1838⟩,⟨(R u49 Z2682 49),Z6158,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3493,(R (R Z7551 u64 64) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R (R Z7781 u64 64) u108 108),(R u65 Z29 65)⟩,⟨Z1180,Z4691,Z1180,Z1180⟩,⟨Z2161,Z5526,Z2161,Z2161⟩,⟨Z2889,(R Z6635 u108 108),Z2889,Z2889⟩⟩,⟨⟨Z300,Z4010,Z300,Z300⟩,⟨(R u92 Z1390 92),Z4846,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2411 109),(R Z5662 u96 96),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3073 u64 64),(R (R Z6856 u68 68) u108 108),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u14 Z689 14),(R Z4326 u96 96),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R Z1734 u38 38),Z5251,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2577 49),Z5863,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3333,(R Z7285 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z989,(R Z4515 u96 96),Z989,Z989⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z5411,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R u126 Z2771 126),(R Z6270 u75 75),(R u126 Z2771 126),(R u126 Z2771 126)⟩,⟨Z3563,(R Z7604 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R (R Z7822 u64 64) u108 108),(R u65 Z68 65)⟩,⟨Z1231,Z4728,Z1231,Z1231⟩,⟨Z2212,Z5550,Z2212,Z2212⟩,⟨Z2961,Z6682,Z2961,Z2961⟩⟩,⟨⟨(R u103 Z342 103),Z4045,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R u92 Z1461 92) u96 96),Z4885,(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u80 Z2481 80),(R Z5711 u96 96),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6905 u24 24) u74 74),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4358,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1788 u39 39),Z5273,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),(R Z5998 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3385,(R (R Z7369 u64 64) u75 75),Z3385,Z3385⟩⟩,⟨⟨(R u92 Z1033 92),(R Z4539 u96 96),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5438,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R Z2810 u39 39),(R Z6402 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3616,(R Z7647 u24 24),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3855,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1260 29),Z4789,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2253,(R Z5587 u96 96),Z2253,Z2253⟩,⟨Z2999,(R (R (R Z6767 u24 24) u68 68) u75 75),Z2999,Z2999⟩⟩,⟨⟨Z382,Z4230,Z382,Z382⟩,⟨Z1500,Z5205,Z1500,Z1500⟩,⟨(R u113 Z2513 113),(R Z5746 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3237 u31 31),(R Z7055 u75 75),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z904,(R Z4426 u96 96),Z904,Z904⟩,⟨Z1822,Z5309,Z1822,Z1822⟩,⟨Z2659,(R Z6074 u108 108),Z2659,Z2659⟩,⟨Z3430,(R Z7509 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z1105,Z4579,Z1105,Z1105⟩,⟨(R u103 Z2063 103),(R Z5461 u96 96),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u103 Z2832 103),(R Z6474 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3651,(R Z7664 u24 24),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R Z7741 u108 108),(R u1 Z16 1)⟩,⟨Z1147,Z4673,Z1147,Z1147⟩,⟨Z2133,Z5503,Z2133,Z2133⟩,⟨Z2877,Z6582,Z2877,Z2877⟩⟩,⟨⟨(R u14 Z249 14),(R Z3931 u96 96),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u92 Z1344 92),(R Z4827 u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2330 45),Z5642,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3044,(R (R Z6826 u24 24) u68 68),Z3044,Z3044⟩⟩,⟨⟨Z525,Z4294,Z525,Z525⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5232,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2549 113),Z5843,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3307,(R Z7151 u64 64),Z3307,Z3307⟩⟩,⟨⟨Z962,Z4486,Z962,Z962⟩,⟨Z1850,(R Z5372 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2720 113),(R (R Z6186 u24 24) u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3500,(R Z7563 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3767,Z7789,Z35⟩,⟨Z1184,Z4696,Z1184,Z1184⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z5532 u96 96),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨(R u49 Z2895 49),(R Z6643 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z314,Z4023,Z314,Z314⟩,⟨Z1401,(R Z4853 u96 96),Z1401,Z1401⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5669,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z6862 u64 64) u68 68),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4332,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u102 Z1749 102),Z5255,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2587 49),Z5935,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3341,(R (R Z7320 u24 24) u75 75),Z3341,Z3341⟩⟩,⟨⟨Z1005,(R Z4527 u96 96),Z1005,Z1005⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R Z5420 u96 96),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u102 Z2776 102),Z6350,(R u102 Z2776 102),(R u102 Z2776 102)⟩,⟨Z3570,(R Z7612 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R (R Z7832 u64 64) u108 108),(R u1 Z89 1)⟩,⟨Z1239,Z4772,Z1239,Z1239⟩,⟨(R Z2236 u108 108),Z5569,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2970,Z6694,Z2970,Z2970⟩⟩,⟨⟨(R u103 Z346 103),Z4194,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),Z4890,(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u49 Z2493 49),(R Z5716 u96 96),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u126 Z3197 126),(R Z6958 u64 64),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4378 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1797 103),Z5293,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2637,(R Z6010 u68 68),Z2637,Z2637⟩,⟨Z3393,(R Z7390 u75 75),Z3393,Z3393⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4549 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2048,(R Z5443 u96 96),Z2048,Z2048⟩,⟨Z2817,Z6426,Z2817,Z2817⟩,⟨Z3620,(R (R Z7651 u24 24) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z151,Z3859,Z151,Z151⟩,⟨(R u93 Z1286 93),Z4799,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2264 u12 12),(R Z5602 u96 96),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3009,(R Z6798 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z393 80),Z4235,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u29 Z1505 29),(R Z5211 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),Z5769,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3246,(R Z7060 u75 75),Z3246,Z3246⟩⟩,⟨⟨Z920,Z4432,Z920,Z920⟩,⟨Z1826,Z5322,Z1826,Z1826⟩,⟨Z2669,Z6090,Z2669,Z2669⟩,⟨Z3455,(R Z7530 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R Z1117 u24 24),Z4649,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u102 Z2067 102),Z5468,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2841,(R Z6487 u24 24),Z2841,Z2841⟩,⟨Z3668,(R (R Z7668 u24 24) u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R (R Z7753 u64 64) u108 108),(R u65 Z21 65)⟩,⟨Z1164,Z4679,Z1164,Z1164⟩,⟨Z2144,(R Z5510 u96 96),Z2144,Z2144⟩,⟨Z2881,(R Z6602 u108 108),Z2881,Z2881⟩⟩,⟨⟨(R u14 Z264 14),Z3983,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1374,Z4833,Z1374,Z1374⟩,⟨(R u45 Z2383 45),Z5647,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3048,(R Z6840 u68 68),Z3048,Z3048⟩⟩,⟨⟨Z532,Z4302,Z532,Z532⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5240,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z5849,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3319,(R (R Z7203 u24 24) u74 74),Z3319,Z3319⟩⟩,⟨⟨Z970,Z4492,Z970,Z970⟩,⟨(R (R Z1868 u68 68) u108 108),Z5379,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2755 u38 38) u62 62),(R Z6218 u74 74),(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩,⟨Z3506,(R Z7569 u24 24),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R Z7800 u108 108),(R u1 Z39 1)⟩,⟨Z1195,Z4706,Z1195,Z1195⟩,⟨Z2195,(R Z5538 u96 96),Z2195,Z2195⟩,⟨(R u113 Z2928 113),(R (R Z6651 u64 64) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z329,Z4028,Z329,Z329⟩,⟨(R u92 (R u76 Z1442 76) 92),(R Z4858 u96 96),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨Z2446,Z5690,Z2446,Z2446⟩,⟨Z3083,(R (R (R Z6868 u64 64) u68 68) u108 108),Z3083,Z3083⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4347,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨Z1753,(R Z5262 u96 96),Z1753,Z1753⟩,⟨(R u49 Z2591 49),(R (R Z5962 u68 68) u74 74),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3355,(R (R Z7333 u24 24) u75 75),Z3355,Z3355⟩⟩,⟨⟨Z1016,(R Z4531 u96 96),Z1016,Z1016⟩,⟨(R u103 Z2013 103),Z5426,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2787,Z6370,Z2787,Z2787⟩,⟨Z3589,Z7625,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3829,(R Z7848 u64 64),(R u1 Z99 1)⟩,⟨(R Z1248 u96 96),Z4778,(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨(R (R Z2240 u75 75) u108 108),Z5574,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨(R u126 Z2979 126),(R (R Z6724 u68 68) u108 108),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z357,Z4206,Z357,Z357⟩,⟨(R u93 Z1487 93),Z4895,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),(R Z5735 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z6974 u24 24),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4400,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1808 103),Z5298,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2646,(R (R Z6026 u64 64) u68 68),Z2646,Z2646⟩,⟨Z3399,(R Z7500 u64 64),Z3399,Z3399⟩⟩,⟨⟨(R u93 Z1076 93),Z4564,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5449,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u103 Z2821 103),(R Z6446 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3637,(R Z7655 u24 24),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3864,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1299 93),Z4806,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2268 u12 12),(R Z5607 u96 96),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3023,(R Z6809 u68 68),Z3023,Z3023⟩⟩,⟨⟨Z406,Z4250,Z406,Z406⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5217,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2522,Z5776,Z2522,Z2522⟩,⟨(R Z3260 u125 125),(R Z7066 u75 75),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z930,Z4447,Z930,Z930⟩,⟨Z1830,Z5335,Z1830,Z1830⟩,⟨Z2673,Z6118,Z2673,Z2673⟩,⟨Z3462,Z7540,Z3462,Z3462⟩⟩,⟨⟨Z1132,Z4653,Z1132,Z1132⟩,⟨(R u102 Z2072 102),Z5488,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2861 u64 64),(R Z6542 u108 108),(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3707,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,Z7770,(R u65 Z25 65)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4683,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z2156,Z5518,Z2156,Z2156⟩,⟨Z2885,(R Z6626 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u102 Z286 102),Z3999,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1382 u28 28) u31 31),(R Z4838 u96 96),(R (R Z1382 u28 28) u31 31),(R (R Z1382 u28 28) u31 31)⟩,⟨(R u45 Z2395 45),(R Z5657 u96 96),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3054,(R Z6848 u68 68),Z3054,Z3054⟩⟩,⟨⟨(R Z537 u12 12),Z4317,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5244,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z5856,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3325,(R (R Z7233 u24 24) u74 74),Z3325,Z3325⟩⟩,⟨⟨Z984,Z4504,Z984,Z984⟩,⟨(R u102 Z1962 102),Z5405,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2764,(R Z6242 u75 75),Z2764,Z2764⟩,⟨Z3531,(R Z7575 u24 24),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,Z7806,(R u1 Z43 1)⟩,⟨Z1199,Z4711,Z1199,Z1199⟩,⟨Z2199,Z5545,Z2199,Z2199⟩,⟨(R Z2942 u125 125),Z6662,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u103 Z335 103),Z4034,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u92 (R u76 Z1449 76) 92),Z4865,(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5699,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u92 Z3091 92),(R Z6876 u68 68),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R Z776 u75 75),Z4351,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u102 Z1757 102),(R Z5267 u96 96),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2605 113),(R Z5978 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3373,(R (R Z7337 u24 24) u75 75),Z3373,Z3373⟩⟩,⟨⟨(R u92 Z1024 92),(R Z4535 u96 96),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u103 Z2023 103),(R Z5432 u96 96),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2802,Z6382,Z2802,Z2802⟩,⟨Z3596,(R Z7643 u24 24),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3848,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1252 u96 96),Z4783,(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨Z2245,Z5580,Z2245,Z2245⟩,⟨(R u126 Z2989 126),(R (R Z6747 u64 64) u68 68),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4215,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),Z4902,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),(R Z5740 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3211,(R (R Z6981 u24 24) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z894,Z4409,Z894,Z894⟩,⟨Z1818,Z5303,Z1818,Z1818⟩,⟨Z2651,Z6046,Z2651,Z2651⟩,⟨Z3422,(R (R Z7505 u24 24) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u93 Z1088 93),Z4570,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 (R u102 Z2059 102) 103),(R Z5457 u96 96),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2828,(R (R Z6466 u24 24) u108 108),Z2828,Z2828⟩,⟨Z3644,(R (R Z7660 u24 24) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3880,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1316,Z4812,Z1316,Z1316⟩,⟨(R u45 Z2302 45),Z5616,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3030,(R (R Z6817 u64 64) u68 68),Z3030,Z3030⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4258,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1592 93),Z5222,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),Z5782,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u126 Z3292 126),(R Z7108 u24 24),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z934,Z4452,Z934,Z934⟩,⟨Z1834,Z5358,Z1834,Z1834⟩,⟨Z2677,(R Z6142 u108 108),Z2677,Z2677⟩,⟨Z3467,Z7544,Z3467,Z3467⟩⟩,⟨⟨Z1137,Z4657,Z1137,Z1137⟩,⟨Z2083,Z5493,Z2083,Z2083⟩,⟨(R (R Z2866 u24 24) u64 64),Z6558,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3715,(R (R Z7684 u24 24) u64 64),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3724,Z7735,(R u1 Z8 1)⟩,⟨Z1144,Z4669,Z1144,Z1144⟩,⟨(R u109 Z2121 109),Z5499,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2873,(R Z6574 u108 108),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1333 u28 28),Z4821,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2321 109),Z5637,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3041,(R (R Z6823 u24 24) u68 68),Z3041,Z3041⟩⟩,⟨⟨(R u14 Z478 14),Z4274,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31),Z5229,(R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31),(R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31)⟩,⟨(R u49 Z2531 49),Z5839,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u126 Z3301 126),(R Z7116 u24 24),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z957,(R Z4469 u96 96),Z957,Z957⟩,⟨Z1839,(R Z5368 u96 96),Z1839,Z1839⟩,⟨(R u49 Z2687 49),(R (R Z6170 u74 74) u75 75),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3495,Z7555,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,Z7784,(R u65 Z30 65)⟩,⟨Z1181,Z4692,Z1181,Z1181⟩,⟨Z2170,Z5527,Z2170,Z2170⟩,⟨Z2890,(R Z6638 u108 108),Z2890,Z2890⟩⟩,⟨⟨Z302,Z4011,Z302,Z302⟩,⟨(R u92 Z1391 92),Z4848,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5666,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6857 u68 68),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4327 u96 96),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1735 u38 38),Z5252,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2578 49),Z5865,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3335,(R (R Z7308 u24 24) u75 75),Z3335,Z3335⟩⟩,⟨⟨Z992,(R Z4516 u96 96),Z992,Z992⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z5412,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨Z2773,(R Z6274 u75 75),Z2773,Z2773⟩,⟨Z3564,(R Z7605 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R Z7825 u108 108),(R u65 Z71 65)⟩,⟨Z1233,Z4768,Z1233,Z1233⟩,⟨Z2215,Z5566,Z2215,Z2215⟩,⟨Z2962,Z6683,Z2962,Z2962⟩⟩,⟨⟨Z343,Z4046,Z343,Z343⟩,⟨(R u29 Z1469 29),Z4886,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2482 u108 108) u110 110),(R Z5712 u96 96),(R (R Z2482 u108 108) u110 110),(R (R Z2482 u108 108) u110 110)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6920 u24 24) u75 75),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),Z4359,(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨Z1789,Z5274,Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R (R Z6002 u68 68) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3386,(R Z7371 u75 75),Z3386,Z3386⟩⟩,⟨⟨(R Z1038 u68 68),(R Z4541 u96 96),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5439,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R Z2813 u39 39),Z6410,(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3617,(R Z7648 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3856,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u29 Z1261 29),Z4794,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2254,Z5593,Z2254,Z2254⟩,⟨Z3003,(R (R Z6770 u68 68) u75 75),Z3003,Z3003⟩⟩,⟨⟨Z383,Z4231,Z383,Z383⟩,⟨(R u29 Z1501 29),Z5208,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),(R Z5747 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3242,(R (R Z7056 u24 24) u75 75),Z3242,Z3242⟩⟩,⟨⟨Z906,(R Z4427 u96 96),Z906,Z906⟩,⟨Z1823,Z5311,Z1823,Z1823⟩,⟨Z2660,Z6078,Z2660,Z2660⟩,⟨Z3451,(R Z7510 u24 24),Z3451,Z3451⟩⟩,⟨⟨Z1112,Z4580,Z1112,Z1112⟩,⟨(R u103 Z2064 103),(R Z5463 u96 96),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2833 103),(R Z6478 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3654,(R Z7665 u24 24),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,Z7742,(R u1 Z18 1)⟩,⟨Z1148,Z4674,Z1148,Z1148⟩,⟨Z2136,Z5505,Z2136,Z2136⟩,⟨Z2878,Z6586,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z255 14),Z3950,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u92 Z1348 92),Z4828,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5643,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3045,(R (R Z6827 u24 24) u68 68),Z3045,Z3045⟩⟩,⟨⟨Z528,Z4295,Z528,Z528⟩,⟨(R (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) u64 64),Z5234,(R (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) u64 64),(R (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) u64 64)⟩,⟨(R u113 Z2550 113),Z5844,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3315 u96 96),(R Z7152 u108 108),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨Z967,Z4487,Z967,Z967⟩,⟨Z1856,Z5376,Z1856,Z1856⟩,⟨(R (R Z2731 u101 101) u125 125),(R Z6194 u74 74),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩,⟨Z3501,(R Z7565 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,Z7791,(R u1 Z36 1)⟩,⟨Z1186,Z4698,Z1186,Z1186⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z5535 u96 96),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z2916,(R Z6646 u108 108),Z2916,Z2916⟩⟩,⟨⟨Z317,Z4025,Z317,Z317⟩,⟨Z1404,(R Z4854 u96 96),Z1404,Z1404⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5671,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3079,(R (R Z6863 u68 68) u108 108),Z3079,Z3079⟩⟩,⟨⟨Z724,Z4342,Z724,Z724⟩,⟨(R u102 Z1750 102),Z5257,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2588 49),(R Z5951 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3351,(R Z7323 u75 75),Z3351,Z3351⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z4528 u96 96),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R u103 Z2008 103),Z5421,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u126 (R u102 Z2777 102) 126),(R Z6354 u24 24),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩,⟨Z3572,(R (R Z7617 u64 64) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3824,Z7835,(R u1 Z90 1)⟩,⟨Z1240,(R Z4773 u96 96),Z1240,Z1240⟩,⟨(R (R Z2237 u75 75) u108 108),Z5571,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R u126 Z2973 126),(R Z6707 u64 64),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z347,Z4195,Z347,Z347⟩,⟨(R u93 Z1484 93),Z4891,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2494 49),(R Z5732 u96 96),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u126 Z3199 126),(R Z6959 u24 24),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4379 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1798 103),Z5294,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2640,(R Z6014 u68 68),Z2640,Z2640⟩,⟨Z3394,(R Z7489 u24 24),Z3394,Z3394⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4550 u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2049,Z5444,Z2049,Z2049⟩,⟨Z2818,Z6430,Z2818,Z2818⟩,⟨Z3632,(R Z7652 u24 24),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z153,Z3860,Z153,Z153⟩,⟨(R u93 Z1287 93),Z4800,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2265 u12 12),(R Z5603 u96 96),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3012,(R (R Z6799 u68 68) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z395,Z4239,Z395,Z395⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5212,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2518 113),Z5773,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3247,(R (R Z7061 u75 75) u108 108),Z3247,Z3247⟩⟩,⟨⟨Z921,Z4442,Z921,Z921⟩,⟨Z1827,Z5324,Z1827,Z1827⟩,⟨Z2670,Z6094,Z2670,Z2670⟩,⟨Z3456,Z7531,Z3456,Z3456⟩⟩,⟨⟨(R Z1119 u24 24),Z4650,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u102 Z2068 102),Z5469,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2843,(R (R Z6490 u24 24) u64 64),Z2843,Z2843⟩,⟨Z3689,(R (R Z7669 u24 24) u108 108),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,Z7761,(R u65 Z22 65)⟩,⟨Z1167,Z4680,Z1167,Z1167⟩,⟨Z2150,Z5514,Z2150,Z2150⟩,⟨Z2882,(R Z6603 u108 108),Z2882,Z2882⟩⟩,⟨⟨(R Z270 u38 38),Z3986,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1375,Z4834,Z1375,Z1375⟩,⟨(R u45 Z2385 45),Z5649,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3049,(R (R Z6841 u68 68) u108 108),Z3049,Z3049⟩⟩,⟨⟨(R Z533 u12 12),Z4310,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5241,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z5851,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3320,(R Z7207 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z979,Z4494,Z979,Z979⟩,⟨(R (R Z1869 u68 68) u108 108),Z5398,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2757 u38 38),(R Z6222 u74 74),(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3512,(R Z7570 u24 24),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R Z7801 u108 108),(R u1 Z40 1)⟩,⟨Z1196,Z4707,Z1196,Z1196⟩,⟨Z2196,(R Z5539 u96 96),Z2196,Z2196⟩,⟨(R u113 Z2933 113),Z6654,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4030,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u92 Z1443 92),Z4861,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R Z2456 u64 64),Z5692,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u92 Z3085 92),(R Z6871 u68 68),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4348,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨Z1754,(R Z5263 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2602 113),(R (R Z5966 u68 68) u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3357,(R (R Z7334 u24 24) u75 75),Z3357,Z3357⟩⟩,⟨⟨(R u92 Z1017 92),(R Z4532 u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u103 Z2020 103),Z5427,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2789,(R Z6374 u108 108),Z2789,Z2789⟩,⟨Z3591,(R Z7626 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1249 u96 96),Z4779,(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R Z2241 u75 75),Z5576,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u126 Z2983 126),(R Z6729 u68 68),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z360,(R Z4210 u96 96),Z360,Z360⟩,⟨(R u93 Z1489 93),Z4897,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),(R Z5737 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z6975 u24 24) u108 108),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4402,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1809 103),Z5299,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2647,(R (R Z6027 u64 64) u68 68),Z2647,Z2647⟩,⟨Z3412,(R Z7502 u24 24),Z3412,Z3412⟩⟩,⟨⟨(R u93 Z1077 93),Z4566,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2056 u38 38),Z5451,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2822,(R Z6454 u24 24),Z2822,Z2822⟩,⟨Z3639,(R Z7656 u24 24),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3866,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1304,Z4807,Z1304,Z1304⟩,⟨(R u45 Z2297 45),Z5610,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3025,(R Z6810 u68 68),Z3025,Z3025⟩⟩,⟨⟨(R u1 Z408 1),Z4251,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5218,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2523 49),Z5778,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3261 u125 125),(R Z7083 u24 24),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z931,Z4448,Z931,Z931⟩,⟨Z1831,Z5347,Z1831,Z1831⟩,⟨Z2674,(R Z6122 u24 24),Z2674,Z2674⟩,⟨Z3463,Z7541,Z3463,Z3463⟩⟩,⟨⟨Z1133,Z4654,Z1133,Z1133⟩,⟨Z2073,Z5489,Z2073,Z2073⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6543 u108 108),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z3708,(R (R Z7677 u24 24) u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,Z7773,(R u65 Z26 65)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4684,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z2157,Z5520,Z2157,Z2157⟩,⟨Z2886,(R Z6630 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u102 Z289 102),Z4002,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1383 u28 28) u31 31),Z4842,(R (R Z1383 u28 28) u31 31),(R (R Z1383 u28 28) u31 31)⟩,⟨(R u45 Z2398 45),(R Z5658 u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3055,(R (R Z6849 u68 68) u108 108),Z3055,Z3055⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4318,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5246,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z5857,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3326,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3326,Z3326⟩⟩,⟨⟨Z985,Z4510,Z985,Z985⟩,⟨(R u102 Z1963 102),Z5407,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 (R u102 Z2768 102) 126),(R (R Z6246 u24 24) u75 75),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩,⟨Z3536,(R Z7576 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,Z7810,(R u1 Z44 1)⟩,⟨Z1200,Z4719,Z1200,Z1200⟩,⟨Z2209,Z5546,Z2209,Z2209⟩,⟨Z2946,Z6666,Z2946,Z2946⟩⟩,⟨⟨(R u103 Z336 103),Z4035,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u92 (R u76 Z1453 76) 92),Z4867,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5701,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u92 Z3093 92),(R (R Z6880 u64 64) u68 68),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4352,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1762,Z5270,Z1762,Z1762⟩,⟨(R u113 Z2612 113),(R (R Z5982 u24 24) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3375,(R (R Z7341 u24 24) u75 75),Z3375,Z3375⟩⟩,⟨⟨(R u92 Z1026 92),(R Z4536 u96 96),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5433,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2805,Z6386,Z2805,Z2805⟩,⟨Z3613,(R Z7644 u24 24),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3849,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1253 u96 96),Z4784,(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨Z2247,Z5581,Z2247,Z2247⟩,⟨(R u126 Z2990 126),(R (R Z6751 u68 68) u74 74),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4216,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1494 93),(R Z5197 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),(R Z5742 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7015 u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z900,Z4419,Z900,Z900⟩,⟨Z1819,Z5304,Z1819,Z1819⟩,⟨Z2652,(R Z6054 u24 24),Z2652,Z2652⟩,⟨Z3424,(R Z7506 u24 24),Z3424,Z3424⟩⟩,⟨⟨Z1091,Z4571,Z1091,Z1091⟩,⟨(R u103 (R u102 Z2060 102) 103),(R Z5458 u96 96),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u103 Z2829 103),(R (R Z6467 u24 24) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3645,(R Z7661 u24 24),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3881,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1327,Z4813,Z1327,Z1327⟩,⟨(R u45 Z2304 45),Z5632,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3031,(R (R Z6819 u24 24) u68 68),Z3031,Z3031⟩⟩,⟨⟨(R u14 Z465 14),Z4262,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1593 93),Z5223,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),Z5783,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u126 Z3293 126),(R Z7110 u24 24),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z936,Z4458,Z936,Z936⟩,⟨Z1835,Z5360,Z1835,Z1835⟩,⟨Z2678,Z6146,Z2678,Z2678⟩,⟨Z3488,(R Z7545 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z1138,Z4659,Z1138,Z1138⟩,⟨(R u45 Z2084 45),Z5494,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,Z6562,Z2867,Z2867⟩,⟨Z3716,(R Z7685 u24 24),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37455 ok37455)
