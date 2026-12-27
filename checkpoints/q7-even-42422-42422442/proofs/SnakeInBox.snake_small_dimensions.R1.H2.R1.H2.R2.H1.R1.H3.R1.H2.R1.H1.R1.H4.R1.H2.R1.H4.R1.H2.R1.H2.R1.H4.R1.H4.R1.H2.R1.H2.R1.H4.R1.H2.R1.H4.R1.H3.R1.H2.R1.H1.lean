import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s33000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162467) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 9297915703657241051164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1892487) (lf 123158993305676) (lf 1892487) (lf 1892487)) (node (lf 16443580645) (lf 7674593206973476683784) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731907717) (lf 1008895937198424092) (lf 9731907717) (lf 9731907717)) (node (lf 1062952877763674252) (lf 8264952079822667284510) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663119) (lf 1098963530625744908) (lf 1663119) (lf 1663119)) (node (lf 201218077835310) (lf 7231952417295469838350) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 9731956877) (lf 918839882200645667) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669491) (lf 8265060171711282511912) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 138003205521444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986683961) (lf 8707691956389057855526) (lf 7986683961) (lf 7986683961))) (node (node (lf 1515669) (lf 954855489643642920) (lf 1515669) (lf 1515669)) (node (lf 4094074909) (lf 123156980039726) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 140750642962500) (lf 15101305037) (lf 15101305037)) (node (lf 3440925) (lf 9003074071839315427408) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 95667980976156) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490495625) (lf 1130484879457419272) (lf 13490495625) (lf 13490495625)) (node (lf 15638257831) (lf 9002893888271801679880) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 774711499381112872) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 8265060166213724373022) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712329) (lf 1044920335231418382) (lf 1712329) (lf 1712329)) (node (lf 17248919761) (lf 8707908119275567382548) (lf 17248919761) (lf 17248919761))) (node (node (lf 7748434236364146507923) (lf 1008918477656555596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 7895990184446622285868) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 1130511269750145062) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852565098911132447113276) (lf 8781532985775163473976) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269899) (lf 918829991159496750) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 138550545711156) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 1130531064315183192) (lf 1827031) (lf 1827031)) (node (lf 3227943) (lf 8781713156148537688168) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 92369916657704) (lf 10000343173) (lf 10000343173)) (node (lf 7046897705) (lf 8265042150715703230492) (lf 7046897705) (lf 7046897705)) (node (lf 15772262603) (lf 1130531058946473992) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 9076861008551869251592) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787525) (lf 918828892922937388) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308953267) (lf 8264916056523206393896) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 1130522263658627092) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1062940778772611108) (lf 2007157) (lf 2007157))) (node (node (lf 14295670933) (lf 16912769148) (lf 14295670933) (lf 14295670933)) (node (lf 12953526453) (lf 8265006130714777223212) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 882806692436803640) (lf 778333) (lf 778333)) (node (lf 3195139) (lf 9076843020541638803512) (lf 3195139) (lf 3195139))) (node (node (lf 12819095695) (lf 12214992950) (lf 12819095695) (lf 12819095695)) (node (lf 17248559293) (lf 7822320312737077985344) (lf 17248559293) (lf 17248559293)) (node (lf 15101272273) (lf 1108013062084804712) (lf 15101272273) (lf 15101272273)) (lf 3408193))) (node (node (node (lf 10134610055) (lf 117657408553027) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 7527028273677414498334) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323533) (lf 747682759690207244) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 7969822179145682452492) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961448981879698046982) (lf 864790095440904244) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 846777897163571348) (lf 7084369471799921393704) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 119311307415701) (lf 1130522263792844822) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298262528114529304756) (lf 1098992666072973348) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282224791) (lf 774706006990356510) (lf 12282224791) (lf 12282224791)) (node (lf 1564843) (lf 98967723868206) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 140749837656120) (lf 2056403) (lf 2056403)) (node (lf 3195149) (lf 8707908145663846449220) (lf 3195149) (lf 3195149))) (node (node (lf 352291) (lf 14362476630) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 117660629778496) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892515) (lf 140753864188020) (lf 1892515) (lf 1892515)) (lf 3490133)))) (node (node (node (node (lf 286727) (lf 3309929) (lf 286727) (lf 286727)) (node (lf 100616656707719) (lf 7084324429206577840156) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874309) (lf 9298167936022699835476) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 9002758780282980319240) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004101) (lf 756694358199435294) (lf 13490004101) (lf 13490004101)) (node (lf 3154468879) (lf 100066161770526) (lf 3154468879) (lf 3154468879)) (node (lf 1071978771065159822) (lf 698139315632504846) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1958119) (lf 9002983963562884136974) (lf 1958119) (lf 1958119))) (node (node (lf 14026940559) (lf 963875879145463872) (lf 14026940559) (lf 14026940559)) (node (lf 135802102669463) (lf 9298113868637915480104) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577667287) (lf 138004547862564) (lf 16577667287) (lf 16577667287)) (node (lf 7047159865) (lf 7969930279830390702118) (lf 7047159865) (lf 7047159865))) (node (node (lf 14564139157) (lf 810742500590780460) (lf 14564139157) (lf 14564139157)) (node (lf 8389107741) (lf 7379562419573154644020) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 1044949473161969744) (lf 16980353237) (lf 16980353237)) (node (lf 3408159) (lf 1153056758496673872) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 7822239228152575868956) (lf 2751782921) (lf 2751782921)) (node (lf 15638143177) (lf 137997836386312) (lf 15638143177) (lf 15638143177)) (node (lf 2023655) (lf 8560226073697495678984) (lf 2023655) (lf 2023655))) (node (node (lf 24740957888523) (lf 900812289282998307) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362461229) (lf 116558836432926) (lf 4362461229) (lf 4362461229)) (node (lf 114912724066449) (lf 1130534357884059662) (lf 114912724066449) (lf 114912724066449)) (node (lf 130857723298000) (lf 936831191234150422) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 46731190509573) (lf 13690830915) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825655849) (lf 7379508371979579588652) (lf 3825655849) (lf 3825655849)) (node (lf 6510288981) (lf 1130522264866586662) (lf 6510288981) (lf 6510288981)) (node (lf 141304224653533) (lf 7969930289725995352120) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10478164998020038606860) (lf 11678122030) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 8265006136212335362102) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 1130534362850115672) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 1153055660595642472) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 94567664214060) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 9298077833243826683932) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246155) (lf 1130534357481406472) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 7674512144379207122956) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093893) (lf 11543085091) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579221) (lf 6715398561528040243240) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 1071941933398343700) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 140748628738084) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136283269) (lf 774704907478728732) (lf 117110136283269) (lf 117110136283269)) (node (lf 499739) (lf 7822320301741961707564) (lf 499739) (lf 499739)) (node (lf 680011) (lf 972878684984377400) (lf 680011) (lf 680011)) (node (lf 3350935) (lf 1153055657374416952) (lf 3350935) (lf 3350935))) (node (node (lf 1581215) (lf 1135012668878323776) (lf 1581215) (lf 1581215)) (node (lf 614467) (lf 109964048269376) (lf 614467) (lf 614467)) (node (lf 843877) (lf 1071986464089030764) (lf 843877) (lf 843877)) (lf 3547567))) (node (node (node (lf 1237127) (lf 1179683) (lf 1237127) (lf 1237127)) (node (lf 3020251173) (lf 6420241643651337650206) (lf 3020251173) (lf 3020251173)) (node (lf 8707854109071898132676) (lf 882790748511567884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 8560172032700990390284) (lf 15906676941) (lf 15906676941))) (node (node (lf 96216999387275) (lf 1135006073083625524) (lf 96216999387275) (lf 96216999387275)) (node (lf 1098981675319574676) (lf 7896026211044618059816) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 134705007206549) (lf 1071941933532561430) (lf 134705007206549) (lf 134705007206549)) (node (lf 135805995245751) (lf 1062968266563715108) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14429905047) (lf 864777999537930270) (lf 14429905047) (lf 14429905047)) (node (lf 1466523) (lf 8264961095818015064110) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 972885282054144068) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293455) (lf 9076861041537218084932) (lf 3293455) (lf 3293455))) (node (node (lf 1466531) (lf 6198817663272125448220) (lf 1466531) (lf 1466531)) (node (lf 1026937276964864197) (lf 112163608428616) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1089999768121016482) (lf 7969624018563054534664) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3539287)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 9297933718055750565916) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 138552827412566) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986815079) (lf 7969822176946659196936) (lf 7986815079) (lf 7986815079))) (node (node (lf 110512261177481) (lf 864780749256523806) (lf 110512261177481) (lf 110512261177481)) (node (lf 7449468943) (lf 7896071241543333707806) (lf 7449468943) (lf 7449468943)) (node (lf 184724396580940) (lf 747682759824424974) (lf 184724396580940) (lf 184724396580940)) (node (lf 16040960233) (lf 7674521155976508391444) (lf 16040960233) (lf 16040960233))) (node (node (lf 14026940553) (lf 12885450816) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 9298167911833444024360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134423) (lf 138005084799012) (lf 14430134423) (lf 14430134423)) (node (lf 1024123) (lf 8707836071577133973542) (lf 1024123) (lf 1024123))) (node (node (lf 14564139145) (lf 918828891647868972) (lf 14564139145) (lf 14564139145)) (node (lf 16980123837) (lf 105565196386356) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 1071971070926241872) (lf 16980353181) (lf 16980353181)) (node (lf 3178789) (lf 1153049062452035672) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 7379562406379015110684) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 1130504670667014152) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 1153035862943596552) (lf 7047028777) (lf 7047028777))) (node (node (lf 9887652997285959254020) (lf 11274616867) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 167130062766120) (lf 138549069316126) (lf 167130062766120) (lf 167130062766120)) (node (lf 5839167571) (lf 85222083559444) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 9076770944255903072278) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925139) (lf 14227767363) (lf 12147925139) (lf 12147925139)) (node (lf 4362543145) (lf 98967589650476) (lf 4362543145) (lf 4362543145)) (node (lf 119311441764553) (lf 1130533259983028262) (lf 119311441764553) (lf 119311441764553)) (node (lf 9445872513899808129212) (lf 9076734934150581715000) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386137229) (lf 918833289694380084) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 109963377180726) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401323098192) (lf 1130538760896692312) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3424565) (lf 1153056760375722092) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 100066498052150) (lf 1543577607) (lf 1543577607)) (node (lf 127554691580040) (lf 9298122869240100470812) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928820162573) (lf 1130538755527983112) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 936825693676011532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7526974222789667537028) (lf 918829986595848227) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325255864341) (lf 8264925063722461151272) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974708232082422267924) (lf 1107970730417373204) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664461525) (lf 1062950674377408548) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47830836371475) (lf 864776900026302492) (lf 47830836371475) (lf 47830836371475)) (node (lf 1007679) (lf 112161729380396) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 1062950677531951160) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 8707800059272789360708) (lf 3547567) (lf 3547567))) (node (node (lf 1581213) (lf 1135017066924834888) (lf 1581213) (lf 1581213)) (node (lf 46734412128261) (lf 9298077853035035983936) (lf 46734412128261) (lf 46734412128261)) (node (lf 843843) (lf 1108015261108060268) (lf 843843) (lf 843843)) (lf 3293509))) (node (node (node (lf 1188989884648439812) (lf 756694358065217564) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3020201997) (lf 7527046288075924013086) (lf 3020201997) (lf 3020201997)) (node (lf 8707854107422429315212) (lf 972862741059141644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 8707836057283482812428) (lf 15906480301) (lf 15906480301))) (node (node (lf 11745239183) (lf 864791194952532022) (lf 11745239183) (lf 11745239183)) (node (lf 31339772698647) (lf 7822284270745919422504) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406036) (lf 101165472088100) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805928128694) (lf 1099005860212703268) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1237141) (lf 1134993977180651550) (lf 1237141) (lf 1237141)) (node (lf 2056347) (lf 7822320302841473335342) (lf 2056347) (lf 2056347)) (node (lf 8389402717) (lf 1062957274601717828) (lf 8389402717) (lf 8389402717)) (node (lf 3277077) (lf 8560262142076933308496) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414891845003001860) (lf 7084261378811794538524) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276964839556) (lf 117661166649416) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047258149) (lf 882780298319003656) (lf 7047258149) (lf 7047258149)) (lf 3539291)))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 7527055294175667142684) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745161) (lf 1130480481410842632) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 7674728314962298044424) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739467) (lf 1134996726899245086) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 7896107270340352737310) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206733) (lf 936833944174329870) (lf 15101206733) (lf 15101206733)) (node (lf 16040927441) (lf 7674728321559367811092) (lf 16040927441) (lf 16040927441))) (node (node (lf 10134659219) (lf 963880277192015939) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 6715398563727063498796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 17181925412) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 9076861025044543668262) (lf 2072701) (lf 2072701))) (node (node (lf 253979) (lf 11543904300) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 116560312827956) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 1130538760359821392) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 1153051261475323992) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 8265006121918684200988) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035209) (lf 1130517864806744072) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 1153040260990173192) (lf 15638241481) (lf 15638241481))) (node (node (lf 95118293049483) (lf 783720897659125804) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282405043) (lf 7084324435803647606824) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 1130504671472320532) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 828753594659684388) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147990677) (lf 14362632278) (lf 12147990677) (lf 12147990677)) (node (lf 106115288719529) (lf 7379562415175108132908) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272277) (lf 1107976778201088038) (lf 15101272277) (lf 15101272277)) (node (lf 17248821441) (lf 9002983986652628320312) (lf 17248821441) (lf 17248821441))) (node (node (lf 10551960965571011592206) (lf 864791193677463606) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 116560447045686) (lf 1581121) (lf 1581121)) (node (lf 141302345474265) (lf 1071984265065775208) (lf 141302345474265) (lf 141302345474265)) (lf 3391803))) (node (node (node (lf 2617434119) (lf 109962102702152) (lf 2617434119) (lf 2617434119)) (node (lf 11745468587) (lf 6346436652957855711262) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 698139315498287116) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845393964) (lf 140746883891212) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7527046286980976582788) (lf 1135002774548742190) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702591025331) (lf 7822230227550390878248) (lf 134702591025331) (lf 134702591025331)) (node (lf 117112149942421) (lf 137998775910422) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513980628) (lf 972891874627551268) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671546515) (lf 1008892088102420508) (lf 10671546515) (lf 10671546515)) (node (lf 1548459) (lf 117659287601196) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1098979474550980664) (lf 1827019) (lf 1827019)) (node (lf 3227913) (lf 8560262135479863541828) (lf 3227913) (lf 3227913))) (node (node (lf 1843393) (lf 13691387980) (lf 1843393) (lf 1843393)) (node (lf 97926681115943859833552900) (lf 9298113881832055013440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 1130537662861443182) (lf 1990885) (lf 1990885)) (lf 3211601))) (node (node (node (lf 1188989886728839172) (lf 819744752848519196) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 103365704237196) (lf 7084333437505344225310) (lf 103365704237196) (lf 103365704237196)) (node (lf 1958097) (lf 1062934733606715404) (lf 1958097) (lf 1958097)) (node (lf 139104127393965) (lf 9076861010750892507148) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745222791) (lf 1008906383028650038) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 7822320299542938452008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 114359611818020) (lf 1761367) (lf 1761367)) (node (lf 7986913369) (lf 7231952430489609371686) (lf 7986913369) (lf 7986913369))) (node (node (lf 1777815) (lf 810740301567524904) (lf 1777815) (lf 1777815)) (node (lf 4362575917) (lf 112161863598126) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 1098986071620747332) (lf 8389369933) (lf 8389369933)) (node (lf 3277079) (lf 1153040265822011472) (lf 3277079) (lf 3277079))) (node (node (lf 88858040197222780681601030) (lf 7084306414808068325404) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503909065) (lf 9298113888429124780108) (lf 15503909065) (lf 15503909065)) (node (lf 7852564549) (lf 1098953083654012936) (lf 7852564549) (lf 7852564549)) (lf 3440993))))) (node (node (node (node (node (lf 90117) (lf 3195235) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 92369446043676) (lf 100617059377319) (lf 100617059377319)) (node (lf 126458200129670) (lf 138552156323916) (lf 126458200129670) (lf 126458200129670)) (node (lf 15638241477) (lf 7969741112153366380552) (lf 15638241477) (lf 15638241477))) (node (node (lf 92918464454789) (lf 1134996726765027356) (lf 92918464454789) (lf 92918464454789)) (node (lf 129754989961356) (lf 98966650126366) (lf 129754989961356) (lf 129754989961356)) (node (lf 1958111) (lf 1130537656284774412) (lf 1958111) (lf 1958111)) (node (lf 201218077802542) (lf 7969822180245194080270) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 114908697059469) (lf 954868685058244672) (lf 114908697059469) (lf 114908697059469)) (node (lf 105015777091751) (lf 9298077839840896450600) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384979) (lf 127553751547940) (lf 14564384979) (lf 14564384979)) (node (lf 7852597337) (lf 1153022670817132582) (lf 7852597337) (lf 7852597337))) (node (node (lf 1777813) (lf 1134999474738790440) (lf 1777813) (lf 1777813)) (node (lf 8389107765) (lf 138550143057966) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 140754334285892) (lf 16980386013) (lf 16980386013)) (node (lf 3490077) (lf 9076861048134287851600) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 7084360458003596869660) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564335817) (lf 698140414741495816) (lf 14564335817) (lf 14564335817)) (node (lf 16577847527) (lf 9076680864566774104072) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 783718705078321192) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 112160789856286) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843409) (lf 1130531059349127182) (lf 1843409) (lf 1843409)) (node (lf 17248886993) (lf 9076861015148939018260) (lf 17248886993) (lf 17248886993))) (node (node (lf 1220629) (lf 1135019264605519907) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 8264925065921484406828) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 936839992360697894) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719085) (lf 9002893914660080746552) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 954858788178526254) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 7379562420672666271798) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 1062968269717995608) (lf 14967038111) (lf 14967038111)) (node (lf 3260711) (lf 9003074085033454960744) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 92368640958504) (lf 13221568645) (lf 13221568645)) (node (lf 7046766601) (lf 9298059818845317169180) (lf 7046766601) (lf 7046766601)) (node (lf 13758980235) (lf 1062934733338279944) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 1153051256106614792) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293082253) (lf 963864889196724268) (lf 95118293082253) (lf 95118293082253)) (node (lf 16308920467) (lf 9297933724652820332584) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 1044920335634071572) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566549) (lf 1071947978161569828) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516339626117) (lf 16912449603) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622761) (lf 9298023798844391161900) (lf 12416622761) (lf 12416622761)) (node (lf 761939) (lf 1130511270958104632) (lf 761939) (lf 761939)) (node (lf 3219847) (lf 1153049060304551992) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140077751713934) (lf 900825488254632000) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559289) (lf 7896107289032050409536) (lf 17248559289) (lf 17248559289)) (node (lf 17248821465) (lf 1130538761970434152) (lf 17248821465) (lf 17248821465)) (lf 3440961))) (node (node (node (lf 11208351879) (lf 123156242235488) (lf 11208351879) (lf 11208351879)) (node (lf 15771984011) (lf 8264898036627138740254) (lf 15771984011) (lf 15771984011)) (node (lf 130306960629957) (lf 1130494775330652172) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 8707691942095406694412) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1215997189164187654) (lf 954862087988478004) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1098981675520925874) (lf 7379517376979811090472) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 134704738771093) (lf 1044920335768289302) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041811574325428) (lf 1107999865461932068) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14429708439) (lf 783713206245113886) (lf 14429708439) (lf 14429708439)) (node (lf 1564827) (lf 7084369475098456277038) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 140754334187576) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 9003056050843736145988) (lf 3244301) (lf 3244301))) (node (node (lf 417827) (lf 1135030261064368224) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 9298167925027583557696) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 140754334679156) (lf 1990891) (lf 1990891)) (lf 3539285)))) (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 127005875314855) (lf 7379472334386467536924) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 123159530176596) (lf 44535120437257) (lf 44535120437257)) (node (lf 1099008067021611204) (lf 1153012773199069192) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 110512261111941) (lf 783715955963707422) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468971) (lf 7379562407478526738462) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 698140415144149006) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 1153040261392826382) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 1135012667535654947) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418983) (lf 116559507521576) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384919) (lf 130852286480420) (lf 14564384919) (lf 14564384919)) (node (lf 1693418338862694456) (lf 8560226090190170095654) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1515657) (lf 819749699845537836) (lf 1515657) (lf 1515657)) (node (lf 12953559221) (lf 7527136372163099492404) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 1130531063778312272) (lf 14832803997) (lf 14832803997)) (node (lf 3440927) (lf 8707908156658962727000) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 7046766631) (lf 7896026204447548293148) (lf 7046766631) (lf 7046766631)) (node (lf 14564270217) (lf 747682759421771784) (lf 14564270217) (lf 14564270217)) (node (lf 16577781927) (lf 8707800026287440527368) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932939) (lf 900812289283219496) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362461225) (lf 9298122870339612098590) (lf 4362461225) (lf 4362461225)) (node (lf 15101206733) (lf 1098963530759962638) (lf 15101206733) (lf 15101206733)) (node (lf 140753462198480) (lf 7231952421693516349462) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 46732801187861) (lf 963886874261880899) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542185) (lf 7527082324569524437036) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 1044926383417786406) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131228) (lf 8560226100085774745656) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663780156267462668) (lf 819754097892048948) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 9298023804341949300790) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348696) (lf 1098997066737025112) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211569) (lf 1153056760107286632) (lf 3211569) (lf 3211569)))) (node (node (node (lf 882786900221427845) (lf 95668451541038) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 128105521160329) (lf 112160655638556) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 1098963530357309448) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 6789077436038792790028) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 11544059948) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864371) (lf 7084333443002902364200) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 1130534358286712852) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 882806686598234148) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822230220957683957892) (lf 783712106733486108) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1007677) (lf 109962706092076) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 1130522266074546232) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3416479) (lf 1153056756886061112) (lf 3416479) (lf 3416479))) (node (node (lf 1843359) (lf 12886081600) (lf 1843359) (lf 1843359)) (node (lf 680003) (lf 7822338327135587500096) (lf 680003) (lf 680003)) (node (lf 876645) (lf 1130534364192292972) (lf 876645) (lf 876645)) (lf 3178821))) (node (node (node (lf 1368199) (lf 1335440) (lf 1368199) (lf 1368199)) (node (lf 3020251149) (lf 6641602572536254922782) (lf 3020251149) (lf 3020251149)) (node (lf 8117504253868195217548) (lf 1130511268005314572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 7969930265536739541004) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956875) (lf 12080930868) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675520925844) (lf 8264961092519480180776) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704470204565) (lf 140754333909014) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805189939383) (lf 1098997064119549988) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782145171) (lf 900806796556959774) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 100067235512366) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 1130522266879852612) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 1153051260133146692) (lf 3326223) (lf 3326223))) (node (node (lf 29140078370853) (lf 6346391615862070296604) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284611965060) (lf 9298113886230101524552) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1876069) (lf 8707493781512778776584) (lf 1876069) (lf 1876069)) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 94568469331996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333810761) (lf 138553498501216) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 8560117987306438590472) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490266249) (lf 954852741804097566) (lf 13490266249) (lf 13490266249)) (node (lf 61026049777679) (lf 8265006123018195828766) (lf 61026049777679) (lf 61026049777679)) (node (lf 184724396580936) (lf 1130494775464869902) (lf 184724396580936) (lf 184724396580936)) (node (lf 17248936173) (lf 936830091722522644) (lf 17248936173) (lf 17248936173))) (node (node (lf 936828446616682632) (lf 918844286085726280) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925158) (lf 123156577386536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716439) (lf 135250333057060) (lf 16577716439) (lf 16577716439)) (node (lf 2072827) (lf 8781623047872106397734) (lf 2072827) (lf 2072827))) (node (node (lf 972878684649324680) (lf 954857688666898476) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12685058221) (lf 109963242962996) (lf 12685058221) (lf 12685058221)) (node (lf 9298167940976408625308) (lf 1130534362313244752) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3195173) (lf 8781713147352444665944) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 3825541157) (lf 7527136358968959959068) (lf 3825541157) (lf 3825541157)) (node (lf 114912455598217) (lf 882790748243132424) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282128667113555558440) (lf 8560262102494514708488) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9887797121270128132100) (lf 11275624488) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 167130062749736) (lf 6420241649148895789096) (lf 167130062749736) (lf 167130062749736)) (node (lf 14430150867) (lf 137998641692692) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 1153040261929697302) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 1008923975214694486) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719541) (lf 7084369473998944649260) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564384981) (lf 1071947981182058534) (lf 14564384981) (lf 14564384981)) (node (lf 9335178535360133824700) (lf 8560262128882793775160) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506572181645) (lf 954862086713409588) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292319) (lf 9298077847537477845046) (lf 12819292319) (lf 12819292319)) (node (lf 15101321433) (lf 140754334449752) (lf 15101321433) (lf 15101321433)) (node (lf 3424567) (lf 1153056760912593012) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 105562780467235) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 117658213859356) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551661581) (lf 140747891343368) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 972854491231846412) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 918829992434565166) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 95668786282536) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 140747891441684) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664461493) (lf 140749836845092) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447049751) (lf 900805697045331996) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 7896161321232462676012) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 1130533261190987832) (lf 2056413) (lf 2056413)) (node (lf 3383707) (lf 9002947964452679057476) (lf 3383707) (lf 3383707))) (node (node (lf 1843357) (lf 13422952520) (lf 1843357) (lf 1843357)) (node (lf 97926681115943860034904130) (lf 112163071557696) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 1130538762238869612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342661))) (node (node (node (lf 9740205152082650513412) (lf 774708756574732316) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7315234853) (lf 7822194193255813709854) (lf 7315234853) (lf 7315234853)) (node (lf 8707854109071898083468) (lf 1130522263121756172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 9002983962463372509196) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671480971) (lf 900819991971561526) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508519) (lf 8265006128515753967656) (lf 65424767508519) (lf 65424767508519)) (node (lf 9002984002601856041108) (lf 138001057775652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1112522164304265398) (lf 140753058463780) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10134659209) (lf 10604380190) (lf 10134659209) (lf 10134659209)) (node (lf 9224227824150015983770) (lf 7896107279136445759534) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321693) (lf 1130533261996294212) (lf 6510321693) (lf 6510321693)) (node (lf 3162391) (lf 8707836094666878156880) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414894044026257412) (lf 86871887822876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1761481) (lf 9298167929425630068808) (lf 1761481) (lf 1761481)) (node (lf 7852630117) (lf 936823494652755976) (lf 7852630117) (lf 7852630117)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3244399) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 7822203199355556839452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399365) (lf 698136016694919176) (lf 14027399365) (lf 14027399365)) (node (lf 16040927463) (lf 7969876220142187741192) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 10940039198) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 109961766567966) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712333) (lf 1130517865209397262) (lf 1712333) (lf 1712333)) (node (lf 17248936145) (lf 8707800032884510294036) (lf 17248936145) (lf 17248936145))) (node (node (lf 14161191059) (lf 13423108168) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 7379481350381815316524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 828753601303609382) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347548) (lf 7674728341350577111096) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1286299) (lf 819750799357165614) (lf 1286299) (lf 1286299)) (node (lf 16980091053) (lf 117659824472116) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 140751448268880) (lf 6376054815) (lf 6376054815)) (node (lf 3326245) (lf 9076897081329353392216) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 89620667826204) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999397) (lf 9298023790048298139676) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906121) (lf 972862740790706184) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241449) (lf 8707908112678497615880) (lf 15638241449) (lf 15638241449))) (node (node (lf 112710479093899) (lf 810742501865848876) (lf 112710479093899) (lf 112710479093899)) (node (lf 12148170899) (lf 7379472340983537303592) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 882790749048438804) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 936839987327189028) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295474325) (lf 14362001475) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 7527136367765052981292) (lf 12953526455) (lf 12953526455)) (node (lf 14564368585) (lf 1130538757541249062) (lf 14564368585) (lf 14564368585)) (node (lf 141304157438144) (lf 9076770962947600744504) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10551960982613777399830) (lf 918834389206007862) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 123157516910646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305049) (lf 1130534363923857512) (lf 15101305049) (lf 15101305049)) (lf 3522875))) (node (node (node (lf 9597689991) (lf 112161125957708) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 6420223629252828135454) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 698140415009931276) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484331) (lf 7674593209172499939340) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171471) (lf 11677319203) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 8264952085320225423400) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510599237829) (lf 747682760361295894) (lf 121510599237829) (lf 121510599237829)) (node (lf 1135041812513980596) (lf 1044949469739221028) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159251) (lf 1134992877669023772) (lf 12282159251) (lf 12282159251)) (node (lf 1548443) (lf 123156845821996) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 1130537659237564472) (lf 2056415) (lf 2056415)) (node (lf 3260681) (lf 8707836088069808390212) (lf 3260681) (lf 3260681))) (node (node (lf 1008911880251736208) (lf 963886878154211412) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 117111747322053) (lf 116561118134336) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 1108016360619688046) (lf 1876131) (lf 1876131)) (lf 3244369))) (node (node (node (lf 9731907719) (lf 864780749122306076) (lf 9731907719) (lf 9731907719)) (node (lf 129754989961386) (lf 8264925058224903012382) (lf 129754989961386) (lf 129754989961386)) (node (lf 1712271) (lf 1130533258238197772) (lf 1712271) (lf 1712271)) (node (lf 9298226494919463764140) (lf 1153055654421626892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745353871) (lf 12214255651) (lf 11745353871) (lf 11745353871)) (node (lf 93696104703966975552176150) (lf 7896107275837910876200) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254295) (lf 138002668584996) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913337) (lf 7674674288259443916838) (lf 7986913337) (lf 7986913337))) (node (node (lf 12416376969) (lf 864783497096069160) (lf 12416376969) (lf 12416376969)) (node (lf 4362575901) (lf 116559910174766) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 1130537660042870852) (lf 6241755165) (lf 6241755165)) (node (lf 3293463) (lf 8707908152260916215888) (lf 3293463) (lf 3293463))) (node (node (lf 88859811120685952419553314) (lf 7379454319987958022172) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14430052487) (lf 116561923440716) (lf 14430052487) (lf 14430052487)) (node (lf 7852564517) (lf 1107960283042971656) (lf 7852564517) (lf 7852564517)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3178857) (lf 155653) (lf 155653)) (node (lf 96218610196615) (lf 6420241642551826022428) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 9298122900026426048596) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 8560036922513145774088) (lf 16443613413) (lf 16443613413))) (node (node (lf 110510650499205) (lf 10940022812) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 7084369466302363254814) (lf 1433647) (lf 1433647)) (node (lf 1826959) (lf 1107970729880502284) (lf 1826959) (lf 1826959)) (node (lf 1958123) (lf 1153022669206519822) (lf 1958123) (lf 1958123))) (node (node (lf 9731956873) (lf 963875879145439267) (lf 9731956873) (lf 9731956873)) (node (lf 101717107859607) (lf 112161460944936) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 138004279394340) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852597305) (lf 7674728331454972461094) (lf 7852597305) (lf 7852597305))) (node (node (lf 12416360585) (lf 11275468840) (lf 12416360585) (lf 12416360585)) (node (lf 4094009373) (lf 7379517383576880857140) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 972891879123910736) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 1153051260938453072) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 98966515908636) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638077641) (lf 1130485978969063432) (lf 15638077641) (lf 15638077641)) (node (lf 1958119) (lf 1153029265873731592) (lf 1958119) (lf 1958119))) (node (node (lf 7453250302387237781643) (lf 810740302842593320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 7896161313535881281566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712273) (lf 1062934733740933134) (lf 1712273) (lf 1712273)) (node (lf 1153052362330144976) (lf 1153055654958497812) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 29139004465171) (lf 1135019267223158860) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953558569) (lf 95669054717996) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401673) (lf 1130517866820010022) (lf 5973401673) (lf 5973401673)) (node (lf 141304224719069) (lf 9076680890955053170744) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164980977407000588) (lf 963865987433283630) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592303) (lf 7527136373262611120182) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 1130533263338471512) (lf 1826975) (lf 1826975)) (node (lf 3309863) (lf 9076861061328427384936) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 94567664025635) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335497) (lf 109961632350236) (lf 101716168335497) (lf 101716168335497)) (node (lf 1925323) (lf 1130533257969762312) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 1153055654153191432) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552868493) (lf 1135001672419213347) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929043885775664726162) (lf 94569274638376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 1130531059751780372) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566517) (lf 1098969576328445988) (lf 8389566517) (lf 8389566517))) (node (node (lf 117108525670533) (lf 711654512695427100) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526441) (lf 105564659515436) (lf 12953526441) (lf 12953526441)) (node (lf 778323) (lf 936849887965347896) (lf 778323) (lf 778323)) (node (lf 3227907) (lf 9076861034940148318264) (lf 3227907) (lf 3227907))) (node (node (lf 1302685) (lf 918839886764146752) (lf 1302685) (lf 1302685)) (node (lf 1153027620231151800) (lf 8265042170506912530496) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821457) (lf 140753058881640) (lf 17248821457) (lf 17248821457)) (lf 3506497))) (node (node (node (lf 1171591) (lf 138548129792035) (lf 1171591) (lf 1171591)) (node (lf 8633859947400709554314) (lf 9297915704756752678942) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 828747552983023628) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307900154029) (lf 9002839847275296391180) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1215997190170861578) (lf 963869282075697204) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 9002857885867424759956) (lf 7527091329569755938856) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 1130531059885998102) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 140751447654436) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 810734804009386014) (lf 12282159239) (lf 12282159239)) (node (lf 2056383) (lf 7379517380278345973806) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 936856485035114564) (lf 2056395) (lf 2056395)) (node (lf 3162383) (lf 9076843027138708570180) (lf 3162383) (lf 3162383))) (node (node (lf 1368227) (lf 15033565280) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 123158187999296) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 140753998405750) (lf 1925283) (lf 1925283)) (lf 3359063)))) (node (node (node (node (lf 286731) (lf 3178861) (lf 286731) (lf 286731)) (node (lf 100617059360903) (lf 7527046286976412385308) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745221) (lf 138552693194836) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 7231952413996934955016) (lf 1892455) (lf 1892455))) (node (node (lf 11342585993) (lf 810737553727979550) (lf 11342585993) (lf 11342585993)) (node (lf 3154436111) (lf 7527136360068471586846) (lf 3154436111) (lf 3154436111)) (node (lf 53331750395977) (lf 85221680906254) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958063) (lf 8707908115977032499214) (lf 1958063) (lf 1958063))) (node (node (lf 114908697043081) (lf 1135012670153392192) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802505322663) (lf 8265105207707556298792) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 138004682096676) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338057388088) (lf 8707800042780114944038) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1777801) (lf 864785696119324716) (lf 1777801) (lf 1777801)) (node (lf 12953559213) (lf 7822284277342989189172) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 1062963871671484496) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 9003056061838852423768) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 9297978754052024352796) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012041) (lf 1130494775062216712) (lf 15638012041) (lf 15638012041)) (node (lf 1892519) (lf 9002947931467330224136) (lf 1892519) (lf 1892519))) (node (node (lf 24740957888517) (lf 918826693899681832) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362444841) (lf 117658348077086) (lf 4362444841) (lf 4362444841)) (node (lf 14027432081) (lf 1107970730014720014) (lf 14027432081) (lf 14027432081)) (node (lf 140753462165712) (lf 7969822184643240591382) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 10182836931262867980292) (lf 1008922875703066708) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362543157) (lf 7822230229749414133804) (lf 4362543157) (lf 4362543157)) (node (lf 6510288969) (lf 1130531060959739942) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345131196) (lf 8707800052675719594040) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537312397) (lf 864790094165835828) (lf 10537312397) (lf 10537312397)) (node (lf 12953575607) (lf 105565330604086) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 1130537661385048152) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 9076870070726705397868) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 98966986424372) (lf 1105927) (lf 1105927)) (node (lf 101166412513416) (lf 9298113862040845713436) (lf 101166412513416) (lf 101166412513416)) (node (lf 59928820162629) (lf 1130537656016338952) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 747674506507878412) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552966797) (lf 900815587817930787) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638464533) (lf 7379481348182792060968) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 1098963531162615828) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576181) (lf 936849882931986468) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 810733704497758236) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 7822338316140471222316) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1044936279022436408) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 7969930296323065118788) (lf 3449251) (lf 3449251))) (node (node (lf 15100797073) (lf 918844284810657864) (lf 15100797073) (lf 15100797073)) (node (lf 1613893) (lf 7896125303430559924288) (lf 1613893) (lf 1613893)) (node (lf 827427) (lf 1099008061853302892) (lf 827427) (lf 827427)) (lf 3195205))) (node (node (node (lf 1122313) (lf 1179715) (lf 1122313) (lf 1122313)) (node (lf 7315234859) (lf 6715389548831227346974) (lf 7315234859) (lf 7315234859)) (node (lf 8707800064226900869260) (lf 936833944040112140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 8707800028486463782924) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731956871) (lf 12080144436) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 9297978760649094119464) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 91269867290660) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805928259798) (lf 140751984590884) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118209782210711) (lf 918821195066474526) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 8265006131814288850990) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 1044942876092203076) (lf 6510321749) (lf 6510321749)) (node (lf 3178773) (lf 1153055658179723332) (lf 3178773) (lf 3178773))) (node (node (lf 88253503491431971867082756) (lf 6420178592157042720796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878649892996) (lf 116561655005256) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315726437) (lf 7969633025762309292040) (lf 7315726437) (lf 7315726437)) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447522) (lf 6715398554930970476572) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933703852041) (lf 129752774959212) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986864231) (lf 8707691939896383438856) (lf 7986864231) (lf 7986864231))) (node (node (lf 7379454313395251101828) (lf 963859941058854942) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218744414351) (lf 9298023791147809767454) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513262256791060552) (lf 882790748645785614) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040960209) (lf 7674593213570546450452) (lf 16040960209) (lf 16040960209))) (node (node (lf 1204243) (lf 954873083104755784) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 138549740404776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577650839) (lf 138005219033124) (lf 16577650839) (lf 16577650839)) (node (lf 2056435) (lf 8707908129171172032550) (lf 2056435) (lf 2056435))) (node (node (lf 1269787) (lf 963864887921655852) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 9298077846437966217268) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 1130537660848177232) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 9003074076237361938520) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 2751766537) (lf 7822284264148849655836) (lf 2751766537) (lf 2751766537)) (node (lf 128107668906181) (lf 1130511267736879112) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 8707836055084459556872) (lf 15638257865) (lf 15638257865))) (node (node (lf 95117487743115) (lf 783720896249823267) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 6641602578033813061672) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 747682760227078164) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 9076861016248450646038) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626131) (lf 1135024762163740707) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107974313) (lf 9297978762848117375020) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272279) (lf 1130534359494672422) (lf 15101272279) (lf 15101272279)) (node (lf 17249050849) (lf 8707836081472738623544) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117414155484147122316) (lf 1135006071808557108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 112162400469046) (lf 12819226783) (lf 12819226783)) (node (lf 17248821471) (lf 1062977065811017832) (lf 17248821471) (lf 17248821471)) (lf 3506487))) (node (node (node (lf 1543626759) (lf 105564056191040) (lf 1543626759) (lf 1543626759)) (node (lf 1044936279962468488) (lf 123155772080156) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344237589254090412032012) (lf 140754333794312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 1062926485121433612) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046286980976582794) (lf 918829986596020270) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93091568025198314593337364) (lf 6715425583125804515368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530437) (lf 140754333892628) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664330421) (lf 936856480001851428) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777031044682629126) (lf 918820095554846748) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564861) (lf 116559775957036) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 1071957876786708536) (lf 1810587) (lf 1810587)) (node (lf 3178761) (lf 9076734940747651481668) (lf 3178761) (lf 3178761))) (node (node (lf 1581201) (lf 954875280852942924) (lf 1581201) (lf 1581201)) (node (lf 97926681079912863791333380) (lf 7896161332227578953792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 140754334613612) (lf 1892581) (lf 1892581)) (lf 3391821))) (node (node (node (lf 9740205152082650513412) (lf 783715955829489692) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7315234829) (lf 7895981169550786134046) (lf 7315234829) (lf 7315234829)) (node (lf 1712331) (lf 1044920335097200652) (lf 1712331) (lf 1712331)) (node (lf 139104127590573) (lf 1153040261258608652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222795) (lf 954863187500105782) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508503) (lf 105564391079976) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 107762541953060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805122822326) (lf 1108015258624950308) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1237129) (lf 774711504548495400) (lf 1237129) (lf 1237129)) (node (lf 1548349) (lf 109962840309806) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1071964473856475204) (lf 8389369941) (lf 8389369941)) (node (lf 3211543) (lf 9002983999846767853648) (lf 3211543) (lf 3211543))) (node (node (lf 1368103) (lf 6346436651858344083484) (lf 1368103) (lf 1368103)) (node (lf 1892553) (lf 123158724870216) (lf 1892553) (lf 1892553)) (node (lf 7315693637) (lf 972852292208590856) (lf 7315693637) (lf 7315693637)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 7895990175650529263644) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 1130481580922486792) (lf 14564270277) (lf 14564270277)) (node (lf 16577798375) (lf 8560172030501967134728) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 10603749406) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 7822338308443889827870) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027432081) (lf 972862741193359374) (lf 14027432081) (lf 14027432081)) (node (lf 17248919785) (lf 8707836061681529323540) (lf 17248919785) (lf 17248919785))) (node (node (lf 14161207443) (lf 13422362691) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 7527055302971760164908) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 1130504672680280102) (lf 48934106603593) (lf 48934106603593)) (node (lf 14020088513050675216444) (lf 7969876246530466807864) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1302683) (lf 864786795630952494) (lf 1302683) (lf 1302683)) (node (lf 16980091037) (lf 9298167918430513791028) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 140754334384208) (lf 15101321431) (lf 15101321431)) (node (lf 3162407) (lf 1153055659521900632) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 89620802043934) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 105563585773596) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 1130522262853320712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638012073) (lf 9076842994153359736840) (lf 15638012073) (lf 15638012073))) (node (node (lf 112711552835723) (lf 900814494413422636) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308936883) (lf 7527046293573482151976) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 1130511268542185492) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 972868784883023908) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147925125) (lf 1135030262339436640) (lf 12147925125) (lf 12147925125)) (node (lf 12416639145) (lf 7822284272944942678060) (lf 12416639145) (lf 12416639145)) (node (lf 15101272265) (lf 140748629696550) (lf 15101272265) (lf 15101272265)) (node (lf 3162371) (lf 1153040264211398712) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777399822) (lf 954863186225037366) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17248559295) (lf 138550679928886) (lf 17248559295) (lf 17248559295)) (node (lf 15101305041) (lf 1099005862830047336) (lf 15101305041) (lf 15101305041)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 116559172468820) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 6715371534432717832222) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323589) (lf 85221546688524) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 7231952416195958210572) (lf 15906726093) (lf 15906726093))) (node (node (lf 25840603750411) (lf 11678277678) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025301) (lf 9297969753449839362088) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007239381) (lf 882790749182656534) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041812513849524) (lf 1062963868517138468) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14429642899) (lf 10470162460) (lf 14429642899) (lf 14429642899)) (node (lf 2056381) (lf 138550008840236) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 1107986673805738040) (lf 1826971) (lf 1826971)) (node (lf 3293449) (lf 9002983993249698086980) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 1135023663994601556) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 8265105220901695832128) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 140753461534830) (lf 1925351) (lf 1925351)) (lf 3391829))) (node (node (node (lf 92918464454791) (lf 954852741669879836) (lf 92918464454791) (lf 92918464454791)) (node (lf 129753983303820) (lf 95668115193886) (lf 129753983303820) (lf 129753983303820)) (node (lf 16040730767) (lf 1071941932861472780) (lf 16040730767) (lf 16040730767)) (node (lf 201218077835366) (lf 747675606019506190) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 6420178585566483398790) (lf 12215148598) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730989123407757334) (lf 9298059825442386935848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856315822162) (lf 118757658394660) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 7986815065) (lf 7969822193439333613606) (lf 7986815065) (lf 7986815065))) (node (node (lf 14564139159) (lf 900812294115098664) (lf 14564139159) (lf 14564139159)) (node (lf 8389140541) (lf 8265105211006091182126) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 1107993270875504708) (lf 8389369885) (lf 8389369885)) (node (lf 3375389) (lf 9003056057440805912656) (lf 3375389) (lf 3375389))) (node (node (lf 88859811084653856798556166) (lf 7822176177757792567324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1892567) (lf 9298122895628379537484) (lf 1892567) (lf 1892567)) (node (lf 6778560549) (lf 140746615455752) (lf 6778560549) (lf 6778560549)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 6715389547731715719196) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852101) (lf 117661971955796) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676933) (lf 8707610875103090622472) (lf 15906676933) (lf 15906676933))) (node (node (lf 11342520453) (lf 10469531676) (lf 11342520453) (lf 11342520453)) (node (lf 3154468903) (lf 8264961087021922041886) (lf 3154468903) (lf 3154468903)) (node (lf 1958031) (lf 140747891376140) (lf 1958031) (lf 1958031)) (node (lf 16040943791) (lf 8707836058382994440206) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059465) (lf 963875884313002048) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669479) (lf 7896161319033439420456) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967054551) (lf 129752774836260) (lf 14967054551) (lf 14967054551)) (node (lf 7852466233) (lf 8560172046994641551398) (lf 7852466233) (lf 7852466233))) (node (node (lf 14563844233) (lf 783720902826508332) (lf 14563844233) (lf 14563844233)) (node (lf 8389107757) (lf 8264961099116549947444) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 1130522267685158992) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 1153055658985029712) (lf 3359007) (lf 3359007)))) (node (node (node (lf 729663413244969092) (lf 3539321) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3825541159) (lf 7084369465202851627036) (lf 3825541159) (lf 3825541159)) (node (lf 14027399305) (lf 85221278253064) (lf 14027399305) (lf 14027399305)) (node (lf 16040911015) (lf 7969930263337716285448) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 864783498371137576) (lf 1155085) (lf 1155085)) (node (lf 3154485289) (lf 9298113863140357341214) (lf 3154485289) (lf 3154485289)) (node (lf 14027432137) (lf 1071941932995690510) (lf 14027432137) (lf 14027432137)) (node (lf 140753462198504) (lf 828744798566645782) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 46731190509587) (lf 13691543628) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543159) (lf 7084360466799689891884) (lf 4362543159) (lf 4362543159)) (node (lf 53332287332425) (lf 972868789379727398) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224719037) (lf 1153029269094957112) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10478164998020038606868) (lf 1135002773273673774) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592287) (lf 7822284278442500816950) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1071975468972752984) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 9076897090125446414440) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 94568939913260) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160359) (lf 7822338307344378200092) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663115) (lf 1071941932593037320) (lf 1663115) (lf 1663115)) (node (lf 15906726091) (lf 1153056753664835592) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049477) (lf 1135001675037114412) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 6641611585233067819048) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 1062934734143586324) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 1107976775717404708) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136348821) (lf 756690508969213980) (lf 117110136348821) (lf 117110136348821)) (node (lf 516157) (lf 7527172396562072010796) (lf 516157) (lf 516157)) (node (lf 778315) (lf 1130517868027969592) (lf 778315) (lf 778315)) (node (lf 3260675) (lf 9076897063737167347768) (lf 3260675) (lf 3260675))) (node (node (lf 1302673) (lf 954868683783176256) (lf 1302673) (lf 1302673)) (node (lf 565315) (lf 9298059838636526469184) (lf 565315) (lf 565315)) (node (lf 9445746397716005191888) (lf 140754334580840) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522881))) (node (node (node (lf 11208417415) (lf 138549405024380) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 92369580261406) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1130504670935449612) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484325) (lf 7969876222341210996748) (lf 16980484325) (lf 16980484325))) (node (node (lf 1215997190170861574) (lf 1008905283517022260) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1098979476296319124) (lf 7822239234749645635624) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510330671253) (lf 1062934734277804054) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 1044953867785797668) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 819742003264143390) (lf 14429642887) (lf 14429642887)) (node (lf 1466539) (lf 7527091332868290822190) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 1130517868833275972) (lf 1663131) (lf 1663131)) (node (lf 3244303) (lf 9003074065242245660740) (lf 3244303) (lf 3244303))) (node (node (lf 1400995) (lf 16912613500) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 138551351017536) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 140754334695542) (lf 1990819) (lf 1990819)) (lf 3424599)))) (node (node (node (node (lf 286739) (lf 3195245) (lf 286739) (lf 286739)) (node (lf 127005875364007) (lf 7822194192156302082076) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 123159664394326) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 7674674271766769500168) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490069641) (lf 819744752982736926) (lf 13490069641) (lf 13490069641)) (node (lf 7449468967) (lf 7822284265248361283614) (lf 7449468967) (lf 7449468967)) (node (lf 184723389907016) (lf 137998239039502) (lf 184723389907016) (lf 184723389907016)) (node (lf 16040943791) (lf 9076861011850404134926) (lf 16040943791) (lf 16040943791))) (node (node (lf 14026940557) (lf 12886237248) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 117659019165736) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650899) (lf 134150821412900) (lf 16577650899) (lf 16577650899)) (node (lf 1693417238545760312) (lf 8560262118987189125158) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1777849) (lf 900814493138354220) (lf 1777849) (lf 1777849)) (node (lf 12953559197) (lf 8265006135112823734324) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 1130533262801600592) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 9076843038133824847960) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 100066027552796) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311039013061) (lf 828747552714588168) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 9076734907762302648328) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 1134999476013858856) (lf 42334217805837) (lf 42334217805837)) (node (lf 167128854790184) (lf 123155906297886) (lf 167128854790184) (lf 167128854790184)) (node (lf 14027399313) (lf 140747891392526) (lf 14027399313) (lf 14027399313)) (node (lf 140753327947984) (lf 9002983967960930648086) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 10182981059645083369476) (lf 1135023665269669972) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3825639465) (lf 8264952087519248678956) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509781) (lf 1062940781927301158) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513900345000124) (lf 9002947957855609290808) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832345229) (lf 900818891184865332) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 7896107283534492270646) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315920) (lf 1108004265991782488) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309873) (lf 9076897092324469669996) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1006706695) (lf 100065222246435) (lf 1006706695) (lf 1006706695)) (node (lf 127555698237606) (lf 116558702215196) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535388872717) (lf 1107970729612066824) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 828739301008506892) (lf 15772246187) (lf 15772246187))) (node (node (lf 6346382602072256233604) (lf 900815593925050414) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325255864357) (lf 7822203205952626606120) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 1130537656821645332) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706483601589) (lf 1044936275599491108) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30238650327059) (lf 819740903752515612) (lf 30238650327059) (lf 30238650327059)) (node (lf 516123) (lf 9298077842039919706156) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 1130531062167699512) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 8560226106682844512324) (lf 3514795) (lf 3514795))) (node (node (lf 1286289) (lf 954873081829687368) (lf 1286289) (lf 1286289)) (node (lf 46734412161093) (lf 8265060184905422045248) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 1130537662727225452) (lf 876647) (lf 876647)) (lf 3227973))) (node (node (node (lf 1188972292462395396) (lf 734173611149213724) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926403964941) (lf 7084324430306089467934) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132620) (lf 1130517865075179532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484269) (lf 8560262104693537964044) (lf 16980484269) (lf 16980484269))) (node (node (lf 96217938927759) (lf 864791188308672547) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772796951) (lf 100066832859176) (lf 31339772796951) (lf 31339772796951)) (node (lf 8117540287063797563540) (lf 137999849668644) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805928259766) (lf 1062977062656868388) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 7896026205551422750854) (lf 954849992085504030) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056363) (lf 105564793733166) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 1130531062973005892) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 1153056757691367492) (lf 3195157) (lf 3195157))) (node (node (lf 88255274378863047984037892) (lf 6715326497336932417564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276696404100) (lf 9298122893429356281928) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7047258181) (lf 828737101985251336) (lf 7047258181) (lf 7047258181)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 7379481341585722294300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874249) (lf 698134917183275016) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 1153022668803866632) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 1008895937332641822) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 105563719991326) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 1130511268139532302) (lf 14027432137) (lf 14027432137)) (node (lf 17248936169) (lf 7231952420594004721684) (lf 17248936169) (lf 17248936169))) (node (node (lf 1543675923) (lf 963880282359513160) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 6641611587432091074604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 17181138980) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 1153049059096592422) (lf 2056427) (lf 2056427))) (node (node (lf 237595) (lf 1135001673762045996) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 8265096207105371308084) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 1107999867945271376) (lf 6510338135) (lf 6510338135)) (node (lf 3260709) (lf 9076861052532334362712) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 7046766629) (lf 7896071240443822080028) (lf 7046766629) (lf 7046766629)) (node (lf 128106595131529) (lf 936833943771676680) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257833) (lf 9002983960264349253640) (lf 15638257833) (lf 15638257833))) (node (node (lf 112709673787531) (lf 783720904101576748) (lf 112709673787531) (lf 112709673787531)) (node (lf 3691421747) (lf 6715389554328785485864) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 828747553519894548) (lf 14295916691) (lf 14295916691)) (node (lf 16443662515) (lf 1153055655092715542) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283283) (lf 1135024764781297750) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639157) (lf 100067101294636) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 1098969578946330662) (lf 14564384969) (lf 14564384969)) (node (lf 17249050817) (lf 8781623057767711047736) (lf 17249050817) (lf 17249050817))) (node (node (lf 1302559) (lf 12080775220) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 9298113876334496874550) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709890961617) (lf 1130533264412213352) (lf 123709890961617) (lf 123709890961617)) (lf 3359035))) (node (node (node (lf 2617368583) (lf 109960827043875) (lf 2617368583) (lf 2617368583)) (node (lf 127555698237576) (lf 138548935098396) (lf 127555698237576) (lf 127555698237576)) (node (lf 130305886871749) (lf 698136016963354636) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429720636300764741676) (lf 1098955282677268492) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7527046286980775231620) (lf 1008901984982138926) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593222676) (lf 7379508369780556333096) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319301) (lf 85222217777174) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 1044942872669356068) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256777044238822162438) (lf 954848892573876252) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548467) (lf 9298122878036193493036) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 1130534360702631992) (lf 1827027) (lf 1827027)) (node (lf 3211529) (lf 1153035866970128452) (lf 3211529) (lf 3211529))) (node (node (lf 1843345) (lf 1135019265948090444) (lf 1843345) (lf 1843345)) (node (lf 97926681115941660810297348) (lf 8265096213702441074752) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1099009161364930670) (lf 1925349) (lf 1925349)) (lf 3440973))) (node (node (node (lf 1188989886728839174) (lf 810737553593761820) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 59926403915789) (lf 94568603549726) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827025) (lf 1130531059214909452) (lf 1827025) (lf 1827025)) (node (lf 130307497500845) (lf 9003056020057410568204) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671480967) (lf 963870381587324982) (lf 10671480967) (lf 10671480967)) (node (lf 65424633159703) (lf 7527172394363048755240) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834291348) (lf 138001863180324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913385) (lf 140753863868452) (lf 7986913385) (lf 7986913385))) (node (node (lf 1515671) (lf 783718703803252776) (lf 1515671) (lf 1515671)) (node (lf 4362575925) (lf 7822338317239982850094) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 1130534361507938372) (lf 6241820701) (lf 6241820701)) (node (lf 3227927) (lf 9076770976141740277840) (lf 3227927) (lf 3227927))) (node (node (lf 30239724216359) (lf 6715371533333206204444) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646727) (lf 138551887888456) (lf 1646727) (lf 1646727)) (node (lf 7315693605) (lf 1062924286098178056) (lf 7315693605) (lf 7315693605)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 8264925057125391384604) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 698139315229851656) (lf 15638012101) (lf 15638012101)) (node (lf 1908967) (lf 8707745983091911983112) (lf 1908967) (lf 1908967))) (node (node (lf 13624254603) (lf 774711505823563816) (lf 13624254603) (lf 13624254603)) (node (lf 1071952929991475342) (lf 7896125284738862252062) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206729) (lf 1130522263255973902) (lf 15101206729) (lf 15101206729)) (node (lf 15906709713) (lf 1153040261795479572) (lf 15906709713) (lf 15906709713))) (node (node (lf 14161436819) (lf 963882481382768716) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 7822203208151649861676) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401685) (lf 882796796832153638) (lf 5973401685) (lf 5973401685)) (node (lf 14020088513050138345532) (lf 8707746009480191049784) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269907) (lf 900815592649981998) (lf 1269907) (lf 1269907)) (node (lf 9298023808193998979228) (lf 123157382692916) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843423) (lf 1044953871208480856) (lf 1843423) (lf 1843423)) (node (lf 3211559) (lf 1153056759033544792) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 92368640737315) (lf 9463472261) (lf 9463472261)) (node (lf 3825541129) (lf 7896107269240841109532) (lf 3825541129) (lf 3825541129)) (node (lf 1679563) (lf 1044920334828765192) (lf 1679563) (lf 1679563)) (node (lf 1049465172316979368) (lf 1153049057083326472) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95117487743109) (lf 900814488306475052) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 7822194198753371848744) (lf 12282388627) (lf 12282388627)) (node (lf 1089988771796639890) (lf 936833944576983060) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9224480056519836713138) (lf 1044926379994693668) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408773) (lf 15033172035) (lf 14295408773) (lf 14295408773)) (node (lf 106115288703145) (lf 7896071249239915102252) (lf 106115288703145) (lf 106115288703145)) (node (lf 1008925627905638600) (lf 140754334040102) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3187075) (lf 9003056044246666379320) (lf 3187075) (lf 3187075))) (node (node (lf 10671546511) (lf 1135007171320184886) (lf 10671546511) (lf 10671546511)) (node (lf 12953559225) (lf 7527172407557188288576) (lf 12953559225) (lf 12953559225)) (node (lf 17248821469) (lf 1130537662458789992) (lf 17248821469) (lf 17248821469)) (lf 3375425))) (node (node (node (lf 1122439) (lf 117658684096598) (lf 1122439) (lf 1122439)) (node (lf 11745452171) (lf 7084306415907579953182) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 137998104821772) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 7674674273965792755724) (lf 15906726061) (lf 15906726061))) (node (node (lf 25840603750407) (lf 819754099167117364) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702859460757) (lf 98967321215016) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771141) (lf 936833944711200790) (lf 134704738771141) (lf 134704738771141)) (node (lf 1103514964915290292) (lf 1071971067906097188) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671546503) (lf 756691608480841758) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 7527082325669036064814) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1130538758749208632) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 1153040265016705092) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 14228258900) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 9298122889031309770816) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 1130538762775740532) (lf 1990887) (lf 1990887)) (lf 3424597))) (node (node (node (lf 11342520455) (lf 963859940924637212) (lf 11342520455) (lf 11342520455)) (node (lf 1062952877763674252) (lf 7084360459103108497438) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1958091) (lf 1130534357749841932) (lf 1958091) (lf 1958091)) (node (lf 1648378493627318318) (lf 936826793187639310) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 79724190736521) (lf 12214362166) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 109962437656616) (lf 101717107957927) (lf 101717107957927)) (node (lf 12617996333166656897046) (lf 118755510911012) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7986815033) (lf 8560118003799113007142) (lf 7986815033) (lf 7986815033))) (node (node (lf 1220745) (lf 918826692624613416) (lf 1220745) (lf 1220745)) (node (lf 4094074925) (lf 117659421818926) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 1130538759554515012) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 9076843033735778336848) (lf 3391773) (lf 3391773))) (node (node (lf 88859811120682653817520134) (lf 8264898035527627112476) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1761415) (lf 117661435084876) (lf 1761415) (lf 1761415)) (node (lf 15906709733) (lf 7231871349203642138632) (lf 15906709733) (lf 15906709733)) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p33000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91c754821900a20bb418380771dc61d5427d88290ee6055c08b81811d250b7e0f282df09d24022320c26106e513a686e8ed90c3e33ec38087071dc63b8430086b31fce17a413084450ca10c3e83787cc861b00c4862430b80620f5c86284c11dc2180437a42df85da437476c81e50c3e1c043838ee51dc63b84187830b061a18043598ea90bd2014403b87570ebe1d5441587bd10521f3440f87730c82174416f815709f24384201803121bd0b7e3598cfb19f2045c74984e90cfa143c28985690c9e0dcc16f87270db519f635986ec8c8319047718ee10d661804772861f19f633e437684f90a1e144c0ab81171d2613a42b4864b0cfa3b7a274c4e921c71c9436c50e18c3e13e428f840307ae437e20f8ed4a1bb187c21484030a1614247548ee300a201dc3ae87550fe620a43d2877321ba3aec0ef861905ee07fa86ec61f0852100c2848ee30a163aa40f290dd05da0bd47ff82471d99437630f84290806142c754805109f2055c08b81831d25435e02490d6a1b7188481d50d5a1aa3b7a86cc029006200b47498ed509c2180c86bc43507dd435634b8ee4a1a70a340fe50d19db2063c76650cf8026182426f83eea19b045c74950cb903e19fa864c28f03f9431e2f186d8a18b0f1c2fc84c307ad430e210905ea18314cc85fc4b30a2d42f60788e7ea1771acc30485e8a17313141eb50b7808a06b484250b5805e00ac72850b38fe61d72858c6290633017c2014317862e0d7c18c50af807e03fc84650ad8c0218fa855c05501320042827c1dd209d42a636c82bd0db9429e3d090a590421d9a851c50b080542860ef811705e207fc0ab87a305d720743bc42e785d60d5c1734fff80d63ffa84fc1630b46145a371c13b0b1613c236ec6e30bb21b7284ec121004d426e26c8568a133026c06750978d661b6a84ac6b30c121b6a849c3b3076a086a797c3b106213cae7978f2b21263dc2795cf2f1e55424e3838f7ca1231ef440541ef83ba00d413b81ee9e5f3cbc7ba87051e513cbe38487031e5d423e04d80fca11b026c069508b8e261cea37ac6b30dbd1bc637885df0de942260f2862b043520961d7900c8f770d4c3e487ba8f6720943d9508784f60a0c12d80d0a10b026c06850838342066c0685081896a1afa83fc1e704b6009a7cdc2f303fd3d1e00f85e89e773d1c38287031e753d1e7a387091f3541f615c8372a0f71bec37c8f32a0f30d6c1b68278a0ef079431385e8a0eb1f1c3aa5073a0e626d436189b2a0e71b1436389dca0e301cc3c9c79320df20ac3ab47ad90421eb2836c63303fa41ae3e38804a0d320a43d4506790521d52667cd5b059a333a832c12b0d86333a831c6c315b1418626588330fbf20943ef505f80860fba82ec5e90e2a1ae42b4505b80221e44414873c905f07747fb81f28e3715f438d874b905e1d2c82cc7f70b551c6e2be871a90470dec1dd470b90661c2c3a6c74d1045415e2b8871aa0ab0f1c1ea4ae385e62b8a829c1dd03dd1c6e388871a8d6b1c5435a5051878e17bc20483d48d6b1ad42b4504f859a17c401c81f0a09b096405080fca0971b5439740d982c6168c0e140d581aa005406c50498b0e0f6c23550478da21b2c2f45045870e195438f47e78ff61ff43e245018a021f9c3c55043832e16ac26381a68e63163439850418e261cbc39886b30c0a17a281fc04907d51d0e00887430e8140f630183e8a07707941828247043140e62f881eea06f1424201503589ae13942b450338b4e076a818c0a1052a03f2817c2c106e540b6212902b8c3e100a7bbc2b906253cc67bb8f291e561bf47984f779eee3dc43808f7e9eef1c2437f8f76a037066c80d5029896615a2813c60708c60fa2812c60708c60fc2811c3ed07de40862c385688edf20ac3b748179052205a80fc38b03b5144623a84770a2215a2654cca9194e15a23e8c7f30fa1407641587928de71acc379479b8a16108c20147498e921e6a052c1a10149406e2b4835d0369405e2c0843f093211aa808c47b202d1e1e8088786a0331a841e247538f0e1d4c3fa85aca02f11e4150501583ca086a809c0fb0541404641c87f4a01f04cc09f8026a01b0964150500b8b0e13ba804c1e50c5a086a803c7cf0ec720843b14771903a1dc2408c8211021401635986d8a0071c4c398500190561f327ffc62d04313ff63fa87e590721f927fdc77f0fed3fe67df87f68fcf1d343f34ff59fea2a5c0e889f29feb07247fa4ff78fa21fcc3cc47b18b1a11c23c0c7b1104a1e027fac1c514793fce3e6882b100d3fc636283830e393fbe3d8882510653fb612c829c9fd717543774fe98e9e20d27f0c0a70ca63f827f3c6230ddd3f761c08fdc9fcb0c6c1b382a49fc7079c0f483729fc3096413f4fdf8e260e6c33c87329f8f1c447e34fdd8e2215f4362871c9fb73f241dd4fd98f821dfe418877e9faf0e4c13c4fd58a3e12c42674fd3896214027e8c1230d8213c27e7c2b91f99290e1be837b14853f3612c839306e53f2e0cb857d034d3f267df87c09f8f15f438e4fc58c120fba400c7910f8f20a43ce47518ea21f1a39fc73f1002174a7e1c119004d3f0625984f09f7f20c44174fbd8f7e3eee41c87868f1b1ff43c64fb9814e09fa3c1c39304f51d3e3a787829f6f065c2b9837b034d16c60cc8599074e06ea2d7c44108d115062d885410b5d3ed6328836d0ad1) (ReplayFast.packedGroup 6 0x173400780650e4e07e2185c0690a2a100a001c00d081e3b5400480530432019473f828d000601ba10ccedb0c3e00342028cfb19f2100c27c85a10a1e055c27b90cc801f1e7441487550012014c76d90d900dd002675d864f1be6002c76d861f001a101412390ad1dc201ac0f28219060e3b8c35882ed042e0a1420184f920763aa41ea863f06163b5434685ff078e3b7c76e86150c8619fc40c881b1056208440187770ba60024007464f80d63b6c30f800b20763aa4028800d080a091c8568ee103ca08641838ee30d620bb410b8285080613e442b863f06163b5434685ff078e3b7c76e86150c8619fc40c881b105620844018777221d13a62c384f089bb0a3c875400b8ed63b3476c91050ed63b6476690f71db61804772800b1d763b6c30f800d080a137402f84030a2a3aa402c863f043a3b3432784e90d2e434c3d3476b9db6137402f85cd1dc63b348868edb09ba017c8518ea90b9a3b8c30f800d080a100c27c8ecd215a442488844f780920fbc1f684e7222d13767668df31db613743008ee109ee003476d86031daa103c76c85d90c3e16e628486ec89bb002c76d861f001a101414bc24d0c7d086e8718e50801700342028edb0c3e01ac766800b049218fc3008ee122023b6c00684050c3e43fa005cecd1be6002c6f98ed921ee3b6476d800d081e3b542028cf919f6187c03584030b42143c882860303ca1dac85d86470cba15a4272903c80173b6c0358ecd0b9a3b8c00586012219002e00684051db6187c766823f00d6428c75480510b9a3b8c17a90ed080613e410d8e7f00de1d5441487650ee6055c00580e30522435210dc00d080a3b6c30f8ecd00d6428c2e68ee30806140c2d08cfb19f212042b4910d03ca33ec67c911904360a5c14a8ee509ba16e439286dd21521cec1c58372a233137477285b90e4a42a418a83ad0e75434e34b869d21a5203e415880ea22f10fc2b4511590521d92878c2750bea114c8785113a0d20aba86bc60321ad17ce3018ed50bd617cc01d83d8a223061c74950d789c2435a3dbc8390f6e0d4a887c5d3001f003c0ab475b8ef220743ad510d8df63b82006cedb001a019473f805f1be601ac75d804d045201e43ae87f30f4a428430b90d4a217077c146807920ea07e2883c117098a00ec09750d39dbe190c76e50a183be08a486950238b3e171a2f9c6030c0217cc76a400d9db600346f9818b02ea187c2168ea922163b64811863f0c02441a811cea922163b6430f842d0806021c0bf82491d760164766864f043a168427c842d19f633e47499107221242843008ee30b92174430b850f21f63b7c76a847f2045442e766861f085a100c27c85cd1dc6061c749910921ff42b487f5109843a092475d80590c324282883cecd220b1c1c770510383ca3ffa865d0a701c51e9e3d38edf0f7a185c14790caa2031c1c76c50ff9dc23b342e684f78df63b8a279c4f30a9e13da87ec17b1d5141a6834879c87ab1884124843707a943ee01d84c5022e0f5c0ab87cb21f320a43b9430b848e215c18550f78e023b8a87ac2f103fd438602390e0a1e710fc2444f9b83be3e6a876d0ed2169193e17982f10c9e3b8a878c6430cad43be08b81569f8701147e150a38c3e428a876c61f19f633e40148031005a3b547498603083e0fb41f7846508b2100c26c9036a14710a485150e38c06011c20f83ed07de119401384b70ad1438623383eca1bf119422c8568a17b143c2b450378b4215a22f9c4c91dc1173630e8429206d01de0d6804501a1003676d800d00ee43b403b821d0bd6188431f841f06173b542fa90df1db901de86f85eb0b9a172476e85f30bea3b8476a861f10ae107c201830b1db242f4771807700a6438c75d407780ee1d743f987a521c6438475d50e3848e1c0476650bd8c3e107c20185a119f633e435985150a1e3aa402880770eba1fcc3d2876b1d7607fc40fc2ed0ddd1dae35981e52176111434285690d561394871430b89f2107c42b84df21ae142c28483ef207a3a4c7548ee3008e10fc0288077022e11bc3aa858d10521b743b9834302ae0bd476642df82f23aa2006cedb05be437c00641b183ca0862006d0ed001a0c2c771821d10ae3b5476c861f1dba079410c8217047e0bb41d88ecd20760bfc75484fb03610c2e10e88571daa00c476c876b1d76014c1168ecd103e0c2a3b5c61f043a07943b5821890af187c20f83d58c0618fa0d8c05119f633e41e3803100e21d5c3aa882b10521f343b990c507aa0f5c0ab8ee108a6130426281151ca23a4c02282dd004e052c04e81b106e51dae183876a903f0c3c038476b847e3b32006c61f1dba087421484030c7e42b428585090bb6180c7708ea91dc63b543588051078e003410b90ec801b0a143468edf0c86185433f8819103e20ac3de88030ed6174c006885701c642f2001c00301c543b61148ebaa1d73b7c2438e7e9f3718647cd407980ee000403c50e9860e0862873c3c700620f5a16fcedb21be0b7a872c6b30e461b6286fc69d1dc90b7e76d82df1d76014c03b875d0fe61e9486f50e183fa41be837828f1dbd437e02981df1dca1a5c76f861721910c2e1e3830aa1bb07fc0fc861720de3b7a185c03107ae4314262830b1dc20b74749506f890e1c9e1468e7e8c9f145475444e983be07fc30b86971dbd0b7e86e8ed90c3e079416f8ecd2076)) (q (ReplayFast.packedGroup 6 0x1d1407150bd808642e630183ec9f6b0a347da50ab8c3a18fa853c489087e027c06850a3898a4112850c24900ba025284ec61d0cf93b3e0f280269d7f3afc767822b1d711d168528744a13713bc849c55f08d5424621f846aa103189c3ae47cf8fb61f3a83dc6071be541be2758fc4a0db017c815506b888602927f2c3b11fc9419e2279054a09f3fcc81d504ba0d640ea822d03b0bde00ec403900107ad410e02b828d0c2607f281dc5ef0c6540e63128402a063113c82850098c0e0fb27f8c447004d3ed607190a703f93afe12082271d7d3b6631382169d771dc40084cf98c5a100a41cc573208520c62108ed8905708a488548298c2633e2410c7171f691dde02787768ffb014c85047fb8dee41ea3f9c1dd20711fc638890448fdf1c4c82541a7832e069a0dec19903791c86388872083e707740f941ed83ba07b20f8c1dd03e106a60cb81a88357065c0d541a5832e06921e9c3c707a50f661e383d8837706640dd41b9833206e2100c1df040107e60ef81f883fb077c0fe41fb83be07ea3f6c7111fe11c76388871c8e3f1c4438f47c9881a3aea3c7c7c90f1d1e163e487848f731ff43dc47e18ffa1fea3dec7fd0fc11d7e3de875e8ef71fcc3bd47698fe61da23a3c8310e8d0d4e41883528fab20c43ea47eb90721faa3edc8210fb51d8641587608e7b20a439e454b8fe2152a3f5c7eb0a951ee63f7854a8e8f1fb42a543538f720d4a008c74700211d163a280108e7b1cf40084fff83ca424a7efc715210107be2fb81ee81b3067406c47318e261cc27e7c23b209d1e6e034879a9f8f018c8184121833e048235fc7150d7d09960f38264842f079410b421583ca08520dac19b0369084e0f282128ca31c5c328472f8e261cba396c7130e591cae389872a858b07a416241c3833a070a399c7130e653b961c48fc6861718a4185406780ce436a771c06b20113b862c68fde9dbf117c1f6415982b2009a76ec5cb0cfd0c26122830085070c24379427d84fa0d641414edb8aa2122276cc0430c12430c1f684e509ae445a76ac68d0d51200e20688029d9b1a343564ebb8076200a67cc22b19f13aa6215850921613a4e30390e09cff0ec47e74e5180ba091427b4767845e1d9a17fc2ff06e537ce21f846e99f7188c3764cf983be0a3c836481fa0d618ca001c00303160022001c81f00063b343848ed8903f063400444f783ca13da40ec4cb10371fdc3eec8310fb9202e30490e50e46130484a82c7025d200e1e385ef21711f3631583070de51e9e35a8569023a12fa3bcc4e721351dae0ef829303f90f5e1e383d683ff077c0ff476783be184c87a42df8c0a4392004cdf305be1d9c004876705be000c317825100061dac3bc862d00061c0c770879d8d661bba3bcc7a70005137602887730eb643ba180c1e50ef1002618080030832090c3e68ebb09ba1e74414800889bb000c30981df048607f43bb84dc8f9b000c0f28fff0f4f0c1c3b54773805a01d23b5c6fd1dc51d9e00182df0e123b323b2c0f5004d1d760f2868d042d17ce0ef90c885bf3b640c780031db23b343b58df300060b7c2088ed5080a3b6476680030be6100c31487668be7000c86787051dc10b7e6f987731d260b7c868430180a61e9c0f28eba85bf3b64001876b1db20b7c0018767005a000c121805100ea3b6431485f306023aea2f9c0030c26090c3af875d0f7a1fcc40587a50eca17ca3d3c05300a23aec7548779860a3ffa3bbc61321411dce0c18ed88ed714243b3c6ff1dc51d960328003080610742438ed51dbe1d062f7860f0c6517ce8508e7e89ef18ac874430180061c1437f8ee11dc6086e359862b0dd9003e8338764801b063c12b400ba1221d7a004c75500f1000e00580031be643f400684050016000c6f98edb0496003c76c861f215a3b8400486f91dc5002600684050016000c6f9805f1db6092c0c28e93022e002402c861f0c7e176420184f90436207c0ab421b9db6187c0068405000637cc02f84030a1e002c12581851d26045c0048059029a215c76a803b0c7e17fc76e83c70bb617640ef8cf90eea20ac3e687410be6004422980970dde3944180803f2139000e00482290012014c0ef8edb0c3e003420280031d5201a418590ed1dc618643b585d303f9000e00182ed0012014c76d800d080a33ec67c82f71dc61d9c76c840f1daa180c10d801300ca0fbc1f68e7f0b0e0a3427b86f10a27144c85e44f788b2115c72890b51dba01bc13a875d055e1fcc3d7421b9db60034001800905ee3b8c3b38ed9081e3b5430182ed00a6077c30f840519f633e420190ed0b42143c27b8e93022e1dac03787570eba20ac3f987410f4a07f42e8861700223b7c04b848708fe39fc37790ab0bce086a3b5d06f00111d9e00182ed0e4f1424378464f80d2428a2e9c79d105200163aa806e8007003476d80030c063b54207800f1db1000e004805303be3b6c0018ee30c3207fc3ce88290eaa003c76c80051d5201a4876806e88cb11941f640058012077c029861903fe1e8c40e87790f3a20a43aa84fb02ae00140374219890a15a2007c18f0015000e00684051db6187c004805303be0c2c754800f1db2103c76a821900ca39fc14681f90f3a1e843d18829104220743aa87670ef2000a10cc00d080a3b6c30f830b1d5200240ef82190ef220743d190dc801f002402981df1db6) (ReplayFast.packedGroup 6 0x11ec78c8e8f00a60a4c04c90cb22ad116e2e58e79022a3904015913100a201bc08a8e4100023e942088f6908323e5c20b8f83080a172c73c802b2262374c6e887570eaa40743e381f1225a457c22d84750a0d116e22d84db07d240fc3048ea305a63eba896c0011f4a3eb408a8e4100d60194896515f822a39040008fa5082e3e0c2028fad19f211ec896cf1922ae3a3a283c5070a0615a22e5c0011f4a44c408a8e410b96101420b841908223e0c7cb8f69008e117c7e183eb0bd617543048ef5098213843cd8faf005e3a8c75a82d3022e44b40f84683889641522e5c68322620454720915f1d1e013c03a915f1d1e3eb40008fa50c1e44c43aa90b3102e20242e58632a2bf00048adc47b0d51455e14991208d0704543418e409f87106c08c4edf8c66173e40490b300f113962fe87968863180c218811888e701248374119808e3b7a000c5cf22620454720847b1f060464000805100a63ad478c864f1f2e105403c875709ca400480e8f691dea11ec7c181151c82193c7cb841503ca01948a591571cf23a8c04d8fc282333eb42e7847b1f06019430f9131022a39046e98dd102323a8c016806f0eaa1d643e390f90f5a17cc78c915b080a11cc20a840b09f23e5c7b4864f0a06180c75a8219022e055c26d82ed07de405402382851cf23bd48aec271055d456e7d69131022a390408c8ea3005a01bc3aa87c70be63c643ab901d2002173c2728f691dea455e08a8e41005a187c2fe81f10f2e449c1698f971e8a3ebc2148247215913963ac87db0eae407423d8f8300ca374c6e88603083e40ac240848f089640f489d88a11dea011c2728e791f5e17ec89441198b9e11ec7c181151c8244cc3418118a26704547208415081644cc7cb41199f5a173c23d8f8300ca44c408a8e4100e61d5c3aa875920021f1c3d687db0be63c640f2915b1cf2026c0229157004e046475a515ba2b6012477a914b1ed1456e247844b089e3da48acc6032275455e0a68fad226217cc78c81e50b9e11ec7c180650c3e026c0229157202a085c01382bf048e06b418a835506c209ec247844b01ad086624082188be7185c2f95157808a173c8988285055e099c8aac1ad020242628a9c48f229f1f6c3ac45cf9d1e045472085cf0d0700bc77a4681859e453a2e7cfad22620a4408a8e41009e454c3aa88170d02173c3415153822a01bc72051518bfa41528a7c5fb03e145361668ad6a29717f4833514982820b928a3c4410ca1451615c8314a25b44b409751438c3e107c856514180e641d683a81fca27f113c247513d8c3e10a431f513b883e0fb289bc62d042d44c608a8e41046a3bd2897c48b089e11b455e4ff3a0aa3fcc3195129806a09c4829512780760b340f84115831a0452892c2b907620c52891c54d0a2d445e30f863ea0b705047e048f382ba048208ac1151de9212680e88070c65045608a8105109244a2450c4b3206d212608a810b1d1e01540ee81151cf209f401a8271013205fc7518117011a062c7a28233059a228482d48318b0e37ca3d1c7d30e9207c23cbc4c507ad04560ba8eb50f2e39e401f81151d1e015402f91251f4a10b4850902b012a3c6427c821d04960a347a282f103f21e8c17590ef226105ce22f8f82822b1e5c73c803f00b6045404a88311e32101402d8421085a109c7b48fa51f0608ac0b9483180b61e5c73c803f022a026c0f2862d2206009c10b83b1057e062c18a411581263e5c3cb8e792246016c01f821d01363ad46e98dd1063a1c243838fa51f5e092478c831700b20bc442487a305d640ac27c848502ae20c408a8f69004e44bc479484983f20a3c89347979d6a3e5c4248e8f222e44dc10e80a71dea09f401a8271131e44bc7b49123008605fc18e8ef51d46045c166898903da0b9c3cb86090ee20fbc260812ea27317f48298ff707ad44de02d80a7012a010c7b48ef504fa09c48978abb0466448a897c407225d445e4248e8f00b6029c0498421085a109c7b48fa51f0611b4227897f0d5208ac88b8f18909344c40c58eb5022e026402a8f4510923bd289ac05f0129212601980a703ba08cc13882cd04fa212482dd05b03d9441e01d83c7022e3aec8835133a1ae3da2898c17f1d4544be23d8f82a25b1dc43cb4ae9863a0c5c1788ae8a25700f42f88633100e400480e905520a6112c13390aea25305d475a5127890e3eb20b9c6132252449c07f80952076201c40290010f8e10ac7cb87c91d4606140b98f450ece3ad2894c03f224f413c73c51259f2e062c3848f44a097184c825512383163d12890c613046207f2239c405082e40ac7d2446d88da1544239511f8c5a03c410b511d8ce21aa288dc2992233189c80a511785323b62827d04f206144461d98314a1db1924876510f8b561d1c3fb45cb8b9643f2886c2b905c1442e3158216a21306b4173510584c217a2880c2a106ce097c01381211fff155c2af848881cf3ffc87a40e581ce001c07250ff8242009a87ec2910cfd43de27583f0a1eb16940e1464d8c9a43b604e8264a00f17d404c803704ea02cc8039054a1d718a433e50e9889a4142872c7cf091d438e21f84688ecf01643b350e18fd61df286ec57f09dd412e8259042a1b71acc67d50d98d1a1aaa86ac137024140c601b90308bf317e41eb50d38f8e07fa868c4e107dd43362d283b30385432614681fc8e8b))) (q (q (ReplayFast.packedGroup 6 0x158c3b99202a40f02cc003806ea40b31f401485670aaa06742388d7508a62c745389055240a021c62352058ace15742aa8563081602cc6c880dd240711ec65452019a6636e48ffc621042d47f610b862123f7129435451f3851e08a45595069851e185c02982af20d207f28f7c509062947960399175801640ea767d17506b60db413f819f06c606848f291ef1d9e0a728f7d1e1033e06848f191f323de37241478ecf1a5d47be8f191ef033e068422891fd23f636441478ecf1a4547f60cf81a11d9e47da8fdc1a1033a47e625280fca3e7478c0cf81a118fa0a3c7678c60a3c347e48f08c78a3cb45d41ad836d04fe159c0cf83630aaa0684237802703ca0a748f291f723c647e48f98c78a3f309c413a8d06a3ef47dc148828d1a6547de2b3855d0aaa158c64891e7851e32a28f2c1a1033a127407e517586c60d6c1b6827f23ca121c14d91e7033e06848f99175004d47d668f828d192947ce6308c5718ba0a3413991e2a2eb0d6c1b6827f23ce09d48ba8275094a211a8bac35b06da09fc8f391e523e6227c2ed85670aaa11bc8f7917523d947ce8f285670aaa47d48f4869908de47ca8facc61043e31728f9c27523de1144691821f000547c61d383baa3df067c0d088c1004d47b68f68451089a31a28f6cc6d08a635928f5d1eb043e08d461551eb99da08a461351e9a3d208dc1158ceca3d3340c10f8d2aa3cf0d6c1b6827f23ca067c0d08c791a5e009c2ed8d0704e2087c44f91e71ae245d62b3855523d245d41f651e98842107c12851e786b60db413f8d0718f209c42b38555079a11c4460844f08f23632083c10701f947960cf81a11d9d212611b88490fe5478e0cf81a1116e009a8f0c27318b9477e3b9847b18ad1fbe2c483970fdd477605781a8a3b705041a18192a3b3197433485e8a3af268c293899ea3ab181c30284eca3a715c47ed871ea3a31c5c3258568a39f079c0f2829aa39b097c15051cb8cce196c2f451c98d9a1b4c2f451c7887e470c23451c59ff616aa8e1c60908e60fbc8e0c0c9036946fe2af85590a2d46f60de91bb8f0e16aa8d1c533234546e624d90f2a36f166454b51b584060a7a8d9c5d50bba19ec35451b1873a1cba8c7c591231d46be85482e0a35b37dc77782311d8146ae102824c85470cf4104824c853f0a8c1b0829ea35303c434682a0a34f1ad425f51a5865a0c9c5c251a3827613ba8d0cfbf1d69467e36286c717d546762b887eca33712ec09050038722400a8ccc54f0a2d465e0318212a32b0c2c67c831285af0dfc0f5832f05ad464e22380a49f5f048c7d7519185ba1b6a8c7c39d20051fc62bc87f0a31b129434680f10911462e22380eb014946261068f2ea30f1b747ce51858cd6197c2f45183906e3ad28c0c3830d921c728bfc2bb05c13e5e1cd8f96a2fb02fc05a8026a2f70ae417251798ab211ba8bbc60707dd45b62788f698abe11ba3d9c3831ed21c723c5c7b30f153e5e2c18f96a26718241f642158c4e0852898c4b702411f8e3c287e2a25b1d444134f978e6a3e5a837c3890afa194c38f506d82720b927f7c3fd0bd13ebe36082e49f4b018c0134f978cde400a7c1c0a70ca609fa7b4cfef05a93d9e2a284ca9e8b0ba478cc36704f53bd62ba86c30e393ad63618ee4835704ac0d54ea389e213b4747c049201139e6101829a9cab02bc32a8deb1caa08e47314e418bfa44a2415c42d20d9200e30086031ecd1dce027806e8ebb449c2fcc79300f1172e01e86811fee43120d9c0450296066c0d9856889cf018c88d4115805e41c48b54001822a121c000445b8c2617c4319430f805a1dcc187880282e713242fc41159d4606047a28173022a3904747804f0eba3c6422d8eb505e220aa22dc1711d4505ce0b98f6900020454720840b08b505ce751875d1e3204547208e8f009e139c73c91310b963e5c86b84e11f4a3bd40178dd300e6101420b8173207d374e3aa87c70eed1d7e3af80788b97139c73c8ea31ba63e942188f832266172a6e9c1151c8210642e5d16d0eba3c6408a8e411d1e1d543e385cb0eee3e922e5c4e71cf23a8c02480011ba63744301841f22760fbc22c84830ef1139e751804909ce3e948bb906f1f5e172c3818f968b97139c7d28ea3009245dc8378faf0eba3c6408a8e4104623a3c015804f00023bd489687570b9601ca896c1151c8200ac80e8681225945de3ae8f19022a39042738fa50c263a3c118840522be1d543e3804f03fe45e48bb8f44a2f31d7478c8ea305e205c475a517783023a8a273c6031d46012489d843f1d46180c024841f07de139c89d8001014e45d623c846e88cb011c2325173805a103c3cb4fb1859a07b2751cea31f623e943ae8f19022a3904118802d1d1e013c2e990429f633ec40005171846a17ec169806f0f2607c28b7c3730d6e0b128b4d0b300dd459e02383eaa1a31074868475d8eba45a48b3516d822a01e4720516b8be244a28b4c62f0002045412b868d067a3b8a8b3c0011f4a3ec634b8fb08ebb0004313806b0eb945963e083baa2c71eb41574fad84ca0dca2e5c41708b711e47c140019f5a44c40008fa50b9639e422d8ef522c317c430788492251457e015804f00e544b60c48f44a197014c2f944db8a16107467c445b80023e9426d8eb51dea17c422d44db8b9639e40008fa5022a390420b8f8308323e5c7d6879b0c5a) (ReplayFast.packedGroup 6 0x310c683835b06da09fc21d8d7118f20c2472087950ec600a48f08041198e372440a83630aaa158c4ca8d8d08f64044652818d052202cc27783cf163d2656043912e861315742b1821f046608dc6978d511b6a0c24728882b0322145a40ad139098a06346d144c9800e3b3c21d8d7118f200a42648d068bf311e46e444c9846a39043cc90b300f21dcc20584c8887700a4021804923c2341c6218cc7046a10ec2fc8da31026339c037805309b634ba409c05100dd17e603c8773082a1326652847b1b1910ee63c82350eae1d5480e87c720a645ac7d885c90bf636d46a88dcd2286091c6978053219217cc65284871b9104262028078800f3b3c1ad836d04fe042400384c90aaa010c2b384710bf210ea3d7c18b05c117e6021827508f247b490044c986b60db413f8ecf0212001c21d8479099102ce04c80b2899309d41ad836d04fe159c2aa846f186e11442fc443b8052159c2aa8c17008601042388c6923c231743d78c750c36132434c91ed102610ec04390ac9027316463485550ac631c427784c51699132662c8c5d18d20d6c2aa83690ac6320417484f509911ebe11b87f30f321f44874847918d9001e00381091d9e00a462e85f7046a1ebc3cc90b3090e48323d7d1e120a63172003c10908f2001a32cd1690f31001e00381091d9e00a432c84511b12090c33fc00322d61e6485984870ee6326232cc5670aaa11bc13a806d02120d6c1b6827f0bf3264427bc487022510e611a81f38bf245aa003c1091d9e07cc27b82350bee44a43cc90b30f2a1d8c13a802900de001c02780b308a210e227bc699021110e62438c9883e7042434b8d1683df114c803410983de07cc11a8c5d0aaa159c767855d0ac620841b6836302120a740f7821d03e608d4121823f09ee11c4150835b04fe1ebc13a84388caf204c3e8905489ef00641b485631a0613dc67841f383de08741b6836302120a742aa855d0ace158c4108ecf00320da40f98657079a458c11b8233187e30bc27bc6210c0613dc2f491430d7d195e0f98c1704ea0d6c1b6827f06c6042415085670aaa11c46198453087303c44c841f386da0d8c08482a1020a3b3c8f0804306b60db413f836302120a740f786590aba158c0f99163046e08cc6b68d411ca2019c0c88d7d19ba35a428b84fb132907ce1b6836302123b3c8f085550ace010c238804103de0a74142802906b609fc0f98c5d08a626420f9c21d06b615541b48563046e08cc0f9845323da31d462c8c65087218848568191190213c417484c989920b4c59641f38bea190c0cd8a0d0cae20344098815102e1f443a4867f07b207cc3068615025606c465b830719a119666238d0b0466062c6aa41ef86da04241428ecf06b609fc32c8029219607bc60b804318d2478462e85f5194d203e80e87aa83df09d415787ab101e407487881ef22c733d40218c26a197159c2aa8c7d188e09d402184711aea114c55e8083132119661b6836302120a841428ecf0052478432c85f7194f414c538d1630f29204623d8d908f5f11ec8f646598052478462e82af0f561ebc3b090b300de001c059845108f6000a084cecf06b60db413f91e1194e47f44088c2723be04248348cec821347f440891df2196309c1ad836d04fe3b3c653864323c2159c2aa81a1033a18b480a91f30eae1d6440787ad0fb6481c15982af191a0e9407e810908de000c228848f092229c432c84150ae247e62cc91bca3e701e4014840500de014466b816919f1477e613821d23d6090c10b86211a0520468fe8811043a47ac11a8237042e188461f48118bee432c8fe835b06da09fc7678ca70c8647840d0819d03de1e5440887ad0cae481c22891df186e47e460d51dfa1960d6c1b6827f1d9e329c32191e10bee07bc3ca88110cae11443d6920721e21e640d0819d055e0acc14791df23e647b48fc8c94a3e73b3c01491f31dc6482c202841f22c23622905d0b319f205a4904c06f00a2337a8f9c1a1033a47e41dc819b033a12940ed85c5195d477e0d0819d192247e469150cba3fa0d6c1b6827f1d9e329c8f0802918ba305c2fb823520a61e443e391f323be432c63051df8c8631742fb8029046a414c3ca88110cae4074403879921661e4487c920918ea091c90591df23d948363b98c56a417319462e835b06d2012462c82e1059a2cc2904c60f0c661014208841918d231c402484db19f23b8c62c8c5b09f20bb48fdc05121dd47ce1ad836d04fe06840ce91f315663184148821718ae18848fd80fca3fb0d6c1b6827f1d9e329c8f091fd18ba482410e8237043e31d48ff8c60a41317dc02186430052414c3ca88110cae47b40838c57052248160438ab2820f06840ce8106a3fb15542b38ecf008611c41ad836d04fe329c32191e1034206748fe92050bee07bc3ca88110f5a43c432b91ed240e041c64a520785220aba902c0430342067467a8453163a2af4148808301fa32328fec043043a481467a8453163a0a3c67691fd1321481610e8043046e087c90084531ada47fc68f520181022642653d1e10ace155463e8d0b240a329c623804308e235d42298abd046e087c9004ca7a40a31f4014823512ea07bc3ca87990ec642cc90381090ee6329a903d20718f948162fb8c7d005208740f787950f321d8c85987d1240a010c6239203240f36442289206a40708742b3855d0aaa)) (q (ReplayFast.packedGroup 6 0xd6c1b681a1033e09e40f6841f19f213e40f28027009200a4316806718da317462c8415046a31c42e6864f190a316c0288117102645c43aa8c8121f242b40ab824705ea3192033c55d0ace107c2448cf90342067c0f28027009200a41ad83690f52000c65f827111aa019c1708d45059a26240788a0b82d23b8a46ac23519be204c3ab901d1f62215c1238d448f53107c67c81a1033e07940138049082a1ea47719137048e205c45cc1690325205e1b183690b9a193c18a47a981e206840cf81e5004e012431687a904e21eae34e8d168f5317fc34e87a912ea08d421a8cfc8f530d6c1b18369048e080c17083c5131626244c6831f1ac107b634e8c52815702ac60b8c2b23d62354623828f0c2e309c01a8271055e1eac3d4901d102e3b7482940aba3d602ac63088d508722c5c63e40ab915622e400385ff005602ac2028a0b1916348c676841504e2349c86b864f196a336c028881322e21d5c69b901d09be07b41f482c70cda1b72645c8ab015622e446a802b00a6322c6c884151b4e1734327806f1bb633a43aa861905ee434a46ac8d51171322e0158b16941700ac45588d514162c5c5af4c89a2ba33d25afcd230816347a58bc0530ba617ca505cd91081635d246ac691000d02ae45588b9000e02ac348802b11aa014c03987550eb21f1c3ed85f31b2244fc6ba48d59a46347c227915300f122fe7fb914a815722ac45c800706da0d6c20f82790d2202ac02988be815702ac45fc69d1a7902ae01580730eb21f6c3aa87c70eae40740d0819f0336077c2f98d0b04e207b445f88bd1416009c0248cc9024a1d0c055848f1b2122e6455800d06da0d6c63a8c3f1a5608a445c8db904f2340c128827109ee25d20f9c7fd03e522e60298229051e17cc3d087ad055e22d61388d02915700344058c3f06da11741b1847b054222ac63a8ca1013236e4148804f0056038c85287590ee522ae10e8229226e34aa405c69f000d1d863ab901d085e360233fc80103f9117634a8006887300bc0158c5c885f08d472041f3890e3282006c007001a1a54003800d0c8a07cc202836d06b60da42b180b10c0e09e42178c17184e30dc1388035046e45ac209879518761d8c31284872072306c08985090166211c22585e907d219ec36586be885f07cc0068243082e31b485a867e816302c420884171ac902c661b84091865003605881f30c5e10bc60b8c47184e30dc138823722d6104c3ca8c3b0f5a0abc142828f185618b40068216885f10641218411082e35946c28c6d216a3644001827122d61e543cc87ad21660abc1478d2309b64822058c1f3080a001c1b6835b04f2202c20c8411016231c462e8c69005e181c22e8e8f07d211ec62c84df18ae320402791708163090c1ad8369005602c46858da71aea09c48b5860708ba3a3c1f487991992137c8598dd705d2480c1698ab4816311ec121842f016233f421c8c9c885f33d421c8c94816311ec121835b06d2181c217845d00920fa426f82e9016232c4644843984e245ac407920681630db41b1847b054200ac121819b016209c46468099009e0a4445480af16be1d8421c48a9894a252a3b0c0af024a234446a8742816300ac12188a90ec240746558c8d0132013c14880b1116a22e458b81250e8522a601587570f56204c90382af1916136c8fb480b800e1a8462944398eae01ba141cda70e8235a20f9c80b000e07cc141843919fa090c08a9161009e369c2438c9c8873001c0f9880b195a0a0c121862f06da0d6c21c8ddd04f2342c001860f209e33d420e802b0336060c0bc818f00f232c466b82570eaa014408b88ab11522aec4fd80a90e79377621c86931a2d0a0e1218c7118ba17c401780790eae42cc800901d101207c422d8c6103ca37743198c690c1e184420e8c7d0506142481c4ddd84860b1c62e802f0be20d6c2aa83d70e8240ec26086c718fa18343088c810c8a1a4c14190410db932b600386951016090c0f98cad18e2369c8b08cfc995b001c34a84a508f6108c1b6835b06c60da4150897d133e47dc316901519f21e6c2848315067209e44e182a9131d32ae11b916a9017305c40580068f9b14243e641f3800e37740f98c171017309c11b9161188e1dbe3498c5283e7090c28c80070e121c0c37e8ecf050607cc6408d591a1e04548b08053009e375c69b8cab060e446a141c243190a344c08a9161009e376c2438cac83e7090c0f982df190e345c08a916100a639420f9c2430506321c0f98d16850713ac359860704860d6c1b487230db60b84349900700f2183c3ab90b30ede202431985f118ba32c4015880b022e18a466b85150505401e1218c7d03e6342a767c5550ac635046bc8d811d9e35f26eec519000e0f3438487030dfa401c1218ddca00f15542b18c2f1896314c6278ecf8c0a0b7c3598723232213ba6eec0071d9e00c437e87030bde1d5c859900110120f5c3a084c11bba45d430986931bca39446f04ddd9bb6377416f8dd69d9f090c03c4e518c0a1acc16f8ddd1a7a32de3229076994f041407e49958c0e1772217c607085e177622e83ec8993177433d443b85e62b5221ac4350c7d0c262278990800f001c1ad836d04fe3b3c21d8d710992310c8f085550ace11c463c8309132a11e46c6844f168e06342038da2932b02142138991089e363240ac47b19490c260038ecf0992) (q (ReplayFast.packedGroup 6 0x334a2eec0af056511f6006805f08f9136e2b3855d091111f600685550aba1a4c2e38691002614f429c897d22ee02c46e2445d8772076a219c0ed02250c261468ab282230a3c88985f28117003404580651835041e0cd819d0b8a076a045c00d00d60d8c06d836d053630ac1468107182e0d6c045827902210c0675d812e822347ac5594107801a01ac615828d06c6036c1b6829b182e0d6c083811104fe310c13a898702261a8c6294111820e036c2b3855d0d221a7c2444107843a00340358c2b182e02640268c3f0c263ed2055c76f1885022e1388c26806b017c006c00d093600d2042c03d0bfa022c720400d806a001c00680ab0112021c04240b38bb6009a055c1a1033e009c003800d006a0db41ad819b06c6079413c86950d420a7408391f723c621d446980af190d0226303804308661772042c085006a00341b6835b06c602240f2827923d2227c05582710166041c23e829c816707946308363239e315c14688a28157066c4388c5d015e22b424e8840811302cc1ad836d001a0c0413c80ab006a0c24020818d0222022462c827112e902262b18555008213bc22e809104e231c420684c501122be222ec35b03360da455f89f502561ebc55a4309808201b42aa856322c632c40c6811119fa13bc2628980816700340558241046e062c67840ab8156117401a40ab810a00d400680ab08f60db41b182a1226d02ae6dc836d06c634ac14e828f23d204444bb4085901600d6006803503ca067c0d08085010e009a045cff720a9021601a9081001a00d40f28c85033e066c04280ab043a0914059808b18ba31d463e8c6918ca00f42f884090e82201c800901d07ae07c47e784c1058e3164020814a8117003401a81e5190a0214055821d048a02cc1ad836d04f2159c2aa846b03ca32142b3819f033615740d0819d004e020c0458b2f091203f414284db0612102445a40b398da35946c88d891a8a000c8b0840d1b0a3aa437f8d96815702140068035015602cc6368d89226e0a1400182370ec729c465540b3801a00d404280ab0ace15540f28c8508d60db41ad836304f20c040148041226e0a1415080b309b603c418444db9ada33d426d8c89101e32aa059cc7518d2102405944db9ada08dc67a4301833e068401340ab81560794642809106021024215c8b518e90c060f28c850122067c0d08027005201040598271089e340c87290508167066c62e8c7518fa31642fe82370c1e41143a084c5100e31c480e842b03e204ac4fd4085801a00d400385ff0492188404240ab98da09c40014091915631a2042c42d0c7d00d6006836d06c606840ce8035010a0a746534085806a06840ce8301006a0414006403586b60db413c80ab001a001c62d808523ee1a448f480e3006a09c43b48cab0f2a1e643b187d1012240c48fa40918c0e010c642884709b602441f6844b01661a4c657476999420a3469540e399da0a34646408598b60d8c1b6829b06b609e400385670336157404288b710ea09c40548ced191a015c24480e30ed21e943488ced23d2410c68140858156316c1b1836d05360d6c13c800d000e067c0d08c85010a009c64091e9240a09c467a84091a0532062b3855d190132160cf81a10086009a042cc5b06c60db414d835b04f200340038567033e066c2ae8555034211ac013808523d232063488488810b021459780831599316e055800d000e159c0cf855d0342318462b8c5d043e12246408027008631a462d8691209631d2640c00d06c60db414d8c5d18c2087c62b828d114602344254c5b98d21a442048c74965f27344a980af131d021604580851417251c4bf80af12e922fe346829c915709c467a40ab8156348c636800d06da0d6c1b18279000609c410f8105053632641468ab30106478a055c0ab0ec30db41b181a1033a03f426ec4870539136e0cf81a1113e009a180c68d01f902ae6918c6d06da0d6c1b1829b19320a3413c800304e2261a038c2cf1569019e1a1824c801b22ac006800706da067c1ad81a101560794013802900ce31d461f8d890602181c02482791a06330c11a827100e2112c26d87611b3e01e43ab8759203a1eb47d882af1a9a0a1477182ed060a0c1c6718dc109f613723b0c41d19f214cc1f444db889606840cf81e5004e01246618d0306b60da42028415091a33e41f48d9f09be14bc6de82e905a62cba038cc750342067c6818271046a07940138049198636240148071082a367c26d8ce310261d5c80e8fb1085d01c663a81a1033e340c138823503ca009c0248cc31b1200a40388ce300f21d5c80e8fb102ee3532180c00d1156019c61f80ab1ada06840cf81e5004e00a463a8d890602340a217c18f1a990c0620588bf085d019e0038691000e02ac455856706da0d8c2aa806708d60c0412391370542447c3b0869d1b351d863b087a98d3a3602038c051091e453c038476193b2113c34e8c868603001c34e8067060222ac6298d810816366a21ac4351ad2102c6c24435881e10546b2430180ce001c180869d190e358411f80790ec2345a180c1ed000d019e00385ff0342067c05581e5004e22ac2b3855d083e012467c848900ce10d418087a90616064a3d4ccf90aba158c28b87a914150c062ae8563048e0c048558516886b107c31688d5048e10d246ac62d102e40543d4c0f113a5019e45580070156) (ReplayFast.packedGroup 6 0x2024213842b216620243ab90010166001468f81df196a19143128173207634dc30886051a721acc2f4442b816642cc404845a884f33d467685ef0c2618ca212c14b012202cc00288b5084a112c2338427085601cc3ab900120a233d2215c05319d9109e048814b084a22d403680b304a210ac039804f084e01ca215c00508ce112c059875721664004404905108b6347a213c19f034201340298027192204044204425916a052c04880b30336068406b908304ce10943f98799216601cc029804f02023242212c1a10336035c13388b5016633b4029811100e6342c3aa87c70eee10920a5c091000a00a4018802f005a33d430384671d260fc420e8cfd029632c2212c4871919106e3ab8078861f173c3a042b188c2119c6b242939ba601ca08ac69500090246006806d01660014035806504a20244089847d09b50246036800d00d609441b1806506da0a6c02680130166001423c81b3012234ac6768c61022a347a0d9c41b13290246006804d012236e46858c7d1aea04562088114812310e483c800d009a17cc3d290b300e606cc1498ab30122104421541df9a5634cc3a08d1e836732842088c94816700140d980b3048608d468140b3836602cc61f8237184d06ce05981ed046a1eaa0cac5670aba40b4244414b89d61c0c68740b381660874070842d226a0436085807b001902ce05980e1802600fc00640b381c2062c6a680b3044e34aa070c18b016609041158d1a8167067c0d081e500ba009a03ec4612105001e0cf81a10165001600281951b1a001c2138c42800f001c6b88d07007a001420281951b1a10946da823d00fa01d40708cc71a0e06546c68005084a36d411e80071ae217f401e840506e2159c0cf819b0aba158c3ab9001203a0f5c0f884c1058e052c0d9851480fb065403e8d8c81c3341c0ca8d8d000a10946da823d0846368c0038d71080a0c3c03ec04f1029001e0ca8d8d083600160038699000e19fc002810d188600bc68340058562001c03f81951b1a077c6b8800504d231e404c82b1043a1d646978007009a310c03e87550bf2038203ec007009a01ba002c2b1043a1d6469781df1ae2001c02681951b1a01f4621843118f2026414680e1000910c621882508563001c3b982b08bf30a4c2fc477381b61d6469781951b1a0db41ad8363053608a41468977021e09fc8f08ab28eb301ac003469980ca329233fc06919cd0ac602f8c4283bf043462180311a0e17f40038013116a34bc683822300d2339c0328ca5009a0db41ad827b051a077c63c8099225203843c841df800e004c0ca81df1b19043602f8007800e06546c6810f021a36d40ca8d8d04d235c42f784791b920ac4014803f1886341c208823d0cfe415422581f88cff06546c682691ae240044038740856304346da81951b1a11e46e4860f04d235c42f7819b0342033c45a847b04ce34bc6528d0700ae0a4c01e82250cfd09a6023845f210507e61b6835b033609ec06a410d832a36340fc810d188507e600381f904d234bc11481951b1a0db40cf835b06c60da40d0847b08f2187c6528dc9054a0a4c4518027008a42b46838cc71b9a0ba41698ac684d307e40ca8d8d06da0d8c3109011042d07e60ca8d8d000e10c46b88031043a07e46638d070bfa09a469782471aa2449c3cc90b30ee62052134c00703f2331c683821d032a3634029826905621f2c3e385f30bf10ac60ca8d8d086235c42fe803122e6368c327881319cd09a602981951b1a1d543e385f30d3237220fcc1951b1a0db41ad804504f6077e0cd81a1019e127406b410d86da0d6c0cd81a1001a09ec086803f019d06560ca81df18f2122c1b6835b04f6042c30c41959886065441f8ca5009e341c01781df18f222ac0238405082e10546da8da30c0643441f78cc709be45c46e641958342077c63c88ab008e066c1b6835b04f6035c2258d07046a20fc652804f005e30540ca836300e61d5c3aa8759203a1f1c3d687db092a22d4697829b208643241468db50b9207e415882af083e07c415b8379074609a450b87b70ae61df40d448b5833e06840f2806b004d22ae6838d710bfa00f424585550ace11a441f8ca503be31e40cd81a1116a310c205804f115601cc438875704ce400406b8045198e1d748b98d51031e368a45ac36d06b6066c0d0803f04f6035a455c2351a0d21d613d861890e317f401e8843a0e2414a33fc67f20a520fe0ef8c7909160db41ad827b020218662b3819b0aaa068406a80cf008e11a20efc1df194a029c03280068ba3088c03941df83be310c053805f000d077e05381df00d600320efcd2f0452029c0ef848b0ace15542378417081636d46b8860322761456009800683bf02640278d2f03be339c015915f0eaa0a3407041df9a5e00ac02781df0ba2457c3ab8755200218643e381ff05da145230cc5c90c2618646da8dd10616107c8338d708ba3105c20a8db50c9e368a28ac04f033e0674034816f0a2a00047cd81771aa1077e1148d2e81c3077c88a87c703fa07e407085d1029e1cf23e7c7cf20a9203e05891e51ac9202e2be83890e3d1ebe7de83ba8edf104420c8d688ed301ac89b45dd833606740ed447d88fa1a4c006804d06b6066c1b1819d03b60ee41e283410302062c4bc808b190e066c4a38843107e00ac03787570eb21eb42ee897f0ce225d40548743024a))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c36e87230d5902ae00480aa81c710746198429187e17bc2028c2b0c26412c81d8c1b100a1f1c24380651856184c202819f033a311c414828f00b207ec1f98c2305da05ba058c1ed187d01f6004807d01160404004800500fa02c461f817d190102c6004807d011600147498103021e02c203ec1030012022c0028e9300fa30fc0ef80b080fb022c07185ff0116004c34880450d3e17346278c27183e193c611856706b615741b484890ec201f4617881705c20bd416689aa82070024045800506b60da40d98c3f0bfe193c611829900ca04042e68761189e22d403e8045185e205c6138c1f05c2040a14cc08b03be32020d9c009000a022c7498c33016606cc45a8299185604048258c1a836717bc00981b3100e1d043198c470c2240e42848c4e85330024045829381c600120f9cc2f01160d6c1b48045183e0b8461382572299077e1ad819b06c606742e0810f031e40640ed41b3a03a011460f8c271f9e063c617417d821e022a0b9c17305a61e8a0a5c03d0bfa414a071c19b0342033c036c67101a1002600480050ace1574036800d00ca1a44071848880f301943b0406d80da22d40a5806500f1052e00280090d22159c2ae8489000a01b40a541258342067414c806301f9038e002869f001101b6009800d001200142b3855d00da07d434f8691091201e6080876080db0024002869f000a0024009800d00da038c0928047005202cc0be81b303e601e43ab9001203a077c6a084e519e1077e009800d008e00143d580b3000a077c3d441f39ad233f46a485fd0eb9077e2fe91268367158c2aa8013001a011c02284ef016600141b6819b06c6091c34891030ed20a8488f8981128e04ac19b897882fb01b4009800d008a32c40238cbb0bfa00a400480b3000a159c0cd855d00f21d5c800901d22a2414c22582670d22024406a4125802617fc2b3855d08521a4403e88d50911040e16682f51709038e0368009002600340228047005202cc00285670336157468f8cb519da17f434f80790eae400480e879707ae07c4693812b08521a444a9809182021222036c00900260034023800500da024434f8b5e81230024009800d008a011c01480050bfe02cc34f840b086a32fc001864f00fa17f466f8d4510261e4c893407d848e44f2036c013001a011c68f8013001a011c67a8045197600242028029000a02cc036869f086901b681584f90c3e17343278d7d19ba0144409811722e21d546bc90f9215a055c12382f51a81002603680b3000a0db40cd8363012200242028e9301c6105c20880b10ede0ac403e80130052011423c8cbb19ea35d423d82a10be232540278291115201bc58b87570eaa347c80e90f90c5a33e477181f10f3613e4176812502ae337203ec0b3000a066c0d088b500fa035c68f810304ce184c64a8cf50ffa00bc40087f281c700240488005080a3a4c0598d6d08163624071814b821e01f2071c40f1b3e102c6c48031080a0db41b18013008a11e46618db908f63284150804f00de2c5c3aa8d2b21f218b467c8ee30f3613e417690ef19c500260048d03012205f40048d2b0166014c0718d6d006201cc3ab90010bfa052c0228cc30f2e1d742178d9e82fb002404880e31ada02cc45a80451986340c2fe875d036635340288ce302fa01e46cf8757200245ca0d9c0090122038c6b688b51a0617f40228cc3006202cc039875d0eae35348008797031e367a0a5c0e31ada17f401880b30336068403988710eae099c800868301ad038e059800503360684023846701ae099c68180e3116a34aa071c02f00a601cc3ab8755203a1f1c82985f30b9207cc6dc4009812201b4002814b01c600c40178cf505060022071c14b0122038c0d9842b116a011c23c8d648367024407180b3036622d40238438836702440a580e3036602cc00281df0506000c6c88d230be2109a0efcd1f084a014c0ef80728507181c7e141dfa3ee077a0d9c0050166004c026806b00ca0a4c0d980731a3e374c64a40e3829602440598005033606841e6841b0506004c02680650526118423c80d704ce01cc43880e303bd0a4e1498d228507106c0a58283085711e46918053016611e4243829385263262141c41b0bde0f340a58091016610948fb8283009e01cc0efc75521661f1c404912103bd0a0e6488283084f014c414442580da036c3b082830206183c6918053101d106e04888b5008a052c05985cf083632fc3a084791991106e05985cf03ca0f3403c8757200210aa141c5670aba15542b188111951052e04880b3029610940238045084e106c24384390bde173c3a0903b1a163324308875d1bb63554218874102e61f246eb87cd050510e667a85f11aea183c76f441b808e01140598005083633d465d8c950be2013c03987572166407440481f10c660b4c308860f1af235f421c8d748837011c02280190166106c218c75f0fa5106e059841b0166173c80e85ef07ae13040598005207618442158cb119a207c416386c7199a181437a442b816640ec3088741203a17bc1eb84c10c5a00140b987c908b607c41638431016600141ad85551b560a0c2158dae88b7342c6898d0f08731914359860520ed10c680e84c10bde18b4059800506b615540f8875d058e063c6aa8d591aba10ae32286dd05be4102213c0b300f202442128045008e00640a580b32166) (ReplayFast.packedGroup 6 0x33d26e0cfd9077536f63738db9896210ae2cd842a9b6b423c00990849b5f18d4354416582ca46226d5c3af0e6e0f1269ec3931a79369e1c986d30cea1cb26d1c68d053d366e1c48fca9b2f46146c8cc4b0bd136360bf82569b030ae41884d45814e35126bed04d06e50a0e1c4857d050535e641b872080db01b413c4d7582ea09326b8cc31048231026b6c3931ab935a636c82e29acb18dc2f44d61a09a423c13f4d178726010401f8d169a17342c7054d5d8c020b8a6acc61d0ddd35561c48fcb0f0a460a6a8c05b012a005407e4d4d816605ba6a4c4bf0ad1070e091819282bf169462b81c30912057c7f84d458e9e0a620a1c14305c132761c48c9c9a7b00fc13c4d3980c2413269bc621053934ce150829b0c4e34be02e81b09a5705fc1704d2784ae093c02e90889a47017488c4d1f84b2339a68dc66b0f45339e1da8ce69a2f3f5c1b382e0958f162c5634d138af2114438f4d0f819a163c6f94d0b9bfa089471f4d078b0e45b2681c5871f8133f61b382e899f30df438e4cf588360b8266bc2070c6e335c14f4cf184b233a61cb866f04f5339e346901299c705c4230441b8cde106a66fc14105cd20161c9880505c13376338827c880310040134cdb8e66334c8e44cd7a15e0952669c2611895334642b846c999b0aa45ad4cc9a10e106c663c13d05c11cc633687309987011c2774cbf82de064a21cc35f06ce10e265dc5a50d1a03ec8dc4cb585c202e40638cb183d2311a657c0db054132b60b18460995331940ed4ca788a63c6a652c54d22f132861af82e0993b3efc3bf83930afa139414c871f06ce3e0a64cc5a1237132561af835505c905660af81589923016c04a4c33819a30ca646c6c10eb9315e07b8c568dc714cc25986e2991715f438f476581f21d92644c19f05763f3263ec57d071231f40d34c87827a0b9a640c143238131f67f48ee48ab3156440b4c6d866231b263cd08f0026423263ac393100531c609a8143004d31b61938aea98d30d9c14e4c6582c211824fdc63d13f531861ed846c98bb18e43544c5b872631661b3827898af03cc0134c2786ce0d641b68c2698a70d9c1ac82e2989f0af435f4c4b888a1942623c2bb004d203e2c383db101e13b2621c17708c130ce2c781b4985f1b041744c2b853a308c15046198aaa159c30c846e984f3f8c8828372950f0e9c1d18a86982f0e9460b4c2380c606c260fc18105d1306e826908f1fad305e1d18b68982b0af41b94b85857a0ba25afc3731fc609742f44b2f808e0fc235cc6b90bd12c5e1ed846884cb0284132481387b6204a563c147036927ee101809304a9265612e914692f30e8c7ed48d58ea20eea455c63d0d5122a624b9048907f125c6f9482987660dca40fc41b05c1205e12e8650902b18f43d548138a7613ca408c1530b3606ea407c55f08d120161b38280900706b417047fd8d0a1f3634485e88f970ae488847c989421ab23d5c09304ad1ea62d084888f470e4c3d0c25904f51e6e343868b0bd11e5e1148b168eef0df48e947738812413a231c60908c5116e21f845a884b165c212410f916a043a058c5fb01610a8e03f82a28edf12cc8d14761805a204a3afc39520d91d761c982e28eb308dc8b0475780a6455a3a9c03b0f2d1bd61c285c888fb167c23e469f8b3e10ba14cc38905310a4e2c082928d3300f48a846958bfe200a341c57523010c36207830c8cff08ac821464f9e761bdc37f86fd1e7111862d28460822b182408a46458b2246c22fcc4372179173e0358cf88b9315ec8ee455d8af60eec7ec91dc8a2b3a4c13c4501828a06d2272c3890afa1dfc7df81a71f5e3b9226dc2031e5d11f621f84990911118e1f4858f238511861da80fb0385116e83d846a88730aec17d44358b2e15cc2d5443198e631c42b4416d82da4332217c5810932171a215c5010375109e1aa827a860302640198300884b146c7e94423876239e220dc36705fb0d5c13d42fb853a0a8404d8fa485eb0e4c78c82e285630df477a42998afa06a2149c43f093211ba141c1a90f0a20dc38f41fd83be12220fdc6790e6107ce3a981bc83db126c6f941df80ca423a0d9c45708c615a20bec605196d05ce08090b6824b0bf41a682fa822b012487b410f8c06107c89d806b07de40ac059c587087e2282058c2d303e1022e1698ad880fb207c0fe403580c205ba004c009000a02c40878c80801301f400480351876043c61b8c3f082602c460d808b016600140cd81a1022a22d4615828d2096410c61987a108ce1eb406b8267055d045661d8c37187e104c0458013008e0114619843d183e412c0f984c518564114308860f189e311c34683072111043e002869f021e002401a807d1876022c0598005187e0454623860f116a0a0c0228c33183e1034851410f801200d40588c1b00fa30ec0028c2b00ae30ac045828308f230cc623810d0d3e30fa086c5ef081a20a2058c065021a1d8423d810d024a00d40048c4700fa30ec04580b3000a30dc45a8029008e01146198c1f184e101c26285fd07ae400440387410161043600480350202022a070c345049900d608680e10069040e0c5824e81c3038414940e382ea145a055c5fd007a05ca03ec18d000a0024059807d080a10746198429187e17bc07188b50052022c0228c1f184e05cc62584230156311c3078741208a201c260901d03e2)) (q (ReplayFast.packedGroup 6 0x15a2918d0ff23e148b69168960a45f1a7431b863b19a6421a916c9450dea25b2915c69d0c76312c843522987da00642f4522790960aa442352258126476a5f7cfaf01ad2f0e2968bc2914f14b45f748899112458445350d58182009a565c2bb21a9296e52d8a5922c20eac56545e58bb6179433d48f3857623ca264c5d5099126964cd88111349488e36b82e2a4430c9c3bb521f8ae215cc2b78a48a43b25841568968a4371b3c7ef52198ae215bc4eb43df887a0f6c1ef867aa42f005400980fca42b09f44bb521392fa270c155899ea42305042774b5f87262d7a907c7dd0995334666886a89e773cec171520d8ae215cc2b68a4c994f329c79649158a5a14a448a520b83ca0932904c481240d3d161c98f44a40f141c29f4b638bb618148fe8027057604c4090817705cd1e5e5b18a5d0f2d481630383e8965f181c59752038306063c170520186be0d541744a858c3e40ac10c863f0976176c8fe802694bb2a14198832714b9297e5b18a5994b2297a8fec13d0095296e8fc8a5aa3ef11d428383ff03f200328fac39304fa1e846da51d79782475c29482ab130147ce0ed80fb12ed43fe1bd837906fa28424c1c18502f643fa3c3c78703751c6e4af8981128e1c6c4c151bb8b3246ec0dd40af92da02bc4a251ed837e064a8f2c13d23c947ae246897ea3d347a48f58225047a380a8f5cdf504623af28f4cee71c66088c78751e58262315a8f1c6090db147864b18968a3bf0d9c1ac82e8983f0e4c300827b05ea0d9c60f51dd8d3a18ec1f7846c9147227c45182a9114d474e291852917a931763348c5ca387100c2ef84bea10f17a47e1912099fb421c13e827b008a33f28d8c50f0431018603080631b011c6e2cc86c30e35468e2b88cf89643148c590519188ea22828c1c5710ade2f42623cfe3188e0dca8c0c343049d454e4ce89db87e6273e294852d139d2676291852913b525ee29489d513261fc44ee497792ee26748a9897a9e270a441468f12a2eb3ebc7d890a90c0a180435451738bbe175436c4a7983d229e2687c6710936343a6b4c06100b6064a318c6310e1d2d8e8fc916107560ea45b14a798bce176c6b44a5b94b6297e52f8a79054e29ba8b8c2b106fa3f6a4b1c9610552258a0f9c599074e07ca8b6c52912dd45ae3d781bc9e6f0eac8fc4a8594be0ca45424ab9864e29b24bdc97b15711e5e77e8f371e3a398470880370f2d2f062968529178125ee153897aa2d314a44c95163957614ac55f4bf98ae215bc2b68bf894d3166c1d591bc94b7458452cca6914b60aa452c4a6985560ab453451618b320e9c8de4111845204428abc7e10a8125de8ab8987055a25da8afc37906fa265a8aec6550eed13f62cb84fca2af0aa41558974a2a70a9c4c65139874e2aba88fc589208e1cba645c3890efe3efc14c8c8b014e447a604c6c705a92e7689c8c09173944e636291388edf162c3b75121a24217a20d7c1af08d2423201ac03522a3008400e80fc8d731ae42b4514d86760f128a5c343227f021c12646bb8d760b1217cc3a905f106ae1c08577035542960ad90a4a27b0e64619513b82ee4302280c58b0732031c28051398d862e5a89bc2b705a944d61be871ea25f12e42b4505d8b162282390c62920b90e0e1c1872083f70e6c0fd51278c121b7a6b2c63b1ac90b561c082d520cd4486011801f01f930263638c08a23f194c13e46b78d6e1b6a88dcfe10f81446635e84bb058944560a69070a2270c7c8284b87a2262e3c1938b86a2270cb41918ba89db7153476d51118ca61b0439051059fb63f7287bd0671fd21a0a874c16121e943960f2824e85ab04ac16a50d3807e03420ffc61303fd434619683baa19b19b439550cb8c3e17a2864c63d07b614ec21e50bd8b1a19b40f64e418b1a19b421f8e40a16b42d421150b7868a412a85ac36709b542ae34691b49063029c41850a5857e136a851c0db08454226106829aa1070afc1b94c61894e3182840cfcf0abe412283dc16920e31684860506d8c0613ca833c3810aee04ac0d350558f8241461d183ba9fc30e242be877f1f7e3f82408c3a91021413e2ea86da9fc30a647f0871e8f171dfc0d342f982a6166c17c878b0375413630086daa0970ebc1e242d58f020b526bcc57d071235e414c5045804600640684e139d7e411411b82351c2541161198ebea0872eec3738c0ea08306b417444398f3610e2818c2b9066e200a816c01b0026034a814c3970daa162439950198d1a46e2809cc150bd1401e30082e69b4703ec6d14ff7a2060a7a7e9c53109663f3e1ed900a9f97097c8c94fc383ce079414e4fb58eca3ed27dec207053d190638b86409f6b0a7c8e6820d004d305638a8c149f6301141734faf808a0b827d6c2a10536189c0d84fa58b0e40a2640c58f072a32023e4c63d0f911ace3598feb0db13e0e25d856882870e540a14f3b8d6a1b6279cc1e905c53b7e24484451fdd248649080269dbb12fc10c4ecfa326009a6e6c43f093612243428dcc90530ae44144ebb828e0b9a6e4c43f1b913a3e13783529cf3163433687329063194c24d88309ca3188480a4e419be611a471fc047213137767e48ee49bb7161c2344dd78c521bba6e9c76d025d35e63c28d788147159405184451f59374630286010d49373624d84890d1217a48ec8dc98c1211a26e2c66f0f4133d61c983430272) (ReplayFast.packedGroup 6 0x2b2a8adc5730ade255260dc3c303b6063c60d873a9beb0af490d4d7188223d32623c43d07be0f8438b8649188d20a60ce88288abb0e142ae4cd180f2169c1e18cd10e7635b6337902899a30f0c07d834312ed306e1ca8ac7028e40a436a9235008e13ca2e4cd71047e090c6a7415fa3d247ac7138f4d1ee2104490940798b9201e40af8c1b0ce21cdc1c983bd078633443d08671103d334624d911d072603ec07980f7037e334431d824d248e3b8a668d11d0c3e19c41c98cd10c7e45d46588d6c9837057c2e48df503a2306c35091f49837057c0e883c30b920e4c39b8c1b01ea09646b08278983737d42e4806518353cae79991eb1e5537d60e4815e9ac345d406842d9866e0edc16c415f8b92169c0af81db02720e4c39d866f1bea4874170481f80ca35820afc5c90b4e1cec337908b00f247b40af915a88370e4c40f415f830614fc479818f072606740e08fe30d46106c0af51ed8b4e422c2e48393033a07148f6921d8b4e172439d866f00f248748ad524186f606a290ec3430b4e1cec3378c1f222d106e20d8cc6a3e7079c13d51dd8ade15b45e5495fa43a257a854c9d9091a274a611cfb1211922d612a86a9099240522e4c0790b4e172461188b50e760e2c0e488b509360d0c1de81d1248642a48ee91f30d52194c00450a98686331c64391fd0c1242a28f9d20b0936477435491f304a9335e351825691e712ec4794c2398461cdc2d385c919ae076c07d8d4899af0e5c1a18139038a16440da908d18f2335c00c8c870e46336a611c5a70e7601e40e8897b12ba27644cc86f50efe1e143fb88370a821fc424689d0942f14b450b45c9a2a6169c03c85c9116a1cec1a0849b071607449218c230ca6002434e81c9077a29e438d8e1323e73f1c60a91c78c5a4762611c49b19a122d624d91c68b9301e4611848b01b6169c2e48737116a47ca916d1972216451245ac1c5116a2f04294922d03e625ba45ac8b5245b15bc2b689d48b93036c2d3873b039207442e4897b92f645a4294883512ae27543a786f48b932fe42a087f70efe0d1e91691f9068e27644cc85c912b9410629489809847410461187370b4e47cc1cb8139038a16440da82e12062423463c835f06ce3ec414e8c2b0e46188435442d9872e1c4c0cd859106e60b64399504180f2308c92086a90e461ca439b85a723e61aa40c08337072e071491a81b5242e41041af8367249b440c14e52418e6e169c34e91f3072e1644399861f215948fe13980029cab05a46c04c238b4e1cec1a0838b1caa1aa426490c705c60ae461191bd9c2626128b1cf33130939562d3873b00f20d040e8859303920e2c92080db0d3a48fc1b4836b241246f48b191eb22d214a44ae89d51caa27728b1c0032496458c736c27304e239b2925c233046a383a8f5d1eb12f949261f4903f0c120b9a799cf33047e09047194f339c22090c79951c7872e16347208e790cda471a923c2b9062a40141715245a40a1aa2921d1752131431e30290c70cf546f6354923f057246f2920d175211946f68de8f291ee6389c735823f04ea25d28decbf912e6274c2cc91bd091a0ea44dd523f9aba18fc17185df0db148ee34e84692473180c1f752038ae215b45ec508f80920b9a812c39705c53cee3738eb08f7b1ef43e24d49933226a419fc2a9139501e603c863d1a920cfc12b4d498b4e128403c863d0d52120424283f30ca6002439d83970e521c8c6a4834324161d7c17291e503b5291e2b9856f0ada291a552c5230a522a9279bcc5d0b561fd43fb8fbb0efe06944f98a53102228ba534c9e112e629a44d44f1995a63cdc5334df587263c6262ec5230a52301a45ac97322c2272a25ec019035f0e5c0c4d1c90e6504d600b8e0280f304d41f983f5090a120425085a71bea06241c58737068229e403c84bd0d3a22d421e81831e76164c62e81ae9e77352490148b58c0e40941f88d491e7512f603c873707e60194242848109421aa431c8857097901e645a8078897b0d041c583bd039212f42a9859308da026c84c908f19623f3225eca791a920b84098802701420b8c60a86d8831337d409a83f3090a120425085a70e760e5c25e86a90ca6199c39487230cda00246a482e307e20ba40c4843c897b169c39d839721160fd4032848109421a74214863910ae48f4842800d097a47b60ed81c123da3f8c8f244bd80ca120491e9085001a0e5c2d381db02ee06040e080fb01e63f8c6588027024212f45af89769beb04d41f983f500ca121424084a10b4e04f491d838b0e6e0d048ba800d1bea1aa491c82e09beb1a7431c8df4a47704f41f98485090212842d3873b072e48ec35486530e521c8c0048d4905d148ee2d3873b026a0fd434e813d0b4e076c07d923b12ed48f62c68468a47700643c1825d1e8b47247a24d498576352291cc019002e0af46a491d90b2548de333866d07e13cee8ec86b505c537d600b917519a2164c79d8d4986d60af46a4413587e60fd424284810942169c09c839503a204d43548df50e7648d62c8866f0cda42340da4df583a204e400c8df50e75380e886816e9beb0e548e58723170904d61ca869d10ae469c00b8134902f205c701821f1be9205e11a82291d7906be17090a905cd04d61ca873b234e16443998025026a06d48e48817035d469e0cd873b246616448d38732a467066c39d908b0b22))) (q (q (ReplayFast.packedGroup 6 0x431c74187a907fe11142238b630cf53a0e2e78e1304aa2be47954d979db60e540e88139036a1cec67ec7232211267631685e88ca3179435446498bca098c05080350b4e12841fa843d07e619240ed838b0e6e29e435486530ca246e48ec8595057a267490685ab0fee279c7df84e520ae1b0c4ab46518c0e0fc4863908e8c9300d42508edb087a0e5409c81b5160e1aa22f2c263014200d42d386a30d2e1a7476d85e50c92076c1c587370ca210fc0f691752475194676d80d522a61942324c6970d463b6c34e839503a204e439d8193036a01a43d185a12055179634b80350d46187c76d869d04c610141f98639083e18f416c85e521c6317406a81ef83de26122f2c395027233f216cc1e905b10f7e1ef85e50c923b3a6c8c4f109de1b5c668c04707d92cbe3d48402960f119c59746519be642a44cc8f7304ea39aa16cc367057a3642131c3c304c61a3434980a10b4e1cec1cb81db0b2204e40da864d05b1098e1e180350686098a1a3c3f51f8e10f2131c33721d1039e13186508143039c05085a7068e0e4c34991f30d0a1a2417a91c919a10d1e1c9869323e61a1434483c30e7606bc8e485910b1a0d1a57dd1c905e92be65838af90a362bea583c5270a422c1a64acaff0a4e2c2a1d9c5e904ba365a073c0350142169c07383b3039216940c791b921161cec6b6866f1bda14fc35491f70e4a32521d9c0a10b4e484c1d9441d872633221d9c1c9006a169405085a70e7637b4073841d04ae0ecc881829f189d37b633783930d46187c24491f30aa211140d7441d81ce00d420e86a318863a0c1a18c4fa3ae47a44c2441d814216942d3873b006a1224222866f0aa23c6433783930d5247cc30f91c881cf00d42d291b90142169c25083f509121544222844703920e4c39d866f035e12f490d81c501a102860e48035083a039c2d3873b20521b5434e8cdf18863a0c0504a698baa100a20ec0e7006a169c20e48b58abe1544278441d839212842d2873b20521b542c486930912157c0a084f1083a13d2073c0350b4e22d4073818f21e9039e0e485a7006a22d484386930b4a1a84244855f0e761c8c53481e50c5a01ac07391cb0616313a534ca69116a1a7412a8deca1d33fdc4bb50878d2616943508489088a46e434e83f5210e43a421e90f583921cec3918c94a1d3181c33d87231f8d421e1e186a107ea1a7439d87231f8e063c21e4fc7872e48dc00c8049170a472a79ac385034d3c661cb8732992b060c0bc8c9521e93986156899887670ecc8744cd786be0d5417148b59cc229a466b88b49d073b8c0b685ce9cc3072445a86a3094229a42d38ded0a7e32b44bb4ded806a25dc1da80d91bd326748b14cfd900606d245aca69116a33f46e4c69704ad33f653488b52416169401a85a709121aa42a884450c3e06bc66848b5839222d4346897698471cec1cb8189004a469a45ac5a5006a12243548551088a072445a41ef984608fc71a8e1b1bd207bc6f64c239d063c7473081ef1e6922d630f85a70e760e5c45a4c1b872e1a14344843f0b1a39e491e8dc9097a0fba534c3c30686310c4bb48b58e6647240f38ce712ed207e010801701a51e8e8dc86a309121114223861f097a034a1a3c39319f906260c4873a83bf16443994035890e00d20c4c591031106fe42382a710950286128897680f319c413d403580f2306c2d380351ada1cec05083af0282096414e83930f461a7412b82e10572440a050c0350b4e01e46b6873b1836028434e82570ce206fc06d83bd03be36d41a3851902f2207c70980632459207e90f8f18868f05041c981931a7209e20efc079037e077c0e040a1806a0e4c0df881e806b11ec0df8c1b00f2036c2d380a1006a29a40ed838b0e6e0ef40a088b50a3214ec299834718460d9c2e7829c9847161c17284df21223ebc84c48b5828203e435486530012064c61186690cba44347e382bb11693f1e17286cf210e0ff469bcac702dd308e26482e104ae31e2534c6a9038234dc36a866d184500d62d38079014206fc60d80db1f8e076c1c58737077a00d428c853314d135a62b8857314ad29a653485710ae6256a01ac14122a21aa43298009032635a401a8d4d85c222d61b582b91a9900d60a08d6903261aa43298009006a1324185840302d222d48cb8e1323d63cc201ac1410a76064c1ef83f30e2e192483e80349f8f485c3548395028e48d469bc1d10e7502862d380790d3a40a439d80a1087e161c0f68ddb07ca074484c48ab8ae2279a050c5a700f21a74814873b077a0e2c0df8c1b014203e466988ab1a6e03540069117028244847e38c15245d448614e836705ca1b3c91751178282401c88b4d379f86051c0e09007184642343678faf0bd20d9c69b48ab8c6a18e44558c7905c61b3c8434c7986ce0ae461540a18b4e01e434e90290e760ef40df8c1b01b6485c63c81c10282401c890863d07da028428c8347a15215043fb877f068d028631b814109e635a436780fd014248aa890cc1b00f206fc2d38141200e1a74814873b07160b841b382bd1896448431a89852152492c001521d87122d0a8facee304a92b1e15d813705c107061ca8ac6837f07040df8c1b01ee03ec8fa8257245a46f290dc1e704f1484e6b68cd0a3eb01e42d3869d205233460e4873a983701e42d38cd118350d1e90f8346a3db105c3ac4acb896e) (ReplayFast.packedGroup 6 0x2840f783b7072e422c25281f30c6a18e40ca80ed0202003405182d905c5028e1cb86cd0e4a028c15d82db197d028e051811b890a08643d384bf0236064a0cac11307ee0b640ca8bef013a0dca0f9d2490c92036c08091970f2e2f0457c8aa507ba07ca324cedb0c3e42b478c451182be00d40e385a70e7602840e783e103de47d42d3873b072e00d425286a90e463ce4333865b148e0b8c15e8fef006a129435487230cde0d1c7718e1315f2296c241cf1315a507be1cb84a501e20a7c76d81131fee0794316834319b61a7433687230cde0d1c64385cf01ae00840f743e1806a071c0e780a10b4e057c39d8397094a050481486d51ada1624279866d09e222d42ab84b31ffe463406d80ed01d60b9c1748343066e32c41f08189831215cc2b78a4a8313062452f4429958a0aa456943dd85560ab458e848d16350626296852317e102862d3815f0e760e5c0c78183221a06240c1818f006a169c0af873b072e422c25283dd0b4214dc479842901421aa432987290e46199c0048f3905ca0af49048ede8143063c0c190070a6e028477180670c7d10a625285a101e20a7c7fb8207231a079422281ef2392321a1eec5a70e7600d4252853f08520e5c35487231e720b9415e83f5239506260c1818f0b4e057c39d86d505cd057e0ea8034820f16642cb8aac81430fd41fe853e806b00d408385a70142057c09c83950d0a1a24349873b0b22063c78c81b5097a1b4c3668f47031202ec65882e083131a24349873b0d0a164425e8139072a06d40d780230312034a0afc1d1014300d4344868d0d361a5c34981070b4e057c1ee80a10e760ffc1a0871b202a2d8a050c0a10b4e120c0ed43dd887e1a143448397205248f42c68c1b07ba11bc0d7802323e6033a241c0350d1a1a4c083851901420e2c39b83410c921e8c288895d13ce065c2b98711071225cc2d587f50fee3eec3bf848309ca269414c8999056a0eac747415f8142169c0af81da8f4716644b9471b86820e2c15c818305c1057e39b80350d26041c05083410a32057a324c34107160eb40c181790c91057e90f895d13ce057c4b984830b324162324c2b9062a436c1724511915614422accfe90fe114464ae89e707121c7c41a87e1086a2782241c77f0532029c1c9827f06ce139223bc4e505320d9c7dc415fa2b625cc0af8599238910761d3882282bf26644ae86f513b100d6083818f02be095c083818f02be00d42508559083a0ef41c580350942041c0c185a7031e057c29f91bd07fa120a20ec107006a1a84250849b0b4e02840ed873b211640a42c891f70a7d00d608381830b4e02840c7815f006a3b6c354841d07161cdc1de81d108ee14442acc5330b9e46f2288c1350ca600247f18edb0a7e481c4798447087e07bc6b0920523f911de01a85a70142041c0c781831db6057c354841d0716194c1de81d10e6e14641fa853b08ee120e3b48c7905c111de709871a883b076c39d839519fa06d21efd20b0c7d057e08380350c3e1a7405085a7031e060c80382d902be098e1c582e083df1ea41ff8ff082bf1a8c21481831db61a740ed810f0e760e540da87a32052168429f410f87261a748f9810f0e7504d62ad85650911043e35186971db6187c34e8ded0ab206ba083c10f093604d40af86a1083a074405085a702be076c09c8193021e041c09a847508ee1a841c9873b211648cc6b685910a2204748d3415f821e04d435184a10b4e0f0c39d8d6d19e20d0c3b48c4e821f098c346810f02be0f0c12b81ee84c7043c09a815f0786095c01a882503df1da48de41898726008c0f4921b00ee0b820afc10f026a0e4c05080350b4e076c09c815f032607bc34991f30d0a1a24349818883df0e4c76d8069196a06d20afc135072604e461985a706860cdc39d8d6d0cde164478c8cf10d5206d436986890d0a120c10a80c707de475c0af410f826a0e4c01a85a70d2e1a7476d91f30c3e098c1e181ef04fa0f7c60f83b305b218fc38a8cc700ce107408790e287bf06b41c99007036a0b6463a41ef8b4e04d401a86971db6187c13183bd07861cdc1c9869d23e63ffc20283f307ee18e420f863d032a0ecc16c8c1507be438c908825b0726358462e81ee87bf31d413e426387261a748f98697183e0ecc2f181af0e7504d613180a1026a0f7c25086a10d4640a40a081930b4e1cec1c583bd0c9205a440fc257220646f21efc1350b4e00d4050826307be1a4c81486890d1a1a5c0a081930e760e2c40f85e511e6059c0b490151c2609541858f3123d618646a6481f8282064c1f983f7158e380a1efc14103263b6c7ff806909e213bc36a86d70d9e1cec1c581d1077a0f7c32485a10f520ff48dc84452451192618580690b9e3ddc69b43df87b6107c1f080d50d520f7c0068021188d17960348402826b04d4344868d0bca098c324897b07fe207a4bdc2631d05207e12b82172379194600d8013019d192613183f30ca1120e1f9848308fe308a09ac263026a126c2f280a10b4e19240ed873712f63ccc12b89848f0f1e1c2d6465184ae37a2324c5a703360e540e8813921161cec0c98591036a40b440f86490a2205ba324c395206104d632485e504c6028401a85a70ca2365c0ed838b0e6e04d406a843f0f523a0e2e78b639c2609544c241359db62d8c21f90910f5245dc0098049026a064a5b1cfff2492)) (q (ReplayFast.packedGroup 6 0x210e0538282860717dc42142ff86060bfa538c6d50e49021622780848bf717ec1388a7122513706277913309e10f5e01e83d69b2f09cc11990529ac318a485d4d599ac61c246e34ae99b4a1c246a94a8595d22a146d84d4d87123f6c40542418456090468e4c4798a20bcc6234ba38b862e8a088c0530221002e1188613001534ee31691849a6f08a4029914099fb0dbc1b290110ed133c66cc86ff1a8d336e6ca86f70e0636642dc8d8699a705fc6624cbf831a30b265ac7150c560c1c3774c9582f6315263ac6f90001313e1478acc988f3124616836f06ca0a741158ac9851e2b22619d10323de173a590cb211ab61c0c6a5499d8e2e1c544ce45b98e2a16e2611c7151bad306e61c841318792fbe6268703187a1c5437b8c510b7318a42dc467f9af61c0c6b545f38cfe17cc32bcd93090e326a005c6330016195a5d1c3c321152e268d28ba306462e22286c50d0dd92d8e38b871521952c8638487051b59137e26f86d8963b1c546ac4afb95f635ac2048d86960b138c36c4afb881a104c6b34af99ac61bfc6f34ae98dfe1bf46a54ac79a3a1bfc69d4a858e121bf46af4a5f8dfe377a3e7c44d0bea1f3c24a424580ba091404a4a5b84e6414a03ec05704560a3403e4a5984e6394a2dbc5b70a0d189e30487968c37186c313825093f7161c84984f480fb184c03e49a5864e41424bdc43f20410f662fe83d8908709cc11a884286c70da41b18310922b0124479c043032522d616682cf1d49174601785d08caf014c1148072806f114c01b865721e1228e139814a91130d541ab830b0b9e0c42417c2211c01208e2af855109d9205e2ab85c6845b08b46fb8e150442381a116c817047208b476048179da2088c78047a78f4e08fc11a8ed08f4f37dc1198e1487b320bc1ec421780ba085a3cbc57f0a5e3f02394c57d0b523fe4772472585720cdc8a4470b8e1633e221cc2bd08711c6e1c887370e611a3e31b86a88c9b15cc4ae46498cc2451a31cc37721a1159e2cb85230b55155603191fe8a230cf44fd410f86f6043a25ec33d214902c61a18c86807300e4058448581ea3f2a241c68f19a512068e7910085f73f0c17d441f829a2ba21f0c3c721f50f76034919481470dec0514347846e087c78542db8c020bd215dc50b0bc908561d283a316d507ce0f291c6832b386c2048e3283130b8c23982e082bf0e1c38e411b870a06a2050c0a10d261a24342815f0236169c1a0873b072e47cc0c08f448237028424380a10d26169c0af83410e7640a43468343066e085408d86850d121a5c01a84a50226073c0e38177032a306c2c683f3035e062445941958b4e0d0439d864d066e0edc0ca80a720520e5c1a18215148e035c01181a1035e30542a7854d1fce145c0c48c5d03e506268f482db0556474a0afc0a1090e02846e480350142075434286890d26169c39d8189072e057a0f9c2650b561fdc5018af50efe49020c4c0a10d2e00d434686890d0a169c0ea873b0ed2384c1cb81891cf2228c8e44189806a129405081130d1a19340e386970d261a2434285a703aa1cec3b48e132052073c08d81f30036008401181a1239206bc2a7854d03120ae481242658b32299a0c4ca470c9a169c39d8397014e0edc60a8fe70312048c0b88517020e3cda0c4ca47032606240b783f3192907ce1cb8bef01ae0d7c0ca41ef86aa0c520cac3970032011c25e91c90aaa182c809411b8142063c34b82570235062652c85990b561fdc3bf8b0514061bd4562411b806a028434985a703aa1cec1cb818f0d0a1a2434686970ed2384c08d815fa3e62bea08dcac515a60aa457a410f870a4872060c01b0026035a051cdc10351028605085a702be1cec1cb908b006a073c0e383e10182291c05182b9066e043c06d80ed01d60404006811b02d20b641f98193249204f401381e5122a3ce49058889032a384a08dc0350b4e057c39d80a1039e0f8406080a305720cdc08780ed0202003419b85a70e760e5c15c908b05c61b3439284810235043e25281130312043c33786a883130e5c7d78edb01ae008c04e81890d3a187c62581ae83130e5c354872305c50306252843f0cda48f42c681ed01821aa4301841f07dd028e0af8035038e169c39d80a1039e0f840f783b7072e422c25280a302ee0d0c0c485a107fe0b641fe81f301d60404240800d1fc6009c13286a910ae47f2132c729225e472a0f9c3fd0b420ffc1cb8edb1ffe044c3d485170ace11143778fe3035e30548be90ec8313028c1a1815f006a071c2d3873b0142073c1f081ef0312036c0768101001a07cc34e827d148e0d1a0f9c3b70b4e1cec1cb908b006a129435487290cb619bc1328c1506e60aec76e418981460d0c1f08035039e291c2d3815f0e7602840f781c71dc6062408781f3068f317452f41f383e6474c16d82a905562b1216dd1d315a60ab42948b1e83e73c4c40b8ad2831300d42d3815f0e7602840e783e103de129477180a30686071c35487230cde0d1c0c481f315f22f0415582ad164107ce8f48482814700d42d3815f0e7602840e783e103de07cc05142d9826223ca0f9cee300cd028e288869d006a169c0af80a3021e040413e40a38a221a740af80350b4e1cec25280a307e60ffc1cb864901d6187c31f90071aba04f465841958e4a2a12051c5110d3a0f8401a81cf148e057c0e385a70e76) (q (ReplayFast.packedGroup 6 0x359c67b8d7304e6092c857811108a231aa125ccf70aca156c61a8235231a25d20ffc5530aca11a438a871703ca17a42f58cb503fe363c6ca8d990d62364c00181dd078e190c30a873f101a1e4487888a318de08d48578c3883ff102c20381ff1b4a064462241ff889a04445d18c3c82230d742a98561030a42bc27a81b5022209cc0c3c27518bd04461b5835d05d21c4c5068b4d169e41945954089809a1a8c34b8134806f013434b86a30c3e2e8c088869d215a0dbc1b2829d0c3e18fc2f5835d04f6154c2b2885708d21584276808b00be2cbc06d90af030e00dc001865703fe349201bc0371a1a34d46e580891aee087c2268abc806f15842a984ed006e0a3c0ff8fd51a1233dc2268b76806f34c46908c63080e00da0ffc21f051e2b342958ace830f36a46808d291b5a31cc10f828f0bf5022e1b78365053a0d7413d818703fe022c1258d87081630f2125c40f080e30e2045c24b060609cc0458c4f1a610c0e2b0855309da33bc7ea828f16e1092e2b0855309da2aec5a4808b1fa907fe1b7835d04f634347f38c491b52364c0448415157504465d1836f06ba0d94125869d053a09ec0888c491b52364c0448415117a07fa088c30d060634046948c3d02223692186c0031a4a0c346c74303860630b46148c45061b0a3c13988b703fd0c0e10e8415060634c4684828f0c2e014c83a85d0860707fc45e88cf04e60a3c67741ff8c762d8a0c3cd211ae630d467b8d77022309cc088408b843e08d461640899a1a09cc6e540758a4a303a026c0751b66063c026407580ea379c2ad836506d6158428c80891b06022c675851709f6173c69f831b05ee2ebc206840f1b8e20ac62a408b8112360c026808b081e3252045c0751bce1bf46e3861f0e2e1c54045891b0bd1022e30086f91bc5022603a80890c3e022c6f3408980ea379c044808b8dfa371a044c04d0e2e1c5430185e92452246c42b849b0496367420a8c5480eb013438a85b90c520c2c67580751b8e32d458e86ed1a7e13e402c808901160cf442b408b85da36cc0268d191b0617f41f0818119a902260268cb51a7e346410f80751b8e16e46d986290e2e1c540448c55081e10546c18d9d0c06126c9144089809a01d46e385b91b6618a468c835d0aa60dac2b0824b10ae42b40c28d8309da378c66a82e91d1e022a03ac04d00ea062c62a4075861633ac02685b91b663464017823d00a2106403a87550f8e32d46118d3f05da07fa026c04d1ac6022458e8de70df61c046f18b051b6502266b1871506ba1c4c1b58dc71ab21c1457c8db31bc61bbc35985d509c501360448c55009a371c0c381e5133a34646b1802f0e0a378c3048d83082218146ea85cf02d233ac0288302809b061c0f2899d0c5a01346b18d190112315411c802f06ca0dac30086031bc6360c34087990fa20c346d985cd05760c520c3c36506d60c4c1858310809b0d941b5804d00d601a4188404d80d601346118de6809b358c68c808918aa08e40178d3f009a174c7cd408980be358c044841f1d521a9c68c823306ba154c389836b0ac22c146f182e30a1a0f54124818715ba13d4831450d8e2a0d941b58313062218742864b058e2a0d74389836b16093aa668c87150e260b1c167904d1bc51a9e20f808906ba1c54389836b0d4e2c163008b0520991a9e58e8de71ac61bec6f144e3a12e138c170441f81123aa457c8dc6811302246d990311ac5022620f8d3f03ca26741b78365011209242ff910b20224362044c41f1a7e41446d98dc7082610346ce8d8308f20224353505183ca26746d98d591a32358c119835d0e260dac12486011aba2bf46f186c515ad40c63808de6883f05d41b2836b03ea0c446118ceb03ea36cc68c8d630466156c2b08de70a2e13ec815824f083d40b62ea86ec95c70d941b586e506262b8a812c4b30a5e13b2030c3b104b20ae473f8c89034241e47d7802700c24222810c36706b20b823b1c23704e21d8a809c0b721a939ae80990211cd61134733502188a2114c7a650139ee639c42278f5a9ff704e41704ff1866e44927f7c37b13491f5e3ef87d6884b1b942124fe7846a3122199c3ad0665030e061827886670ccc8a24fdb8d86057a77fcd0b044608f478b4ebf9d7e08cc11b821f1dfd1ca6362872885ff03c414f4295852a0bfa7eacd0119ee130c6884eb986de09ea702c235043e08dc7024def9d7208a46f74b05960a0b8272cc2731cb13f2e2f7803d046e3fca7e4c10100193d2e7e48f4b1f561bec7a14f4b8dee1c147a54fc99e923ecc37f8fa89f8f029c0894fb9870a09d40d44e8f89863a3a7a3c36f06ba09ea3f3c7e707753d16336918e9aeb35d41884f3999420f1279bc5770d8e3f52396c39b0cde1cb2799d0670fc6133a795c4ad24791ece19686c506fa1fb43d98837069a235278cc13b22793c4e2c48f0f8e6e19bc8014f0b8e6e1fba784cfc923e13c06896870e9d8b0e740da42f9856e0c8c37382f89bf33b141148df89dbb0ae41998ecf875a0c42760cffb0a813a963fb8fbf0d053a3e2628ea49d0708dc10f8f0e9cab0ebc7f64a5b8bee296a729c5830b3a171a719c2271e11386e1388e709c2b455c41a43d9807a0f623c3c59907521e1a2acc5590de9380e19b8e549bdb07840f183529bd31b0c3944ddf87121dfc7df8d130531375e227844d05053726360812318f9) (ReplayFast.packedGroup 6 0x370a0c8c5650ab60f4a0c3c25706ca0dac0c38cfd01560c4a0c3c2571a9e440c0558d2d1b860bcc12b8d051a9e08cc1b7836503ea1a6c6dd829d1591061620a840b1b4201cc6b740ab8e2a0d941b58091861618a418886ee810b31dc7498db68003000402683c30b8a422a039c7150e26182426f40379836105c20c8d868003062c000400b8aca156c2a98561051a479a000c001006e0134042807300fa002c68282731b6d01f661482731889002e0268037000202140398089082e01f468485f1005e002c0558d3080fb022420b85ed04e60244677807d0d52121c647409183ca26743048d110dee32d468a4089a47e363a039c0730122000c61c8237005e1fcc3c887c7011234940f2899d0c12336a048c0850122121c354409180e600ec0428091185208dc0c280ab8b9e18b403580aa830b30741b7836504a20a6c1848c2c81573b5480a87690ab6158418383050672422c2e185168123156c2b0841704862aec12886a900d6173c316868d202a2e8c18383050a2d01ce04880851a0a362c6db8c410bee08d401790530f2a1e643d687db21660acc15783b900e6112c24885a7211501ce023803b07d601cc6518101211901ce682802f046a013c14680731a5a10542e78da10a5e422a048c085007615942a9846f02f602446c58db718ee11444c884f70d510246042817b0aa61594237803b0122061411b80ab188a30642288187157a2304304899d04a102ae20b80aa830f05ec055841717dd06166848c2918be114420b8b4682f705ec0c38d0882f709cc1388c7a81571aa427b898e8123000c61c8c6f046e32ac3c887c7011234940f2899d0c120c3437b8d948113014c2f9408580761c5c38a87130c0e3a4c33d869303e609440428089000631bc6c98d25051e1d8a044c36f06ca0a74048822b011102466168cef1a6a47b463140898c2602240488c291a1a317c20b828f005634da048c5f104e20c0c60c408995762acc20b828f189102166828c4118ee36ec6968e0504e241a201dc36f06ba09e47498eb8800300dc38a8001010a34146c58d6f0112099c01d8c41081608d4438805302f634b201dc36f06ba09e41338d050bfa00f401d8d2d043e414c3cc87d1032206146d08cc5080e1d4a044c037010a35bc6c5804d048e00dc0428001009a02445d18d05046a310410f8d2d030a331402e81e51ade0dbc1b285530ac2368427784c5169209c41538c7716e21a4c04482a0812300dc0428d6f1a0a17f401e8001009a1c5c38a85530e2615845d18da1012219ec22586990fa61d240f882c70db636fc27684c3058e1c5438986e117d61b146df4091806e368468285fd007a154c38985610c0a47546df90c50fa61d248cf81f0810b000402687170e2602140018d67007a17f411b86931b26183c04880ab0e823f2c403844b2002407433d83d703e21814260919f1b2902ae0ff8d668123000c11b8d67007a099c3f9901d100e07fc3a0408583160212044c03f06d6158404d8982810b01340008245081217bc38b836f0aca0d742a98713012211ac13c867b0c0a1a4c05580310486021430787410ee6201c62f808919050216686808518fd02ae0558c48812301340008245081202440558693189102ae6148237007a17bc38b87130c1e1d047e588070896400480e83d7029607c4133867b0c0a1b1c6264091809a00dc00082450122079420485ef0062090c05586931a1a1d044038809200242cc316899d21ce01cc3028fd500a20aec66c40ab809a00dc048824308121a4c18781e50aca1c542ad899d03e612243028dd9015605cc66543d3a31a1da2048c4090aca156c12883d319de08dc4be869301210f4e20485ef06de0d941158693053a2b341478d0d189200f4005424599ee17c41228d21031630d4181c41705bb00bc005424583ca26743028ba30cfd05ee0f28d3a807700fc1b5856103ca061402e824502f604848be4001806e01341b7835d04f6000467b8d7304e62d2c6b78ba315f500062a9856508d200dc000803b0c160b741818cdb06061c5c38a844d0812044448986a91a2217a431186f71a290c0e1b7835d04f61c5c38a8d051b1609cc22688c10f9a1aa216ec5530aca11a41b7835d04f61c5c38a860d0bd20b746828d8b04e6113446042dd83ca184430983031a4a1134489403b806e00042a9856508d20dbc1ae827b05ba00ec308861306060c342268b4704e6345465a8cee861b366465a8d248607102457d85b91b310b76026836f06ba09ec01b8d051b1609cc2268b47048f101c5d18da08077154c2b2846906de0d7413d803b081207fe57d8411032230e201dc5f50222000c2268b4704ea317c01d82431852042c4e6403b8e2618cc7f988070076400465983d305ba130436e41118bea00f4139884880031c4c6c78d091b6e00f42fe823708120444000903b100e400480e83d703e2130416386dc800318443098001196a34c2088cdb70e2e1c543058dcf0222183430985e903ca34c2088cd090bfa00f481d88070113400480e83d70d8e07c201bc04d0e2e0dbc2b2871506ba154c01b81e50c42091c65a85e90d3a42b430186970d4609ec23480890aaa04440ff83031b9e00045d186f91b490c0e1818d111a2a2e8c37c8d00860709cc55d8b47046a11342298c39215e31ba0ffcd7f1af62e8c37c8d6a8223154c2b2846903fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27d211bc36f1d7209e434982fa8427006c00980d083ff147c6de41f58f5e06ea0f9c2b9066e0b920f8c4550a9213320c8c2610c91061e24e8df2830b1804802414b8b2e014a0a2c39d0b2205148e04135887e0e742c886791dc2033441f84630f61046640d84ce8223096413c410d84b202e407a91928157053404bcfbb0b61024624f902280ef1dfc7df8d9b1fa21c72039c6c5065a1c2a038c57702563cca037c259084e3fb2015c04f005601ba029c56d0b5501366cd8301053100de0238b0707e21824399403187163ce2005c04300be108420190c301660fb2000c36b06ca000401b805300160c2c18887268017002c03880010062014c01b8073009a06342438077082e33c203bc62f049e0dac1b28313188e30c2039c47b001501366928417197d002e0388053006e00c43178001009a0dbc38a8365049e0a6c03980770016324c14880911a69002e38a800b0123142467d4077800200c4029824115a501ce1b78365053618bc127824100ee01cc5638ad3051a002c64b869b0812326a045c04522a901de03b870514bd01de6ad86f71abd014e000803100a600da038c001006218bc03882570b922bfa038c18d006d014e317836506d618b415d8c33031a095a01dc04307d500de01880010e2e00dc0f2803b150a3584590403da2160c54109403b807600dc0f280310002014c6808d4b1ad608ec4ce803d0fb2201c3a08da908f2361c2478b21089a18146d2403d9a0200f46a5823b0be240740a581f100ee18141398da480a700c400080530e1233ca029c037007600c4000804d00a608dc0388d430122355c045875918cd02466a1836f0aca0d742a9869b0d26351c6a9827b08d209cc2268b46811708dc6ab808b0c1e1a840888d528117355c09a860f225501c631785650ab6095c3b4918d12f9014e384803080770004018803700761b04590403b83ca00ec6a58d5b081a26743048d4280771c240f28d011b5a17c401d8afb1ad6267423c803d08f618146d48c9f1b4a183c32190fd103240746cb403b83ca1c5c38a86090bd218ac5424037806218bc000804d06de0d741b582410116094c029803700e2024401d80ab185230f4626840d186a182423986a102320b846108c4518320a0404b40ab86de15941ae855b0aa60dac2b08419082234046d68d6b0c1211cc350811905c233046d282810862025e1668277156902466a58419186101c661684191a5100ee1b5835d0d820b8c317825304820d9401d8c29059e01c41858311184a0bc456a403b86d60d7436082e304821064680802f00ee1a0401d879106161f1c3b38ce080a700c4000808b0e2601341ae836b150a2c84029847305c24252029c0530e1230f46808d290be20b72029cd4b19e630c468e8d430c26014c08681111aae1a4c574408b800200c40ba836506d60c446118a8481131c542a987130ac21b6c36e860909dd021636e909509dd01de6a582cf1b5900ee1b583650626352c694803b1b6101c66288c2918620d941b58c2d062600ee110843a806300ec000804d0e2e0dbc2b2871506ba154c38980850156413401886a30d3a09ec03e807700e2022404b90d708d2022c0018d47059e3652045c08b0122102c6a182cf1af502463898afd15761b141398dce811733dc684840b089a2bda044c36f06ba09ec56b8ab50112102c045827310ae33da045c8571ae501f69058d6480e301dc6188c2900fa01c4626407780ee30c41198c2880ef08d411f8cf28063013400080910c761c4c38a80ab209a024430185ff0baa1a5c35185530aca11a41b7835d04f61584276808b0ed201ac59780f501e206440188185030e064c119807702f62afc55e83cf049500c62a9856508d233cc6148d01000633dc684823f082a47ac01887ce8323022c2e781692205061e6a58d43081e30c20c2c36f06ba09ec2b0855309da06143d38da51aa635cc2e58dce830b1c4c1398b291576467c1198d5a81570d741b58d5d01232d8c2f083de810b00ec000855b06ca0dac2b08175031a05fc042803f021642841888b1d0a2e20aa042c36b00020d74170804d06de15942a9856104f21a740bd8085012217e427780ab0c02025c5948b2d079e35ac6bd84c7197902ae2b0855309de1c4c1b5835d05c21c5437080ab012f025c6798d1105a232ca055c8bb16c5025e66782cf05a632e2048c5530ac2156c2b2901b06de0d7413c836b00020b84026871302f602142fc8b4f1656283427790f716990216351846e80bb18841248d2e80770004026835d06d602ac04290e5049e0174048818505c234141b7835d06d615840ba818d011a021c6728121004e00ec63b827904e2262201dc0971b42331468281dd0136328c02a91071ade00ec7498db704e626220c2c17f015502460558d05030a353a042c0ab1a0a353c11980850122061456b4091812202aa042c0ab1a0a353c0488085030b0b34669409186ba0dac69540859a0a353c119871506ca0dac0428d6f030a02446968d4f06ca0dac6e18313087506161b2836b19fa173c6c584071b42142c61940ab9a0a353c119835d06d6310412b802f030a0b8c6df82cf0d022b5c3c887c7015602146b7840b19fa362a042cd0500762ad41398271010902ae6208d051a9e08cc69680531f3602ac6e1418584ae31046828d4f0466061c6c5818512fa064469680ab15c6) (ReplayFast.packedGroup 6 0xc041698291037e1784379830f06860b720ffc15303fd0b761bd8025003e05bc1b4831d03ca063c0c581d704a218bc17c8897111e225429186e705b90be619c893305f223e219cc37b077d0be6373815305f23ac429188e6861f21bc43c887f06860be443b430d85a60a440df87130bb6079400c801f0bce0d0c0c7818103161b7c1288589096613bc8ac830d0d2e16840598fc923710c36389801922b202cc1ad87308603071c169c1bf06860b4c14881bf060221342ed80190bce008c19e818f0302071442886db0dbe022441e839d0b220be40da885f0166034a180c0e110aa0a4436081bf063a176c0f280190bce008c067883b067a063c0c588510db60944317863d10b20c04431852d1e023fba180c3a30e6a091c187885a85230c0414881c70396218a148c1bf06860c3418081bf063a0a440e3818f03020714423883b0c9a213442883a3056e3fbc2ae8c090f8a216c42e87e109d2159c259885e86030c340df831d03ca0cf41a1818f0302062c128836906720d941808645073a164434e873286030da418080e103b60f0443b888d11ce237c2cc83bb03ea1f140a987e1071e0f0c47143c186d20f0443c888f11f215cc1dd87c10f8a1dfc3f090670ace0e3c47a43c1856e0f044378897181215cc44983bb0b1213c43e284b30fc2159c44a43c1856e0be41e0888110fe16641dd87c50fc20f0c43e85891f810f0e2948052878330241c7892d077f16642b983bb01461efc3e280a71f761f840de85ad01b6122c089438f8b1213c42598933118616642b983bb0aba1f1448f87e1102616ac296891686cb074c0eb884d10a220f441d82b705f2302442f879710b90ce61b281d303ae0ce21b2c30106ca0eec0e787c1109a218c4338fbf23390da61d383a3111d0d9618083bb0f823efc1b288bb10e63f74463436587761f143f087c10efe0d9449e888311d215cc2b3855d20ce24dc4928d03125d0d961dd87c11f7e0d9443b919d11010d961dd87c10efe15f47dc8d4c86730064011884710a2033c41d886705a20e8c1798d4c8643167429785c6863f15c42d5430d837e038442a81c711220c740f28019067a02341a1818f0302073c478825111c221ec15b82f91812241c48184b309e613a48ac40ef83ca079c1da80ee86030ddc1bc88ba85f7072c4494291867a06fe0f490e524160acc0ba8093061206fc26d9226837f05d40c6862f03ca2144423885907460c9c1bc829110c614b477e8ead05ee06fa148c851064e0e8c4238175031a074c14882fb10760c040a9885f061e216c255830c861f1574423430d8b3a17842f38581085e1a7423786ef237d0c26070890e860b07940f388be8607164476241bf837e0eea180cea704e2392a16ec70d104e1d444d291f1111d06fe896870c81c306fc1d788cb11ba0a9c459886b011a038211bc4a7162d06fe0df82dd119607542ed85e70e261b6c168884d1a2200046f181eb078608dc42042dd837e0d7438981e906820a06170814114f106fe0f381e9037e0e4416e41bf837e0a040f3801f03d20efc18041bf85020c0c0df838b118e176c2f386db03620e2c45d838f10e60f0463e8f491dee048c45a41bf850206fc181c1e7003e07a4180c37303360bec00641bf87820e3c14081bf05f609d472c42f384ea0bca17dc0190046042c06742f384e6395a140c1bf05f60efc90582f307160efc9058281071e006401183008503176c2f386db03ca227c0d88280860309d418081d5019d0c060f282731bde089c72642fb83ce07a416ec37303aa0b4a15dc2bb11d21b1c49742bb8d8a1b0c47141bf801206fc7f14281857637e2077c0ef053508ae75e822b1dcd08b676882711cc506fe1c582dd077e0f0417d81bf03aa211c0ba81eb050221441908ed2837f0b741df81e51d7e079c1168691053a07540df42fb83aa213216ec2dd05e60e3c1c585db0bce0f0436d82fb0602023442382d11af209c477b4301811a219a17dc08d10750b760f282dd05e7075442042dd877e0932070c1e501c10b4e00c801f0046066c067800c85a3219c362884c857708d410f8e0880db0e3400c81e7004601b48f942b3811a482a157c31f19164152148c1cb10790a3e0e5889a850307940f48ece849700044bd4249874e226a123c583085e12ac3369178848b128c81142418396223211bc63d21c906c645d86c5118d06b645286c5115d05f618f913682f71b5482d404584063dda01ac03507160da402282e0811714a46f4403584b21e0c0be817b075e022c12c838b182a011464483c505ce18140d681010d260bec69e8034835b0a8465b829a82fb05ec05383af04b20e2c60a808b1fc632241e287370e72346c3cd882505f604040638fb10f06278c4ac86c10ca635e20bdc259071609e20b9d1031ca9011612c808b07160ebc0228c5b20f20dca022c2590f06022c32980091cfe0ebc0d68259008a175433b8173053605ec0d881d5042505ee02285ff1b1901161d7808b0ca600247e6838b1fc6011421c408b87160dac389871505c6022c75c86050db20e2c1b582e1075e0dbc04582791f5e0f1409b8236811707541c5836b05c20b8c38b836f0aca1c542a983af078a05ec0d6808b01aa0a8414d907702fa182434d846882f70e2c1b582e102460b8c00087150e2607440bf81410db2357430287ab0b9205ec5618abf1aaa)) (q (ReplayFast.packedGroup 6 0x208c3298843209116be2d783d281231cd404845d186fa47c22e6c1d710d9172e04781928b93110c1f345b98d8615d483082b089ff0f2c0a984ff0fd21e3c408442b8dce0ea40a9842a89a7221c0e7886c89a313442a184d28acb18ec12b422b9d0608aa2adc6cf07811556360815e8aa70f241e587468a93161c63e8ee5024620d46a2909a8a5f0194815450d99ae3602285c599155113ee2948aa889ef08a411a8ec6861b181432383c080330064186406180320182271c0192025137e00c8d608873006421c44cf80322d8a120c019048106be00c81ae898f006435c44c38032479224fc019223d124600c8c70891f0064390415980320562234c0191b990a0600c828088c700643fe443b80321d92218c01918ad109e00c9184883f00643cd4401803232121f3c019201d0f8600c91ca87bf00648ec43d7803247221eac01922f90f4e00c9046878300642f440278032009a1d9c2370abe3f3a1d0c58d219906fe11a8e0a81c308a46fe401981c206fc00c82ad121d0e3e3c98038837f22cc1c781be81c303841c7c267003108968d682251e2a088c71d4225847a0894703437584423c5a1b7cf431e06089476943699dfe342c76482311de5001e3bc83e7000d0d7610280f9053d0d3608b80550e790cae02a80990e890c9615f919a864317541f64313896a25ea0efc39d03bd044630085ff0e55030e7a387170762403412c829b0e2a41dc2ff835d0222030c08585c881870d741d88111014e3d1c12c86530186473c1868423162a0a0c501430d8762096414d820d0e260e6c184917d033e420a184c39b02210c161968022804b00940e78984850f0ec414342378b0e08da123c735048d05ee299817a83ff0ea40ff42db82563cda167c57f06410b2e2bf902485770e5c53842b38c02425a037c36100dd0a2e332899485130e5440142879f863ed2140c5a11dbd092609e841a84831ff41d9423386be31e20f4c5ff183d079e2f0840083cb17fc16d41ad8686331a037c36f184d01b62d09018804b15cc50140238fce16aa00fc0c519b90066465806d00de232c0f3801923e609f43c1837507360e6405388eb0046243400f887a804723ac0538885035a00941d282ab03d20314182831d0046065c05381e50e220a643be8785106e3b9416582cf0f6e0a1c14481011cf907a644288670afa0cb40514025910a236400fc57d05321e1441b87ec803301bc465890f003e0d541d081e704f2029c329866f0ce20064433885b06fa15e438f88370ea20eec18e832d0502213200cc1e70186006444282fb05060c7446c82ab00470acc457401f8ca6079c337867103d2030c44281ad003e236446b8283014e09e41c988eb038e0c04445401f8cde079c0618885074a0aac00f88af05660c740e38240803f0e94442837b032e194c0f28711101635344168835063a1d3c1848d9b11d60b2416687b7050e0a2c76486931d8500660f380c3035a006400f8025004624944698921074a0aac3bb88ad063a0aca0f4c85b001217842ed81e503ce179c0f4823306e62d7c1cc88eb110a212c1d282ab10ce353442082af063a35d4428423380020aec42582ab10ce21041be85790c7a1c7c872883701df0c7446a406f80de243c465806d83aa0744036406f919608cc03780ef061a0b441248241063a0acc459424186f6079c06183bb0f82322c12088af113202341df430d83ce030c44243058032007c012802301460bec2b9892080df0c3403742af86f60aba037c1e5060a19c4346806e860b079c822827906aa0c12186c23307320c341be837705a222bc474834305010c360f3839904f203348f9865305a20c4c18283b1061a0c7414083c0861b47c43e0892712823efc1864313838a226a186c579226908ce43581e7018608cc1bd8884846703bc44d81e7018608cc44291f105a21f04645894081870e64061423383ca0c941138233065623f46778ced1cfe23aa17dc57b01450b461cd8dc485770e9446e428f8a3646ea120c1ad127907362908434836346642e341ad839a22142f085e7035a06c419b82410dde167489d4241839a06b444281b1066e090418e837b07761f047df81d7071d09060e5836883630c742ed85e70db60c3415d837b036224bc14883a705f506c61bd81b111d2419c604877f069a45920d8c37b052243dc1d38240835b176c2f383130db60734442828f12820f4c0d68c7d02461e5c0d890f711d506c619688e2835b22140e683131282176c2f386db0b3a006401182bb0afe12cc81287970246366c3c288371016194c0d681b104fa47cc1ad835d21be075c06841ad855a06b415982d087a715f41bd83bb0522353405187c104ea322c0d843c1865a0c9c46f428f874e0a3a189c31305010c261c98308808b0cd4022431386aa0e4c0eb8305244d0c260f482e31b920b820e6c885039a0f02140c1e9050107362f385e10dda25040e681e503d20c741968313061223aa0e6c37b10d60f4c3e091f1039a226a1e9c57d0efe3efc6cd8ee50fda048c36088eb066e0b9a1e0c885127223f47f787bf1f762044147438f90ce3ad442e436586fa25e438e430f8ea22692186c1810f2d0c261aa8280860315c417cc37d065a3c243f642dd8ae2468c169cff90acd06fe16981cf037d0a466ee83ba837f0a440df85db0bce0b741a186da85bb06fc19e830d0612) (ReplayFast.packedGroup 6 0x1d2410a84d10002067405984b3017201ce90f8533213e1b940394215833a00042688465042a16248c8421588ca347c05c847b02da085429689d114862e244a99105135d119628c819d0002134425985a107fa0ffc3a2851909a20ffc1fe84b3213e169c39d86a50b4e1cec2688d1f0172085423286530a5a27445c4877688cb14641fe84b3213e1bbc2ec879d0c9a067400086ab08fe121c45080d906aa0d8413f846509e6048c29689d10f6626ba3a4c66f0b120e6c39986d10d960ff412046a582da1ba407984870482109c1f386a51ba241b2370c52d1385134637080b909a213fc32b474786ae3162268c0b90b4e076c68f83f30172273c26889c7138a26b44a889c3091a3b0483344d1939e277c4ec895d136e26a44e9832d079e04ac1d284d08caf195c4ef47458b121cac2b4474180864022395c589088a111c1e983e709e11b862d380b903b5195e4ae89b721ee279a218c4310cad1b260cf8f8284f30d5413c46578e5602f401342c3868620520a3c3a70c71031e161919a8173272c05c80c71a1e276436481470a5a0fcc4e94147828e26dc19683770ade195c3d18973074e008a32bc4b30b221c4c0cd85a30ad211141fe83d2818f454c4ef89cb017207143d1897300a60e9c3ff87510c7226dc67a80c7130a0aac4d445018a52275205ccd0f01721d043a240b987321d142c585010ede04ec3718609036a02e435386e10d6e0fec8cd86568dc3162c1fd86e08e8b454c68781c50f4648642d587f71f7e0ac2370c39902720b6437047438a9e448a158c9cb13ce0ac44ef47418ede140489986e28e7f25bc4b482b112e101ce4e589e700e626da395c72b004d1cf62b8856d13b91cb625c851685174744145472ba0fe41aa390c04106051afe25c86be8e1b14a45fd410d8d1a3fda063c10d05b204e418180c70e170ffc013470582d23fc237dc34300fe46aa379c37722251a9e0b386a68dc306d432bc0b90cad1ac62b686b08dbf0ddc18246c98cde077a35cc56d0ade2a72358c56f17f51a9e0ae80268d33279c34189b6837f06fc76443ad875a4532340ce3f21c5007600e84028cff11141e94677887e1ad423445c998c208dc1d986510b9119d61548b588ccb14a45a94663890a009a32bc0c7004d19262968a9885d7055c17580108c8719d433183c08c67152454c462b995e06f2311c3810351185630491ae8c2714e41f284f28c2319dc36c460f8a76152223bc77f08ed18361c385308a971c54817434d8a960fba08ac11506990cae08a832a809b04540264011822a00422fdc1150e7917d608a87428be31b0c60345ef89aa25ea2bac29322ee405a1c1c5750d920e0a2f5cfff096e10ea265c3cd099517362b98a508b4b3f843fb45538b223c3a2a5c017097d14c677a8ff9078513fe33785a50e260674770858d217a10fc24d923d0d6a182481a80cb04820fd41f744d3883e0a8224bc77f0fee0f0a238c72d0cde369c3668463048218d435241358f7e1fd441683bb063e1c1c8d140cd8b2219e4770843f026a033489e84eb08e10f2e1c883c6879315f43be882d1f72202a1e3c7370682412a01ac34100690d463e2848d22ad0d3e05380a2822b21b40e3811486970fcc0004115822a22721a4c7ff0ea23fba0fbc531092e15220cbc08d0225045608a83490b32134c2b9819707960f244a18711071217ac2a587b90aa60d3c0918785106a1fdc28c81a91dca1c7c2d680a71a261b0441c8653091624a46838930822b04540fb853303ee045426983490ae60f1c1a7834b0b3216ac3fb877f034e048c3ff875106a212cc2c484f10daa23b4868860d12210f1e08a85f1069107de26983490ae60f1c1a581f7069d0f1e0fb84d3069215cc2cc85ab0fee1dfc0d381230c1a0d2426985730b561ffc3a887f70fba0f1c1e58911126217ec26588ed0d820e5c0f98fef11fd13f630483e883ef17d41a44115822a13f41a485ef122207dc49d44fd8692166408a84d30ae617bc1a78351237605342d587f50fca0f2c49d84ff09fa1b9449888ff0bf60ccc47641158692166426985730c1a183c484837b074e173408a852d1232218404783be8c1f18341a485990a4613fc2698573069e0d441a585670ffe1d4430745cb8a76172a307c91111fe434415d88ec8c1b0754436460b8d821c922fec0a7217917ae269819707960f242f545fb89a60f2c03845f986f6054c2cd81f48bef10fc45442b7856e0c8c60445e98a66161c2f445f58a5224c22f9c167019205c418140c98176032401345f187e614b448e4365864e0d922f7c5230a5224aa2f6c4ad0225051e259858b0bda1b54814814703823a4c27a43f9816610fc38a8001046e0fe41ef44d186ee1b1c26883ba8bdb164425986d5028e14c427845cd864e0cb447b82bb11c90d3e1e583c90332166488743498b9a24fa0fbc9310b2e0f1c1e5856d078607dc08a87f70df6483a08ac3cb079216ac08a87f506960d243f542d38ae20b4c3f6411587960f24011834f06a2443a01bc39d0b2200dc1818049022a0fc430381de899b017c53490c283ef0f2c27e8ffd029504960fb812488ab11543eb84cc8bd7366c2be90e089a31ef426845e9887e228425981a1033e0ffc2f3c3e7004e0f9427745e187da0b2a2edc7350b8d174e1f583e9002629a2048c583012101c636380708a930f6c2a486c1101e))) (q (q (ReplayFast.packedGroup 6 0xd84172872300c52036222882090130c9c2fc4807a3e20eec1d28a7a900712c428f807083c70cc456d4011802204ba0f0c1e103c61eda3fec52f0911174688d85d080ef0e2403b47eba40a40f435747e98a9a15448c647e78af649023edc4750a2519fe389867f20691f661ea81128faf3d3c7b8840f1c51147628e8db88fa7045c02642918d8a0cb414847d1874610c22aacfbf0aa91ca63468286840f081c6d1466787221624801872f0cce196c365872907a51f3e11a8eec8f9b097c3d547cb94ee0aa453e47c78d82468a3decfbf06fa468c38f80230d82194c18e82f48f731fc44df47b38d5a1aa4337873a821b03ec08647b187ae0ba23d7c63b0cf51a2e3458fbc8f5b1a343e447ab876241f23d3c37916b90dbe1b78a3c8f3703c485546b781e20432080c68d094a1ada00cc01902020c221acc35923511e66078868d094a46d435b4795894a118c3554773891a263a394c4630e511dc636b84f28eab0f14510464387aa190c13e4733945e1bd459b47298c6a1ab2342ca770dea27ca0efc68503bd11c625084708bf30ea42fc47218336417234cc39322fd184e09f86128297146c0a545f382ba17ca189c7150625186e1d387548b4700c44f044cd88421332022c3b100890a461bd829083eb0e9c0fa4061872601822b0c39b0cde1cca140c6cb0da20a0228ac3a5074e29f2277c031132112462b8837d004511261be837b149110c62b9837b0045077e34481de877b3f7c1f04375872e0f5c397436f8dea2d1218ac5730ade28620efc3d30d26077a140c46305010a3633782b90f060cd41b0825d05ea0c5437583d680231dc4008428b87461572114c31d078907e61468f0282e70f547eb40e78892039a03cc491060501ce01f872080c7312c1eb403180e60e340188063216e0eb41d7825907fe05cc7d6406380e600c4031838d04b201e2031c07300620ebc12c838d03f210c403980310b4e07e439b868d104a018c3b941f9801207e483c403180e608a4145836f06820504018428b80e60a2c1b783410142017c68b83f301290dbe1f9807303921e8c1148f1303a200042f48698851701cc114834506de3b8c145918102821a7420d436f868a14cc259816907e61584000866b0aca17a41ba428b80e63b8c14580930c7a1452145c073039208a400085e903a20d1489f828b07da0dbc8a88db520f20ef429981c909660e342d1436f80e60d141458229000217a489f83ed0a66186c1a285a10a6612cc28a836f0d46122476d83ff088e0f9c277469993ce26dc4ae80b921521ca223bc7f7078b3efc23b422980e60e343cc822906820f141b08ce90f2a01ca114c0730f3208a41c683ad0aa6277c4db895d056e2702114c07303921e8c11489df22a616ac3fb8fbf0d311e6603987370f2b07240e887a312ba1e4e4f389df0f230e24298423f8c9e3e32114c1d10c99089e1138f030452385a113c23f044d1e3e1c485990a610d1e1a3800288ef41bc23b4375871a09ec13e825b06e91df64b2906712891ade35686ab0bfe0fcc1fe863e87b3114c1ec454b8c760f0228ac34504a910c619d81690a961acc213877280c719ac72a806303a21dcc01a83af04b20e3407a834b06e61adc218859307e614cc1f3851509e510c61c6803504b20ebc21882188d67083c359477384b20e3413d41f98ca607e23b3c5ff04f91d961b3812120fd1d8e7198f288d7717647f546b38dd60c5a2d1c6b302e234e42d184f289cf139c12a46b38b42145c1ff86bb1af9186e2598093010e05d40bf8ee305160fb427784f30e8618a43ce45a3811245ba020c043008213ba2b0c5a10a2e0ff43748240864b0d9c12e83150dd20f020b5c16b06490dd60e890d286df1a5c12a423b84a2186c80a4239810a13c2111c0030472383c1118efa847308e4417422f86de0dd4117823b1d910dd61ba8ef282e7121c0b9443b87fe41fa113c2271c1510c62b0911906e50a2e31d824e83f710642068e1880e701cc4e5417b8a522f6a0b6c58902f503ce364843a81b305047e940b98a5a274a039c0730172169c079818f02da060c14580d903b5058e0c680a081e705b42d380b900e60a2c0ed8163086207ec1f983930002273c079895d13be279c3598d55066e20a409190208863169c05c816d03b613fc39d416382da169c05c807303b6058c16c87430ce207b41ff80cb086103ce7ce89df0d86279a06cc39301e6328406c416d8b4e02e40ed816d0b4601ca0b6c16d0a1202e42d3816d0a6e01cc0c7851903b6058c3e590a90eca15020b6c76309421d8c24580b90b4e076c03989cf0a8205b43b2c7ff0ea225747f789c08ec70fcc3b189cf21523de23b1c3f30b4e273c05c81db00e605b4050818b13a627644e08327091a3ca2034c069217d0a2e2c384b30516076a2d1c16d09660e4c0a08533213e18a4377879d17090a2e0ce85a3051612cc0a08533213e402c26f84e88eab0e8c54444c38a8a0f0a0b6c16d09861d523acc0a704f91d561c9875385720cdc17046118a5a2fa215ec529149903de1938a2c81e703cc07b839305b2130c01380cb190e0b8440282bd0cf218423a4c58d035d1d1629480228d4b3ad42948e1489a314a452744658ae215cc51d42158ae615b451a40b397b62e448338a3c80e70fcc05c85a703b6134405c82150e9200040ce80b3096601ca10ac6e109a2) (ReplayFast.packedGroup 6 0xe2c3ae855906a6148c29689e1134203644cf4353870e16640cc85710e2216ac3fb877f1f7e13940d4871f056a0ae4137899b07520d4a3aec1d11295172e2cc85cb163e14c41c481d11409172e2cc83870a62268a026c4cb062a29f42cc8b6f074e0df409a85311f7616c40de814d01b61d7428c85230a5a1e045bd81410f4e1ec402687bd0b96023c1fd831d077e28723dec52d06fa15c450b88cd16ca17b47ec89a487f72b2c04784af07f51ec60a083370b962dd2026c5710b320df429883a7026a3eec2d881bd16f601343d8855916362c640478327077d1ec650a8a05064e45723d3c4cb20651e0629685230a320df42cc83a7026a3eec2d8814d0f02073c2d18977244a267a3c0c59906fa14c40e789a28ebb0c541be8599074e04d47dd85b1037a14c42b881990e2216ac24887f7063a0c9c3bf8fbf1bda17b48d186c114420e5409c917b16d50fee1fd87d88bdb01543e981a6809b01342f68a1d09522dca026c05506fa28645b388d1134a053c3e0877f009917b6259814101b213a45b286c106c90c5618a81d513510c5618a8b830bda148c5bf45ed82da14a45bd431589961d7453e8315170500460198010862b17b43d3831507c61e023d3c56d0ade150c0e789e10856268c1f182bb16cd17b65b783a70b3216ac3ff87510f621e9c2f6866f16d6096c3de45ed8b3216ac3fb877f22c2036c1d389a914421ef45929241011a1bd405385ed16f11ec61d391bb072e073c09c89e102a61d4c5b5475d899629f45c1859916de0e9c3ae89a90f6201f43deca210e1e2b4a3d8c75d02da1e042cc85ab0ffe1d443d387f70efe45841d391bb00aa13e45928a2111b60b6c5bd47a79fde28823c0c5730ada286a3aec1cf13510b6e1c2811b0152069c01982da8e1f0cc42184187866e05a4375862d062d05ce0c382a302e51bfe1ed8c61222227ea372c3970e611af62ef904e858b1af416244cb838e132a34cc5231785132e265868f8392272a344c6e7138119e636189fc8bfb1dfc6cd812305cd132e0e384ca89ff14b421843e3872e13fa08ecacb026e047427443138d1210fc189846307be0f8c6ed45779f3e3cf437f8f90895312a42a444ff8daa39e2265c9a9136e15dc26580310bfa071427f866f13c2165c3268397074a19e41bd8023063a332233cc1c512b917f62fe86358a4627822fec16d13b5179e296852917d915ee01f90988aef07144f3864d074a132c2d185970ace148c28ec7bd0fed07363fb81cc89970ee46a4443386fa1e9a1b9c5870bcd06560fd819482df005c009816e869f0e7c1b941fb869e07ec3eb434f880e104c20a8e1c832b065471342319c6a3e2c1188f10864b2e747a442f5817e09f201ec03d0621097683f824980f61294219421185b20ffc1ea418786c20cdc0b482d91c060c94108907e80fb19bc3c1808d068601f417a40d78b121b2c2b040c58482118c3474019803207545f24019838e035c03a8019150e0ee406b8699155e30045dd857b04920c9c1a783088033071c06b801900eb031433c858d030d006660080190772092403a40198032035a03ac3b901ae2a8403a825c81af035c5ad428ba17a0ffc27140d7838e035c145866d2052302c0e78a550aee1c6c5f2913909962eec19385fd0145132e06b8397051619b48148c0b039e295438d8be51cf21b0415c83370996303c16c8169217a138c8c48634899744e455784ad0a3e12c426583311626147431ac2a91701132e2bb80a3083a029c3e0846d0fba132a145c1d5051508ce1cb82330f610bfe34682fe81af2d6c0ea80d685ab023c040900881af2f9416a828b01ae1b943368713095a1a3421f85e906ba3b5411b902a81af18d45c040c18182035c1f38cc28df703a48e64673857e04cc89842d583aa2e7c16a81cf14aa2eec15b8c0a85ab2e7c31a81cf05aa2f9216bc52b17890b5652a8c0b17020cb4363880305ae0b546078b13056a05a419e84da8c6b0aa45f2428b97ca0a2c600446b855a0aa456842eb89c60baa1f8c43f1e550f4e254853b101d0b5e363812b20ce1e0416b42fb87ca11aa175c46d08de0f9422180268253045c094832a85b7049c17541e3865a078a146c6730e91097633781c7150229ec1e9825b866e1e0c20d82a304b62082124c28b00ea1a64124866f074e2eec19382fa849309245cf8d6d181509261248b8080fb095c12e86cd00f90926252824902d22e7c14682da849313043378b9f181e0ae419b851f04921d7436986cd07e2090423186a90c6e18d45898bf50a7e0cc430ec3cf1e3901d61638075170e0a2c0e78c170cde295417dc75905f50b6e1558b1280eb0a2c34c807505b50f4e1558a6280eb0e9c0db8377073619bc19682fb100e029c3e087c304fe1dfc3a6825d20ce302c25285890ac21b041e986890d5218bc30e86350e1e41ec03a8bf485172d6c37d869917760c9c1458bba8df71f8c37d46e5855a2c4a28ec33705720ec42888203008a136c5fa8e030dca053428e8c0e8fc72d6c156879b16251bee6668b808d33073c52a42db838e2aba098c3430df604c434c420b84160b6a321c2d90df50b6e19e839b05721d7417086cd0262190a0d5c1ab0fc60b6a411c07b004d1bee12c86fa904304c409e8026838705340e146fb8df605ca40dc33d2169206612d918a901b20341e04815864e1572031c39706be)) (q (ReplayFast.packedGroup 6 0xaa0b0d20d0b561fdc3bf855a821b1c4c1cb810d0572058419b816510523cbc12f820f10420672086c10d06860e5c6718ce7040e0d9c0ce4449889227821b7c36f17a511262cb844913b113862b6814b09622072212c52916790f965a28fdb17b50a360a68424846f289c2e68b32834b15cc8e281a48293097c0748443016e0292041c4e3004e0f940a48083009504de271846c81f317542eb828c81eb10fc11b407981ea03e403c40f38b4210fc079411d8b0e12dc09b811d09ea138417346218f161fda308c20504a903962a78f68801f003c072429b8d160e54308829b05421a1c83b86d71d7509863e78e38835f1a8434d81af04c20a82308c367244601ba2f8c3970cda39e42c686d30d9a107c0c886a90c6e06ba2e6c3850ae6069a19ac33521690b9636b86cf083d01e603c8cb1051106761da819d0c820f5c1724565841e19f22adc25d05330a6408d89968a3b04dc013429f895a0e5c3368e790da61b3420f8191053e1aa431083d685f7054c79d42118b0e10fc07680eb09c60bec01340ef82e603bc0ea89e082e703bc10881d5099605cc0e880310a3a266224bc25d0ab21bd424b89dc8a3b25742ac89e682e700c40b981d11e1611a62cc84498ade26648a9895d0877471437a417383aa10ec01881d102e510ee0e881d51e1600c41fd87f70efe1a121fdc56f0f4645b42d5421181de075410880ef13b2034c0e8871b07f616643c943fb80620eee2cc825d92b609744ab42658a5a2d2212ec60d1291084607784cb0421092604088228423075455181d10422034c4f9838903ed084638d8ab083ef25bc3d1853081df03bc4f08353099607dc5568211039e30442e682ab161e0b0c2f8422994a2488451542118cea01f41558b0e83ef03bc5f04173956229dc2ac89f281df09941088353099607dc114825d0492168c2b783ab077614a429683fb01de05cc21d82ab161510ee19b82b90726050417040ef86f615bc2cc843b01de16b46ef87c107e626945d8443b87e62fda1fdc52d078b0fcc52243bb875616642d582ab077605cc58a80ef14050eee2cc85ab0ffe1d441d583bb14ae3fbc5de43bb8a3a16aa0b9c33705720e4c16c808d0aca06b40b94249a066092429683f305522d2a12ec2d9072e0eec12e85a2877735240b682490a520aa45aa4249855612942cc856f0b560aa43fb877f075647e406d8a13158a1f9c0468fc684530f140e78d4883ef09941088353075616640fb843b0492112423486a50b460eec7dd81bd0b62036c0a683fb0c2208a21ddc1410f7e0eec155831d0e1a106c04682570aca337c32f86370ab51c3609a8b028d4b13bc1a9446986a613bc38682298726487c22483ab0b3216ac01187f7149608a4601424985b211a412484ef85522d42234c2a909dd10ee0e789d88517275c29889d4842307dc108816d230609941a9828b08761a941f984690a5a2f22372c52d14611a960b68be6899b00c44a889c90ab2263221dc16d230613041d58bd1120228cc1b8852d07e62efa1b8c38906e108460fb835304ca0a2c10891dd0b3210ec15184698e220eac2cc819923f246ec2d587f70efe28f41c484691bda17b221dcbcb0f2228ca108c28b23ba2f4c26685a304222f9a17ac0a108e1084633782f507260b64108843b04fd13360bd85990b561fdc3bf836e878b073c2d1437d931a18344e3428b839e272a132c4cb06a6133435287a70dca0a2c132852d07e62a6a077c39306fa1fdc3ff80ef078909961c9837d074a27cc18a872105560eec18e83c50fee1504246826505862a6a390c7c10f8a377c8ab46e583ee132c551431588620c7418a46a58d4a2ac2124c66f05ea084440c8249004d1a963c0839705b20a2c12ec66f04220bd412e827e899b132c54b44699d6a20cc3ef86c3071215bc35285311bae3d9a1f8c77f1f7e0a64418880a83ef11a40fb83530e42278425683f1039e133460885cd0a32294c2a485f18a5a2fc22e6c3ab0b321244154831d14a60c545ac44cd93c213342e68c5d0b3216ac3fb8fbf0be2468a266c935180a294416d801f16ad0fc64f086e50cda0f8c05084cd07e11c862348be089cf139c356446983ee0d4c3de805b08d2034c39087d307e6179a3e9d20d0b3216ac15487f714262d748d08b548f8714a45aa47bd83ee034c02d859908d21ef41e18bda8f7b1fdc7df8be717b63ad451e446985b20e542c78139036a0ffc064405b887e126c2d08713072e1b94336858d217a48f473c80a10d92011c366846900b6026c01347b18a5a2f1a0fbc4cb06a607dc4f08a910552007c53a41f783ee1c8600f85a283ef07dc145c2a914ed07de1458a950f4e27c43d881f70e411ec61c48a8f236e14c23d3c1cf0f0300c48f0428b952e0b64145803112c517362b885cc8ebb15c42b68aa6838720b441a8fbb0e9e06ec0e18d9a8eab02340a691da8e4300042f443718b3246ec8fc85ab0eaa1fda151c3f31781082e04680670546082a069c3f906e217a204fc04701a6027c39047558efe17b22e5c59902520f0a23bc52d20b10b6e1d385730b3214a41e19161086246ec3fb8055064e1dfc16d4353809a2d8218ac39308ee0c7a094c573074e16643fa87f71f761dfc2d881bd1f6e04a4920404d809a075418a804d06820e2c2b883530b46159c3fb81d10ea90d4e2658315009a261c53e85cb0682) (q (ReplayFast.packedGroup 6 0xc740a6877f1e6a1bd4091832704660b6c27c826d04df0ae41d881f31fe21594188426d93820a7c5da423391620cd447d417b838605ec1e58bda82f7070c1e5817b0ae60f2c2cc83970b56272c3fb877f02363cd41b7826d014e048c33680f9095a163473c80db08da17c423786c10d9a47e41e68441083e0ea42708233175a2f84375870484db272c14f836e83ef0f1452941b7876206da0e1c00f038629dc0e18a1303862d543c781f6841f1c1c38e4129874e0e243888599033216ac8b091bb0fee1dfc6f681290bd907de5ae81c3801e083c4f9820f03864834007826d0ab207dc1378aa3063e165421f918c83ef09b41c2820f001e07da136c20f001e2ac2107c1c3241a0a2414682a303aa0e1c2cc820f0a6228d2107c5990b561fdc7df83870e3e057c38887f51f7606641d39161092216c4156826d01b6053433c87b7066a0bbc10742a38b320a2412e428d8b3216ac3ff87510fea3eec4ad81d514760de48b085b1055a036c0a68a01066a26945164289838648342cc85ab0fee3efc3bf838505123ee438f4289a41a070c4f382890b3216ac1c287f51f7645842d882ad01b605341458bbd066a2c52145c30f0ffd0a260ea8be684df1fdc7df83870e3e1dfc7dc41c38386003c27d41c38386166415e83870a62293a0e1c1c30a5230320e1c38504de0a8c0bd85e7074e166428c808f077e0c740e187071dc909be0ea9152836f080c701414f90420b8203cc5990b561fdc0cc8711071214c46f68370808b0ae4022828d09b500b62948a0e804b00b40128713072e022c0a7813903160b841af83671a6601cc03c414f804a0e5c00783c72065036621a814b141d022e15c833705110096012808b01b20744370852307e6278206cc08b04de278406c852d07e6274206cc14f02820094045826f13c20a2c1c5834105c20dac17386c1001e06dc06c85990c9a057c41a87e10b5a0a662f483f321510a2e37084cd1fa6271206cc971128a1564296896d01b225aa137c523011509962458786836f022c291852d13c20fcc4c741558ae215cc508414fa2a6022a093c52904c9022e012802d001e022c09c81d1139225a44c685710b3216ac0c587f70aaa0b9a045c025001e0b1c326808b0982050409385990b561fdc3bf815507160d0417082b9036e21944cb895b137e0a642e683a9015202b48dd91f9029e04546e941b7858e05041c5834105c20ae432685990b561fdc7df84c105f619344a4898b108a0ea41b841558c9a16642d587f71f7e130416389511392214c77283710d820ea42fe83371371049e0a0864d12e225144b089690ab20e2c1a0896d05c20dac07987f7086a0df2079cfbf0bfa1b04079408b8c9a00940078285075e0e2c1a081550b3209742d587f70ffe1dfc14c808b10ca265c4ee85cd015a049c09182e1057226fc1d491bb065647e2045c59904ba19343bf8299014e3efc0cc8711071213946cd880b056a0ae40918653036e0ed424b826f05161eec23683a90916022a1daceb513250ebe058859912d10df62f489e085f7081c0af42e5801e29da144c19d05c1083e3618a2882ab00b4007895f07160d041d7817f05c20d9c15c8d3322061372079cee502be27aa012c02d05ca04e40aa80f3004905560c582e70dae0704144803f087100960aa82e502720e54016820f004a06340c583b90b4e0cc439d8f3c841f083c8b0831d01b60b841af8367057234ca172c3b90547003c81942078d820b9a0aac3b902a9043687f81f481f70fec551402d81f60d04016810d02da081c1518207005a04340b680f381e64102152c529161509862948bb8840f03ec1a082071395089e02d91dc840f003c07d8337040e0c7430d8e610b32009401183791589081e07d834102ab003c4af410d81f60d04007802d02ee063c19b831d13c21bc4103852312be04340aa82fb1759081e05087ee83ff0ea40a9842b0a8646ea0aac155074e165c0a991bb03ea15b41bc899282ab0ab44c5410d821a2b840ff8af0821b165c01283a72376008c0a9810c805b03ec1a085a7001e076c2ee8181031e00b40e0858b02aa148c4f084b307e60fe46c8415581f60d042d3873b130a063c130402d81f60d044c2800f066e0c74103802d07e62f04079c2ad22d100b600780fb063a0b1c1a08337040e13e42d3873b03b6068c0c08177031e36cc71c8e9f1d66014408b802d025a1db487c81550b42089c2b58bf9190203cc80c4227841e272a103c9e10a46081c2b8856d1819083e2cc83a722be008a103c59712be16ac3fa87f71f763efc4088207174e2eac7ed8b32840f0e9c24889be821b0de455b40fb821a169c00780fb040e04e46d581da840f04342d3800f01f6081c050904b03b60c0c32282890da61b341af8367083e4932103c0fb221906de30a82e6821b04342d3873b036e26148818226836f06dc086c5a7001e03ec08641b78572169c00780fb1ff6076a0cec2b902ca0564410408b811626f20b0cd5d0c7d05660d087cc821b028482540fb872a407a058c37d1391003e0e3800e809727dc19389f8801f0714632816108c232ec06a848502b202c46718175009618241a1902102f232b407d821d021a07241da81b7050a003c36784d282c332ec6718c4305ce32b46218ce301f60ed422482e52042440c152400f93c2165c2d3873b0c6a05847458e39001e) (ReplayFast.packedGroup 6 0x3ec513819d075214cc0b6819308ca28ec0a681bb23761e243728fbf1fa61fc451940fb805a00940ea81cf068602340a180370b3215cc07d81b5037215640db85ad0b56122c28c86990a922e9402d8bcc836f0e140ea84c1058e1fd43fb8fbb0efe06a40d380ad015206dc0c841b997be016c5d541b5811a0d0c3f790290d3a095a07dc02d004a07540e78343011a050c01b8599028214cc0b68193029a03ec0da81b787522eb20dac1bb1f760f2207dc5730b322eac1d481bb23761e243d8877f1fa61bd45e840378b320b1c0a08b33141203ec1d485730a6605b40c98b43029a01e40dd87870a5a1e246ef803682f702940bd409782aa43fc1d38599058e050426081b505ce1b040db871d014a025c41641b78ace2d5a0dac15521fe1fd43fb87ff1f761dfc3a885b1036a48c41988ac2836b0e9c2cc8157026906be2a4856717990676513805b146d06460de81bb00aa045c097876d0bf623bc0a9890482f715c41d385990792025e0ab8096814b05043bf87850f8220dc91891a3063a081a037c2d90a66050415c8337076205940b487050d660b9c0c986e90dae042c040810500de0f0401382a10c9602920b1c1bb02af3eec3888199037a07842f6414386860ae410184bd02ca452c01380e904be108a07dcb3300b62cfa031ca111fde2cd201bcb391fa62cea012c037005a0504012815700c6058c4f080fb0ace15c429181ff137d03ee07d83a702ae058c4f0802d028200940318343006e16643fa87f71f763efc40881bd01b61bc46fa829b06be1d7c36091a3137d03ee0ab816313c200b40a0802500c6074401b80fb0286150c2b88bab0c6a10aa0b1c02d02ae07040a080250b160d0c29984b3036a0fcc6c84157801e169c22e80371ad2055c4f080fb0acd055e01b8d6901f616642d6802d06960a6207dc999004a16643fa87f71f763efc0ab89e1102203ec4dc80371156058a07dc34301f5058e01b802d0716279c0af81598d821c944e04157933200dc455802d096614cc3fb8fbf006e05044f387f102be1b0427489d88287159c4f040fb85720ec410184bd02ca0c448a58027029a097c85181b88117016c59a4063872a0d0c886405b8a4607fa01bc02d0daa00941a18cde805b00b40e7800f006e016c031916d01161d743d185aa81170ee43fb8fbf0e7d018e01b802d001e073c012806303221ae2031c02d0e26073c01280fb011627842cb800f006e2a9402d85ab0ffe1d44544806314ed03ee1a18395057212f40ac81650286009a045c02d039e009402d8037001e06dc07d808b12cd03ee16c834302720c0c1ca81b50e6217c4064818d0d461842045ca7700c61f143f080fa80c70de44d2405b806e00b400781d1152d00de01681cf006d01165d683a902a60a3c5ed4037805a00dc4f08025008a15c42b686b11902064429181ff176e12f43944045806e00b44f08025008a016c1a18139072a44344e0405b874e054c31a91ba808b00b401281d1006e27842cc91d30b561fd47dd87e510220d0c5d6804517b500de01b856d13bd00de0e1802500b600dc1d38599005a16ac8b091bb01b6018c3fb8fbf004a06dc1bc868d19320a2c3dc89ba80c705341a1813900c500de0128037005a0a340e8808b005a07442d3873b0f5a2f02045c5990b561fdc7df807387ca2f9a01bc02d004a07440ce822703a22eb40e8834305b204e4039851917820a7c31e8093006e064c21e814d04c901ce1d48343027246ec8fc814d01b6018e34582a50b221a341ae80a100c601cc0d7848080b7016c0ab859902f5016e016802500b62784137808b02c615b42b78b4d0323126c2f84163874e45848dd80db029a054c19a8b3680b7058c2b6856f00b62d320b1c02d0f86055c0ce802522c2036c34582a5166e058c33685f10e921a6c0c8416396a200b401287c302ae458406d868b054a058c15142a58b22463c32d8374854700b409c80370f86055c1d391bb029a00941a1819301262d545a583270c390a360e89202836b0b6409c83951902163c0da80bb01921a9c146429f860617cc064828d80fe064a0e1c02d039e454a0bdcb5516ba10cc2984157805a022e0e88b44805b003c0458a770116055c01681c3050a0f2c0bd842484df148c332417b96aa23242e541578116070c50980f98b3215cc2d587ff0ea21fdc3bf87f51f760f2c1cb80f9168a16c47db841d06920534091831d04de2cda07cc5990ae616ac3fb877f0fea3eec1e584f9168a45842d88fb724820d2402a8117006602640ab8775119217d2045c17b0116003c4f9408b801e05ec0e182330116003c119819d22da0a241cb866d01f239e425686cd083e0644354861f07ad022e007808b051206761cb83370e260672144c61b15122054551408b801e0e5c389805b020e022c144419d833a4432144c3cb0c3610c452e85f1095a25ca119c3cb152d05ee0bd84d102f6293c0bd8233074e0de42cc81c30ada014c8b0802323761fdc15680db029a1dfc4ae829f063a280c5258327216a1cca119c1c3079628f20bdc38502f608cc0e1828904c30e9c2f389df011e0efc1988327054a144413042898ae616642d591610fee036c3bf86f513be0a7c5fd426d8ae616642d591610fea1fdc06d8fbb0efe1bd4136881117fd08ce0bd81c30a520e9c1c285730b320e5c2d59161004646ec3fb82ad01b6))))) (q (q (q (ReplayFast.packedGroup 6 0x130403182a9147a043c0ab8f350236242c008406387560b1c509810f02ae069c0d488c50021012e163800f01de148c0e8804b03aa1932025c1d5058e003c077804d075646ec0a6838b004a074401984c109f2012c392833304363b72025c3ab2376054c4df804b109e0dc2019c2c7001e03bc03185230065018e163802500e6073c03182bb001e013407784f90ae60674154805b140d00ce163802500e6073c03182bb001e01341d584c101de165c27c91f90b5646ec06e87f50fee054c7dd877f00660aa45138237023602b40c84033804a01cc0e782bb0066281a039c02500c60b1c00780ef009a01cc154805b057626e2039c025058e003c077805b0576262a031cf0b004b0b1c007802500e6073c031804d00ee0aa451e4077804a01cc0e78a1280e70b1c007804d00c60cfc4cc406383aa018a037d1bb02a628ba031c02500ab07444ae404b875646ec0a9894e804b0b1c00784cb004a013402582a900aa2a5a025c2c7006f003c2658a76804b0094163800f01de13e4026803700960aa40ea91d2809700dc163800f009a012c012857301de10d43fb8fbf05520754039404b858e003c02680ef09f200dc02580550552474a02ac1d50049012e01b82c7001e01340128573034603bc21a87f70efe046c15480a703aa42f41b74037858e003c02683ab004a15cc0d180ef09f209bc06c91f90fee036c3bf81d5168a490425282ab014e044c046842880670b1c00780ef009a0eac2b991bb02a62cda012c025058e003c2658972804b00942b982c7001e03bc2cb84f9009a00cc15c8337006e18d421a87f70efe3cd4154812304c602c201bc1a309f209bc06c87f7132646844cb4033875615cc27c8635086a46ec3fb81531f7e26fc75a89bc805b148c03c4025858e003c2658973001e35240d1871b08d22762007c025001e00dc0e789f3005a00dc031806f02860cdc01980550ae6073c0258025001e01dc2ac8081020e12b407987f70ace16ac28c852d0c6502061568a6080ef0ab4532406380660154025802d006e00940a0800f00c62a241bd857307463fbc193855d0f821f140518fbf0fc2029c2b38aab153e041c25686ff0c9216aa031c02d096614cc02a804b0ae600dc012800f15123fbc3e08ab10fd201da02ac00f004a012c01682bb02da01541f1828880ab29d455c8a6d0a46165c3e8404b804a00b4007803703aa073c53789f10ae608cc54a8559151a012c548856707e21fda025c587152a15cc0a08533096646dc7e9807708ee2a2a01bc025001e25ca019c2e5004b009401b803300aa012c0a181cf055a280a025c02d004a073c01980630116020c040803700aa0e9c0ea8141009614642968523145628fc11486530766025a045c025005a073c01b803300aa018c040808b03aa0504025852d014a3f4c52240a5806e0e9c02a8025039e00cc03180810116025c15689f6812f0c9c3bb86551495012e1d3859909220ab4025408b855a2802040c02d004a073c0198063006e0154040808306f20e9c2cc81351f7616c40a6811d0a3212441938a2e810728b402d8a5081030de41d381cf0b3214cc08e814d0b6207d47dd813501ed018e01b805506f200b42cc8141072e1b543f790290d260e9c173831d23e2477c17487bf06be3eec3154055804a073c5098033806e0b1c0168025039e13041bd808300660aec0bd80250066050c01682bb010600dc1568b148067020c031803706f60094163802d039e1304019805502f6130416380e901021efc0558aca80ab00b4012803700c6020c1bd83a702821b5481483e302ca09b2019c37b0ae60e9c0cc84c1058e06d40198711079207847dd83710b6214643aa4033858e02342b98599028213040198519023a05342d887891f761dfc3fa92410dea16b4053848b00aa42042b388a680ab2ecc4048bfc806715cc1d385990b5645848dd87f701b601543bf8fb724821bd408b8033014e02a409781130eda12b449185fa8107018c01b802d004a073c04182bb066e050c04b408380c600dc1bd8573074e0b1c0168025039e1664260808b01f2025c041831d246204343df80a502ad03e601b837b074e009401681410daa40a41f180f902cb146417384f3063a0b541df408b80c600dc1bd8573074e00942cc802d09820a14163808d036a0efc041812902c6083a041c08b16ad018e01b837b004a0b1c01681cf09820b640b6806f00c6020c0bd80818ae60e9c2cc80e90f7e1f043e28fbb0efe1f842d881bd1f6e490437a85ad01b6015408b80a7015a02a4245812f02261db4040807b0bf6009c0a4892281d30ab47f78aec810705b416c853306f615cc1d38599011a04741df814d02ce16c43c48fbb0efe1fd41e492410dea16b4053848b022603a404183271765018e012802d0a6600dc2cc81cf074e05b403185b1029a1adc08ec08d23b5018e1bd8fbb0f7e04d40314037805a00940e781d5006e0ae415d833702ca01bc23281af141228ec51b83870ace1fdc7df87f10e3a1c7c51986c10ca6161c256811d05d506be0168025039e075401b82bb08ca01bc2cc81b7037215640dd85ad0b56122c28c81af0d3106ee01282b9066e0ec43fb835909c906e60ea82bb17cd06de01281d5168900de01b86b70049058e41688351f761d3c0b140fb8efe055a01bc02d004a073c0ea859902820d0c0468143006e) (ReplayFast.packedGroup 6 0xde41d383f300c5027e2b7848d079e149c04f87f70b52151c2a28454813f1f543ee81f0804302dc0298021009a003c04f80c10b3200cc05d86e30ede42540648301136103261bc8b95065a44540fa4025874e166401240c1839e25b204fc0b700a600843898033017604ec3b7809f060502ee01980c100a61ac400789b10a0202ea060c053009a00cc4b640b98b2e02e205dc3a70b320de418240b780a6003c01989e1010602dc4ec856f0acd02e629183048167126c2f540538066272c05280330042003c029819b01720fe41d380bb016620da05dc719056102e62cc89e1016e148c18f40538042066c02983f9014a0e9c019800f01723eec0528599074e06f406d803313c216c40a688110042014c09d89e713820c0c04b80bb019235240a2839d03ce083406081df1cf219f47f240c1873a463c330849e80a70294019800f016e277c2cc915300a502ce3a880b2816f1ffc3a880b681731efc05940b7874e02ce31c89b681573a940a540a58066020e026897280d70c4c2f581fc8067073c010c0a50ae6008403580328043013481980a50ae601ac01080db01e202dc2cc80b301a602ac05681bd23f21e2404183f117bd02ce00780b2816f01ac0268a9681672e44058c03717b502ae38985e901b603c405580ad0d3247e2056c3ab16dd02ae24e80eb01da08441f383db0a7612dc80540a989363902052ca3d00d701342d381db004201ac2cc80db074e06f47dd87bf01e2029431c808a814b0e9c154863906a5028e0268a7680d701ac0788020812f056c3394021809a169c01081da80e70a444ee406381720c12012c32d0e8900860108025147a15cc019c04d236e0dbc5e9877f0fee16b42d5848d17920fcc2918be0804b013401091b7006612b403980d3168a018c307802517cd018e2b986990b561fdc3bf811b014e42f45f38bc900c62f82039c0211479009625683db07ea161c33685af07a500860108073009a145404b83f3020e029401280b1164a0d4c0268515014502962778b78812f00840268515012e166401280ad0552022c0558b4a812f0084035c04d0f95008603980330b4e01ac047853b095e044c34683f307ea3ffc76d80c1002a008437d828706be1adc31e87c91daa1cec3788723077901ae03980330b4e129417f868d1ffe3b6c31685cf00d614cc3d484470e56030439d8197020101ce0198097014a02a405985f701ea0fd405b83df096a01ca059c04d0a2a02b40698599016319d40588523065a10c2058c00f05522cc2056c599009a14541a98b7501570cb427f40a9812e0092052c04d0f96025e019814920320bfc036855700e6173a041c51917ce12a42908bc880e3068403840818a5a2912039c53b1f9e0fdc1f3403380662f6c29480330102166410a8073001e16ac3fb877f1f7e020c5c68a35167a0e043118097014e12b40cb8af103d63ee438f8ee90cda2f62041c0330102166410a85ab0fee1dfc51e9067001e00cc5c84081809a003c05589f0806701cc04080830066022c1bd8573074e16641968023077e023c093408b801e2cc2019c0830066022a051c32d0ab900ce051803700660dec13040a386f615cc1d38599033210c42d587f50fee1dfc0d381a905920b341358cff0f6d022e041800f1732003c294837b0ae60e9c2cc8431237616ac156831d029a1fdc3bf81a70246064c0468ade8107293c2cc83c3010601de1d3807681030134051808080e70134007851900e6291c04580a9015616642d587f70efe0292055ca7f006e2a3a054c08b00e61464523804d13e216642d587f70efe003c05940a5812e2cf48338b26812f1bd42e68bcb02562e2a045c073148e146404b8599074e16ac3ff87510c721294045409780e601340408a470a32013404b80370a162a742d587ff0f0a1bd453940778ffe1d4431c40738a3201340078073042a46dc2d587f70efe02ca039c0730916146404580a30b3201dc28c80730916022c05180a50ada293a052c3a70b321b7a051c04d012e00dc5544097809a27ca045c519009a02042cc80830ae6022a03bc5730b561fdc3bf8076811716ac3fb877f012d01ce28c800f0a821fdc3bf80a300e602ca03bc08b0c4501ce28c85410ffe1d440a385190a821ffc3a886f30fee013403b807313d627bc1548179103627b2051c519001e15043fb877f095a028c10a8a23164e022c08d40a38a3215043fb877f010615cc04bd2410117029c0c681128107003c5124081801e2a0a03bc77f20ce2aa2039c9eb055a27a2038c5870ad2110c1b9404d838a071c4cc81c7009a01c400789d9136e07244e586f505521dfc4d487c118ca1bcc4e04071838e2572026c1c7009a2662031c3f1039901360e481c713960aa465d89a8809714ec2e44037a0ce1dfc3fb8529098601c2019c2a916f5009650982a9144100460238ca4801f00cc1638011001e132c026802505522a5a019c2c7002200da012c2c7001e132c00881d512e50046163800f01de148c0258033058e003c02680110ae200940e7899705522722012c011009600cc163800f009a119415481548023012c01982c7001e01341d5802501de165c2d591bb0fee054c7df8011072a073c03182a9139226e4305815e80c7262c4c689970f8e1c92008c2c7001e03bc2cb85ab0fee1dfc02683ab237605443fa91f901be03740258033004a)) (q (ReplayFast.packedGroup 6 0x5448fc81a313be27644e588691352022c04f807501ba0f4408a876d025902a64d180a11295028e16989b68143146c060409f829612c428d8118811f3c640104081819a0082018c031004101f62d18020805b15c40164079815219da037c2b7138d01b6078806c80bb0d5c0f740238b9e0bfa00fc1d50042008c00f85a700dd01561d280b8806f0e042b980b88047075401b802300c6017402a807d00f2014c5c840798ae6148c03c8be680fb007c01b805d00aa018c047802306720cc403e8053010101f62b9852300f22e841618b1480ab017401b80630046007c047805517ce0fcc1698be080bb00dc031801f0042023c1cd866f00ba0bd45c88353006e007c257807d01030fcc5cd407d804615cc01085230ace47e48dd87f70ffe036c0a6877f0ea202ba02ec03700c6008c00f84af0042023c02a80b10cde162406b85610da209042318dae80ab0cb419c403783aa0174011802100aa071c1a98a971506014c2918ab10b2e00da02ec1d50042007c0478055038e0bd45414055803e071c54b81c700460e042b9851501720fcc556404581f61f0201bc3a50629007e0ea801f004200dc0e38285004615cc0228bc915362fdc1bd83a70b320c042988b930252058c1c98cf90e0e1742022c02105a200de0ea801f004615cc01b81c717922a6c5fb8515060201e40518b92806f007c0118021038e2f2454d85150b32129401b8b9300a601f4291870f15fd00de2cc837b0ae600dc19680b917da45ac5f8858901b60a042b0401f8042008c2d381c7094a007c12c868d05fe03c48d481d50f663ffc1af8355076201742e783ff02260f54053815d0f420b440908653024604cc1418ab10b32179c0d2401f83aa007c0228021094a071c01185730a5a01542cc806323f201e42d580db17ce1fdc1bd84310efe06a419880a7032e2c5202aca83013e165c029401f808a008400f81c7004615cc29680a10b3216ac3fb87ff1f7e1d447ee807517cd01160568353004219bc1cd801f094a071c01185730b4e14b4040859900c646ec8fc85ab029a036c3fb87ff0efe1d440578bd31722123402a807d20522bd4022853f0b9e0cdc3b140af86f647c415592411fde0c74053827f032e044c1b3836115de01ec01e408181020082056c0210cde007c0e380230ae6008429680a10b3216ac3fb877f0eb2188a050c52d152e2a8c1a88074813f2a5c5588a830a2a0c52040ca9715060aac03e8a6680eb145431c4023839e008a037c4a50d1a03c480683b10d6e18f43d9402383aa28f4010806f00ea0e9c2cc8023011e10140108081144a0b0c0508a0308e20cc452b84910a4607da040c075074e008c2028377017207da03ac1c713e5008e010802300df15bc2b88a4b00ea295a011c021038e27cc011806f04b20bfc8d483b10b9e1adc3218a2480df00840e389f300460e9c1a98081144a014c02d806f013e0cdc15c8a57191a0b72011c3a70b320ddc19680810045028e291805280c30cdc030409f945e0aac1058a0280e301c41b9408b8a361382041c51903f5018e1d380ac80ab13e40b94053858e03ba026c11f0589012e05a88188067010c2108fc509ae017c200860912f60fb2010c02100c62662010c04d0042018c02a89e70ab22762010c063010601541c28573013e00cc01081d1001e1c6c02586690116048c0648052811714ec4098fcf096a1b6a02ac02100c60152026c0330042027c39b84a10ccd00ce03189d30106028c031800f006616642b989b70a5a1d2c7ee403380c600cc05d89e68067018c4f380830b32028c2b980630042027c026800f07221cdc38d85890e5e1b042968033011616ac4bf80af0ff1028e031802103a2254c051857100c6020c2cc8021013e074400780b70fee3efc3f68a24816f16b42d5848d0a4202dc4aa40a380c600840e88953004207440518a57017700841a2809f07221cdc2c4872f20061b2c1f086370c5a093a051c02100c607444ad806300421cdc00781d1129a251c29680a30175036673680028193034c31a408380c6020a05bc0d313c102be3a680ae813f027c5aa802103a2018c05b809f0a5203240078988819316642b685ab0fee1dfc833894881830e0406440b780420744026809f001e29ac01b89ea815f0cbc318409f80c6277c01081d1013e003c031804d016e02bc34188350e9e03042cc906704b9030634188350e9e1df2057c9650b3202ba05bc9b5006e256a057c60d1369027e01081d1013e018c05b837f0a520362051c18f0145027e031809f016e008438d80d50e6e01344a280af22da39d40d5853713c102de010871b009a003c29480b68147028c4a3409f80420744294809f00c6013400780c1070a037c2cc80c90a6226d206fc03712c9030602683bb1289027e031804d001e027c2b6895312d626bc1c280c0813f018c010871b009a003c05b837f013e03664ae80c98ada03060958052817707ac1978ed2813f2514057896d0256027a05bc08b1299028e0f58eec8117259401989b080ef01dc13a8a5880ef386c774406383aa0082029c5990c4216aa019c5990ade10ea010c0210066272a022c04517c10086029803300c61664010856f011602dc4f08077014502de1bb80a58ade0e9c05c408b8042022a029c02100a62d42051c5ad07e61dca031c0a3004302942cc80210ade02dc019800f136e) (ReplayFast.packedGroup 6 0x42fc0ae807082e70ffc24180e701f90206040843d016d05b62288ca681c303842c1802082cf073c01041658d861b145cc41638cd20f7c054912e82bf03cc72e844d1cbd056e1e780b68193167439a8535085d02de05b89d280f33e5c255866d0c321cd41d085830b3e01e2061c499019237cc061847c816f075c05b415982b63ea40ac8fb282b7056c37b87031f3d056e7d586f91f21056637e8f9c80230fa41f78011085d055e2a7881682ab16740d8415388a6114474c404d809a0d3a0a8c3ed0c4e0faa0a7c1d5004105368338fe90705052e39a8e52816b05a437482c1218202d2052c0a5021d038e0c680e2828f129c04990c8817302e40a2c019004104de08681da81db176481640e18b06006206dc1bf043e038202dc581087e016a06bc0ed01ee036c2ac80d68263187c8d9412fa07a4912095c11f0bc1049630b876a82430e4c1cd86bc823f0b2c0248796823b15fc45041198c6e152a08ac73b0272461a086c1cb01f3071c01040e9820203a408f82b7023501f639d807c81eb40fc47983ea81e73c7c796844f1cc503c628391c281bf0cdc45c40cda40a09f2064c4990b021a0414940c38ca240e205fc58121c502ee006836d06b600243298874814b043407d855901d101861ef81368097180c30386ae8047075402980190172071c0528023039e051405183930096018401680bb023a0ae415580dd011a019c104814e81773fbc64e87c080c305141c9802301e204c42e8812f01860182053c7610eb647ea011c1d50046073c0538037066e0c740e38343017602fc06482ab0241032606682ab0191033606682ab025503362fc82ab019902fe0608115023e04640a986e7024a1ed43c688108047029c00c82590d1a0bfc8d4802303aa1cec1d887c9220502ee07c80db01ea03cc40480ee814f05dc0c78181031607540e781c7063a006405380bb0ca619ac1f983fd0c7e0cf402981330146353405c40bb84fa02fc1ff814707a9029e25283f30032029c39d86ae814f129400c86530296029c749808101760a0c06f414b894a044c24387b2829311d42b441478976466c3b282fc828b073c0ea8036828710dc82f413b84ee0f62007c00f08d5006600780188273003c5ce4135801e2e1a099c00f150d04be0078c6c825b003c591412b801e29ea094c00f0929049e00784928243003c5b4411f801e2ea208ec00f1775046e0078bd68233003c5ee4115801e2a4a087c00f17c504360078bce820f003c5cb4101801e2e3a07dc00f168103e60078b0c81ef003c56040f5801e298a079c00f15d503be0078af281db003c58840e9801e28e206fc00f148103760078b1281b7003c4ff40d7801e2c02066c00f143d03260078b7c8183003c5b640bb801e2fca05cc00f182502de0078bf4816b1b7435f40b18cd609f2057c09b01fe434a056c6ad0d5611143d740078036111c00340aba07e01242ba40a98e2a1c5c1e040a5801e2aba051c00f14a90286116827304ea393a01bc03700a5027e0078a87052100de0eb81c7001e006401b8a55001e44e41488c12808b45c41d3857d06f610740fa80450f7d023e047823f0c9e3cfc3808fa6811f1b043fd864f1f1e1c1c7a0408b801e0b5c5eb408388be459a040c195010602043eb840b1eb1020620b8d7080fb003c36e832480eb003c0f18b8f065e2bca031c06316121b1456c40638d861b1c56e405b8b3e15a202ac00f16b5014e0078be4806f003c5cf4035801e410a016c00f170100960e98021801e279200fc7351e89003e0168021001e347c010801f001e00b401a805a8043007c4db80210a4600da010c01f00c6014c0128037086a1fd47dd802100fa01d45de881100a901f60128037086a1ffc3a882d317ce1bcc5de4025806e165c0128a2f14ae15c42d587f50ffe3eec3a888110de63fd203ac02d0b460e342d2843480a7014c0168063004200dc1c68075086a1fdc7f089e680eb00dc01282d314ad018e031802d004215cc01b84350fee1dfc31180a70611018e012895c80b70094819405583922ac2029c025005a169c6544031887e40da012c01f00a600940e8802d0042071412c8399006e066c4db89e71396015409c82dd06d630ba012c1d10062009202ac02d136e25cc3d5805b1381014e0168021073a3712018c03113c2272c0e2808f06ee27640528972804b277c4e581c50ada0ddc0128972805b007c01689a8806f007c03e402d80a600b426582c7004201541d283b9003e00dc2d14055803e1a3c0164053838a00b600f89730042168c02a802d06a60b4c4d3402d80a601544f380210b460eac4ae82d30059014e03e802103a2014c02a839913ce272c05182dd00b6056202ac9a90042015402985a31e2635b41d5803792ba272c01b89b680ab014c02a8021011e07442d1806306a62de45b7856f06ee02e202ac0530042023c0e885a31ada27644e589b70ade0ddc02a405380ea020432b89a912ba279c1638053075600b2040c0750062278439e89df1352279c01080ab0296146c1d58399136e1fdc8dd81391f7e054c4e081d103e61f1c4e540758b4e01d438d81db010201d601085a300ea022c05483528117291c1d580210cde0e6c2d189df12ba146c05091bb136e054c4e0825b130a0aac4e58737075901d62c880210aa6158436085990d6200c462e85ab0ffe1d444f080632376))) (q (q (ReplayFast.packedGroup 6 0x4dc03e9095122a0cf418380a306d2018a018c00d001e14d42d085bf000201440278135010200c42b4920508fe1aa2027c00f0a6a16840b480510a2e00042df807b0026003403a86970d3a1cd405d818500620864097804f20e60cdc7d891fc809f00b47448e371f2a3bac027808a80a301ec0098015001a003c03a8535021a05a42af84b900ba1a5c34e87a90e6a05cc1fe850f01fa0f0438286010c0641cc0168e371f2a3abc7758051011708d40e1405d8abe003c03d8013002a00340ec80fb00ea14d4086816901020174287891501161ea407e80810e6a025c88e80a8812f0ec42b18001073e0a54634831a811712e40409127008e1cd4349827d20e62664179816c80f70ffc045833702d2025c007853500f612ec01381570972039c02e817f01361d4a02ec3370572003c29a815702d206b4287805d0311025e00785350116061c19b82b900f612ec013800d00ea16840b480950326025c04081610137143c02e4097866e02ac23980f50136143423e90191db1022e007853500f6055c39a807b0976009c007853502ae12e42af81d900ea022c34b87a9050e039c34e809b2429022e006807b0976009c007853502ae01d40458575017a026c04b800d00ea41ca04bc47d0dba025c8bb816d014e09cc4cc40a79de2000c0598eea812f1a4c05f408b801a01ec1f5800f0a6a0034287808103161b74047407b87fe022c03d81a1033e009a045c00f0a6a16840b485170dd200340ec80750d3e171c1f5807d02fe022c04b40a59efa3d4c0ca8f74812f05ac04b40a39f523e740598f86812f0ff439486af084e3522045c00f0a6a01d40ec869f0b42171c00683eb00fa05fc0b5816907fe025428b86e907fa18ec39482411a91021636e90731f3901f609b808080f7003c29a85a102d2145c37483fd07fe003407d80750b7e0004018851307d6111422383c1004e034416c816b02fe06b430085ff0ece1cd400c907300590036007809707fe000400680270342111c08e400d801e003400080df20f61bac2bf81690a6a12cc2d0813f023e010486e8085032619fc19e91430269003683d800f0a6a12cc1ff857f00ea11d4000851303420f9c86e8269001901d60eb800e805b05340e0401980ee39ac5a8400f82d2003c0c58145029e008403d808d003205fc085810502d60924242919306c200f200cc18b004202342d082b9057e092422380eb231a1da4016400f8042075400780010a6604340b484f905da03ec0c1818f03b6008c00c8119011601d415c804b01ba028c052850505c20d6c01840758dba01f409c80751d6e391410e80a681470174886400f837a0434007907b01460cec19e8307000217a407d81db0046006406d80d68147003c0b483ff0b4206f40c983e70342111c01080010ef21294070400f837a05a4007819302460084045c0fb014600640ea80dd02363554087400f866e0cec19e80210046006408a808b0f32003a0dec02103aa046600c873a81cf1a5c34e80e7023105360a980c11c4104d609a814d1b12049461b414d82a602cc61f4135837a30ea099c9d9133239ac32a819113b9037e02585350b3a050425984f101be00cc86e4107937a26ac0a689be820325fc0ad898081d312942518020805b01d439d802d03f23a1204fc0a30202027c0744101826a0404083813322e107267c280c11ed5071e229827716a1071678d8f29016e383a0e0c1c11ea5070e017865914b5070671680b71ee906fe060817b1c86170c71a41bd9b0a03346cf41ad8b8a02020b6cf811f4602cc7ca416782ce3d6c0928f6082cf066405b8f8a82bf05ec0a98f5a827b401c17391730c7d03ce079816d02bd04de09b903d01c104de2bf858b026d03860708f5f1ef205ec71c40e181c23d5c0a98e2481c3030405b8e3080c30d54886404b8096075c025857f0a9e05a42a685350a2e03842de8581066e03d40308081030a064c0ec82d9027a0cdc15c872905c60e4c6a44061809616f42df80e10afe14d40b4854f0a9a145c2c08337057205fc170839305ce061486386ae8097008407081d50e7605a416c83370572154425283fd07fe012c35686ab0f5217fc075863f0492208401380df035a14241aa914480970ffc25280e103aa1cec3f4816905b20cdc0b3854d090e012c86083170b261da4271819680970ffc1fe84a505b20384374850908c6012c030859302821dc20b3c58502cd01c60078070836f0aa401640dd804206dc15482ad005a1e6c06e41b780aa008c01040ff81fe06da094c243019a04248a78128837740d48f1416387fa058a0dbc467036d06e612c8279053906de34e8080836b167c81c90a68363399473987091ced06be3738165177906ae23e86970d3d06a62ce8fa4834f030470841a58d821e5c03141a38afe37020cecf6301823e320cdc22b068e02cc0608f07043e3b5a094c4050251049e2028126816f103c05b4199882202da0cac40d016d064629580b682f7102c05b415d881202da0a9c415016d050e29280b6824b106405b40cd882e02da059c413016d01a6299806880f31a34059401f803e01e2054d1670199002e054800a81ff03fc2bd405780ae0492096c603028503ee0e78024809301241f683ef09b2092a07bc0a9098d03be74d81531c91030620380b680e303bc06082a701f5003e007812d055603da034c4b300d2) (ReplayFast.packedGroup 6 0x1ce110810080df0fcc04d805f0022025401f818b004603a4034c04f01e62762026c01500360252008c0110126003403f8087031605fc07d810d00fa02b4064807b00ce013c000806907de10047e286bb05ce038c25d80e5004e027405e804d025a3b541db4069809e02fc008c0e9009e029c0bf8093010e0474052818b01f601f404d89d90022046c0348e6b01aa106c36e90731eba11347ca4069814e046c4ec80a5001a030403486dd20e601bc7914069809e002c20d80d500d10046053817f014a024c006818b00fa026c0088f1b1e9a01be0c889bd064e271a034c0c101663d842288e6880cf01f40034011811a03ec049815b0896013c00880d501b2264a008c08d012600344de80fb009e09f4869809d01f6255c027814504f626cc1c6839b138e0abc4ee400b8016001c02780a700ce004481e923900da011c0f6406780d2187c005863f001a013c037878300ce0964771406f809e187c005863f01f60b64006806901360d0c1268ee3040a02fc06a91fd0cc501a630f800b0c7e0d0c053811b05b2001c056808700fe023405d8027088e05fc0ba82e7030a1b643a186b4801718ec300861f001a029c35d800b013606040bb91df2402043c34b81e9185625da005c00d0c76440c3008cd718a6401c31d80a7013605c4087869703ca0a744bb4007809e029c07a811b000e1a5c005806f01be01a436786030966027c056861f101901a603780df000e029c08d800b0c06027c25980ad0136013c07d823901121b6c03480b500e64564023827d13b226644db80a1023e1564196895080df001c053811b001604fc06991588017029c05680a501ce05c40a082b3217d001e0538007014a05fc0404007800e029c08d860900e601bc0ba805f0802002a039c0a7015a05dc85f86290f3a0cdc84a406f814e001c275819302d2095c8818e1301362612003c0d301be039c05683ff07e60f9c00080070231013e053814b02fe053c0528175023604bc086807d0136194c07d80ad009e1a7403a810f0ad6061421682e7001a031c0378073128a0be44ad4073a0e6041c0be83a300e501be4a8806f1371047e191832d1755031e83989ab136a0d944d6404f814e052c0bf814f014a0fcc02740a5896604a2027c00d07fa052c0ba817f014e046c09780a5021e1ab43468d230f3a349c173804e814b052c0ba80a7023602b405282df0c0a1cb436c40a58ca6002403683fd029605d4053800d00be00040a7817f023604bc052808f0a261bbc22380c7004e321c0438d2f0336047a052c0a5033a02cc0ae8f5c829f052c0ba86530c0e0024861800ba0e218a4005414b814e04bc04d814b07e6003440f80ad0d3a03d406b87ea829b07140a6817b034d053670681531e39052e05380810d3a0fcc070412f87e605dc0c0818b014e003409781350102046c056814b013e41c425980df184608e431486cf061a40d20a5c081026a02b4902902708ae058a097c0a7031602b434e869101ea035c09780e0805b07040168e3702f63d720a2c0d5013a1e0a09ec62922e6023a010caf117aa0ca40068ba6801f003c01040bf817e008209cc1bf004104de0d580208257068c0104129a1ba0082093c1a90041048e0da802081230244010411f834a0082061c0c3004103260648020803f007c01040118022008208ec1510041046e0a58020823304ac0104115823a0082087c1550041016e02d8020815702ac010410b848a0082084c613004103e62ba802081eb0b3c01040eb848e0082073c2cb0041037e3cb802081bb16dc01040db88fa008206bc42f0041034634f802081730a4c01040ad8b3a0082054c5390041029e29a80208147167c010409f8afe008204dc1d70041025e29e802081171cd401040858e72008203ec1d9004101ee24c802080eb171c01040718b8a0082036c5bf0041018e2de802080bb16ec01040558b6a0082029c581004101462d98020807b054c7c54037806e00f4717815d1c7900f60cc817b1efd00de7b28e23019a3d5201ac5c3004100c62e080208047405c010c14f00a60ee406e8021004600c401a85a1028a1cec05c8021004600dc01e8053036e015201ec021094a051434680ad231900de1f980010042023425280f900da073c1ff85e9013e0b641a184e3032e03ac27380271ca2452a01ac1450e76008401180350de212947c48031043a02340288e470896073c01e812902a63eac01b8f9f0c7618dc29f8df507be1e52018c03100410146010821d011a391c01e817b019a3dbc7d5804ba056004c85c403d824e453c08440318d6e01c2007c5830bb5003600784a300f6004c0b4800f001a00c40c5808702fe010c01f90170096014439a805d05720b9c3a98355072600f48638ed480bb00c40c5807b00a200fc006800f00ea14d42d080b500ba09f41fe842680bb1b7483980a7133209c40d84051809601ec0188043001e00fc80b817f010e062c00680750a6a1a7439a827d07fa04f400c863f20e6266409980d901821a52025c07b0062010c007803f010e062c00681d900ea14d42d081690b8e05542c1804b0dd6014431f85ff00ba485480b83b10d1a3fb436e80850392018c7b68e7b038e3bda031c19102ca303202ed0d9042d01460278ecd042d013e36e80a3045e018a018c07b001a003c0ec80750a6a16840b480310d3e171c0aa85830096)) (q (ReplayFast.packedGroup 6 0x215c0318135002203ac04d8063003a215c4f080010286023c2bb847300aa064c2f285df087e06ea008c0170136018c42b80070ba6028c086800f003e023c23984d7032604ac2f2816f0d7a018400a400d8022003200fc30b01da24541f64011802e215c04d8063026a001c008801d861603b402481928023005c42b8f30801b001c00b809b0b9e003441582231309003604090b11e61002e00b800701360094005800d00a6026c32890390186034407f80da8017001c04d80250016003604d8213080640ac2ea8cd1010202bc01f81228017043404d800700a619c405e80cb0146042c000800b033e009c02f8065026a1a5c879400b817e10fc051801d00d625ea003c0ad07e6002c00f80530002001c006804708b202f4364870a801b007c03d804f0171001e00583f3003e01ec05680a701ae0214003801100a6013c07d800d03da02b406b808500f6026c71f80470ca248e480c90f3047625da00fc3f30016007c1f491670162002c1f9801f09fa40f4053800d07d21aec0ac808b00764814002809b13b2266432a89e6801703a4053811b003e0fcc04d807d0022020400586dd20e600b200fc0e900cd006e4ef89cb13ce147c25885b8802f025c0c6818f006a017405380a90b9e006c00b861f005e026c4f0818302f2007c18b802b0d123eca017c111052d00ae1739072803f029c04d8025012e02a40c78035003601740c1872711121cbc0f98656802f005c04b80a7031a00c40c780350b9e026c02e805102f2007c31480ed0e4e1bb41b185e301ee11fc356401b802e025c053818d0062063c01a806f02f2026c00d80a721d6007e04b806f014e173c4f083170d1200da00dc5cf13c2427418b86891f123dbc0bd8e46802f017402880350306063c0bc8031014e026c01280970152007c4f0801722e6100c00d8013219e03e40678671017d005e00f8017212202fc3388651080640ac3148f4a802f00042e7801705ce0d8c6f086f1035e379200bc053003a06cc8bb802b002e004c078402b88ae481200ac2b90b9e0f746c04005802a00140388e42800b00140388014800b001400a80b700623e6200ac005002a00d47218005002a05ec01a8f84802b0f3409c8015016e38aa002c005005600bc02b803900a601ec21f80b9017e011c02c803d24722284297813680b301ec05f843f0146014c2f78507003900e6015803900af36dc6b98603099d00e6015800500ae11d402d80730072045406e903d1f16016463a8fa280730014039847b08f2173c2e9804b044a01b401c405b80ae01c47b54057805e016c7a8815f006a3daa01cceef1d1a3e8478a8fa31d42015c400803880b700bc015806f00b600f601e8f7a80b7026c85c804704fa266403b815301b100be0158e1f1c76180c01783ed1bee011c6f5809b04fa09c44cc402f8c06311400280a300f610fc05c805b008e0fbc26a812701a21a5c3fe402b805600ba039c4fd014611d481a406d814611d43bc402f805e38d405980e91c5500be01a8e42805701b406681250c5e01cc04d8f7300ea173c1188f1108f601ec23c8e871f26009477487570f3e1e9480e802f21661fcc015826701aa39c203ac125019a01cc7b98da5000a02b4774823d00ea027c259814880eb3ba40418e7108f601ec0558e8709fa3a74015838f1f2901ce066800500de00c46c780730a06016a039c00500de00c46c7801d09aa016a00ec0b900b6011c1f785d90baa007425f406f8152029c2e9406d819a18bc0b380311ea10126051804880d301a478280b71c0101a606081531bfd01067c88f5f02ba3de2010c0030d5900567ad81391ee5000e02080150082173c00187230c0a1a7402a806d00e200d40008135010248148048e9309ae40d4009821908fe191c20181130042137c35e874704a227840908189066e261434484f71c0a37ea020c071009d00562e780030e461a7402a806d00e200d4329800100be1d042019039099245cc35e8009002a3ffc020818b1a2d01060829181192100562b480410252111c28e40038d3a01c401a80150baa181c040805f0006100a014ce6702ba39ba00ac09b00290086264867b0c8e2cba00ac69301161a740368071006a00a400a80210b9d00a601a807100da1a740458693002a1d040088071006a017c045806d080604c40148fff09da062c09e4029805206e401f80fb210900a608681031aa10056040920520123a4c7518119002a004c7ff85cf080604c40dc810d01f9004604d80110052018e021805f0842025202cc0630fb500a60748003814e013c00180fb013600a405f90d3003100a604d801107e6013200cc27d00310086008910307e60032001c01102ea062c0bf809b00be0fcc0068095220600a401f80030042397474b8eab1d963be408b81dd00b2008c0378e81013217d43cf80731e4211e40344073843e015a037c09b00220fcc0018021031605d4755800d22063be427c810d02fe3a5c03782f71e4a350c6a091b100da3c9a037c0591d96077408b805f012a00fc72e802921de1dd43bd85f50f4a02647408d51090e0a1479086170401008603e817f0022029c05283f3001a13e40c8802106620c9c573400380de0fcc060809b00be004404a803f001a440c053817f014a05d401180e9009e000c0398e911d2a03bc178822115c901ce06084c5059a01cc72d813b1e19) (q (ReplayFast.packedGroup 4 0xbe416189b68007000c00480010c7a025c250809301020f3403e81470035002600189e7001600244ec8579004a04344ae898512e60be4198859b074e0112005c07d1395002603e89cb000a00040868025094225744b98985074e183c198917113bd00164f380038002025c048400181d2005c003800b0012062c0c0800501020004068810b013e174a000c0170012062c003800b00fa060400281350102173c04d808b00aa00040018cdd0172181c22b86930366094424480650806177c0dd834d021201e44bb400381362784001809b04fa26640a18076800b026c815852f0026028c007800d0d3a1a5c00280b91ffe012c095827d02650036068804b01c10026003800d0022173c004804b04a6010c19083188013005c00680110146001c2e7800b00a607b422d843f01a2194c32e869d0012000412a848f0066023a008c00d000e005c00580a30046003c00880810632177c2ea86250262008406240118136278441580e10046026c00189d9028639aa006c0170016001c00680110b9e006400e882b002a05340348153018208846f8401d8b9e3afa00cc01701360044005800700460034051800f13c200940a18015010200a4020804d21620c6402f8a0b0006023c09e83e7100a1af200ac0231056038400180188023005c04d800b000e) (ReplayFast.packedGroup 0 0x4003809b13c1000604d8005000627642bc8009000201f44e5810d12e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33000 : (runProg 6 (evenMask 217) (s33000,get4 s33000 0) p33000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h63 h64 h76 h80 h82 h99 h103 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s33000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z962,Z5086,Z962,Z962⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5810 u63 63) u127 127),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u113 Z2550 113),Z6810,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4170,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1146 u82 82),Z5242,(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6090,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),Z7118,(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R u80 Z381 80),Z4517,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1390,Z5385,Z1390,Z1390⟩,⟨Z2212,(R Z6376 u82 82),Z2212,Z2212⟩,⟨(R u60 Z3062 60),Z7583,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4792 u8 8),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1506 29),(R (R Z5580 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),(R Z6566 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3454,Z7809,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,(R (R Z5114 u63 63) u127 127),Z991,Z991⟩,⟨(R u99 Z1848 99),Z5964,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2605 113),Z6845,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4255,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),Z5280,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6146,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 Z2880 120),Z7278,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z455,Z4602,Z455,Z455⟩,⟨Z1415,Z5425,Z1415,Z1415⟩,⟨Z2247,Z6412,Z2247,Z2247⟩,⟨Z3183,Z7693,Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4817 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R (R Z5652 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6632,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3501,Z7833,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3986 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1007 24),Z5152,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 Z1905 109),Z6008,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,Z6876,Z2681,Z2681⟩⟩,⟨⟨Z286,Z4334,Z286,Z286⟩,⟨(R u93 Z1293 93),Z5322,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z6208,Z2136,Z2136⟩,⟨Z2946,(R Z7496 u82 82),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4730 u63 63) u127 127),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1451 76),Z5459,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2297 45),Z6494,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3319,Z7721,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4848 u8 8) u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1648 80),Z5710,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u80 Z2479 80),Z6666,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4027 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z5199,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1966,Z6050,Z1966,Z1966⟩,⟨Z2768,Z6985,Z2768,Z2768⟩⟩,⟨⟨(R Z321 u8 8),Z4426,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1354 u82 82),Z5352,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2177,Z6268,Z2177,Z2177⟩,⟨Z2997,(R Z7543 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z544 76),(R Z4769 u8 8),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1490 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),(R Z6530 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3373,Z7754,Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1753,(R (R Z5742 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u113 Z2514 113),(R Z6706 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3799,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z970,Z5091,Z970,Z970⟩,⟨Z1830,Z5845,Z1830,Z1830⟩,⟨(R u113 Z2556 113),Z6815,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u76 Z182 76),Z4190,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 Z1151 24),(R (R Z5257 u63 63) u127 127),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 Z2027 103),Z6102,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7155,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u80 Z388 80),Z4531,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1396,Z5401,Z1396,Z1396⟩,⟨(R u99 Z2223 99),(R Z6384 u82 82),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u60 Z3072 60),Z7605,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4800 u8 8),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1510 29),Z5598,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),Z6606,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3462,(R Z7817 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R u24 Z995 24),Z5131,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u99 Z1852 99),(R Z5976 u82 82),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6857,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z255,Z4273,Z255,Z255⟩,⟨(R u24 Z1203 24),(R (R Z5297 u63 63) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2069,Z6156,Z2069,Z2069⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7312 u82 82),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z477,(R (R Z4619 u63 63) u127 127),Z477,Z477⟩,⟨(R u60 Z1422 60),Z5433,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2254 60),Z6424,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3198,Z7705,Z3198,Z3198⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4825 u8 8) u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),Z5658,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2456 u64 64),Z6640,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3545,(R Z7841 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3991 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z5163,Z1025,Z1025⟩,⟨(R u109 Z1917 109),Z6016,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),Z6909,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z291,(R (R Z4365 u63 63) u127 127),Z291,Z291⟩,⟨Z1310,Z5328,Z1310,Z1310⟩,⟨Z2156,Z6218,Z2156,Z2156⟩,⟨Z2965,(R (R Z7500 u64 64) u82 82),Z2965,Z2965⟩⟩,⟨⟨Z505,(R Z4753 u8 8),Z505,Z505⟩,⟨(R u29 Z1471 29),Z5466,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2306 45),Z6506,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3328,(R Z7731 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4857 u8 8),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5716 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z6674,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R (R Z4045 u8 8) u63 63) u127 127),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 Z1096 24),Z5208,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1971,Z6062,Z1971,Z1971⟩,⟨(R u120 Z2772 120),Z6995,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z329,Z4462,Z329,Z329⟩,⟨(R Z1358 u82 82),Z5357,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2181,Z6278,Z2181,Z2181⟩,⟨Z3041,(R Z7547 u82 82),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z548 76),(R Z4773 u8 8),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1494 93),Z5527,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6542,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3388,Z7761,Z3388,Z3388⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5057,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1759 u97 97),(R (R Z5760 u63 63) u127 127),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6724,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,Z5100,Z982,Z982⟩,⟨Z1834,(R (R Z5862 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u49 Z2577 49),Z6832,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z186,Z4210,Z186,Z186⟩,⟨(R u24 Z1158 24),Z5262,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z6118,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u120 Z2867 120),Z7180,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4551 u63 63) u127 127),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1407,Z5410,Z1407,Z1407⟩,⟨(R u99 Z2230 99),(R Z6392 u82 82),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7613,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4804 u8 8),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1530 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2365 109),Z6614,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3488,(R Z7822 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,Z5138,Z999,Z999⟩,⟨Z1856,Z5988,Z1856,Z1856⟩,⟨(R u60 Z2648 60),(R Z6862 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4309 u63 63) u127 127),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R Z5312 u63 63) u127 127),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u45 Z2084 45),(R Z6178 u82 82),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),Z7381,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4671 u63 63) u127 127),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u60 Z1431 60),(R (R Z5442 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2270,Z6432,Z2270,Z2270⟩,⟨Z3208,Z7710,Z3208,Z3208⟩⟩,⟨⟨Z714,(R Z4829 u8 8),Z714,Z714⟩,⟨(R u93 Z1590 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6648,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3566,(R Z7848 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4002 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1038 u82 82) u88 88),Z5181,(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨Z1940,Z6024,Z1940,Z1940⟩,⟨Z2731,(R Z6951 u82 82),Z2731,Z2731⟩⟩,⟨⟨Z295,Z4385,Z295,Z295⟩,⟨Z1323,Z5335,Z1323,Z1323⟩,⟨Z2160,Z6226,Z2160,Z2160⟩,⟨Z2989,(R Z7517 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z525,(R Z4757 u8 8),Z525,Z525⟩,⟨(R u29 Z1476 29),(R (R Z5480 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z6514,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,Z7743,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4866 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1730,Z5723,Z1730,Z1730⟩,⟨(R u49 Z2497 49),Z6682,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4126,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u24 Z1107 24),Z5213,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1975,Z6074,Z1975,Z1975⟩,⟨(R u120 Z2776 120),Z7017,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u103 Z336 103),Z4470,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1368,Z5366,Z1368,Z1368⟩,⟨Z2185,(R Z6358 u82 82),Z2185,Z2185⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7554 u82 82),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4782 u8 8),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1498 93),Z5544,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2332 45),Z6550,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3417,Z7797,Z3417,Z3417⟩⟩,⟨⟨Z907,Z5062,Z907,Z907⟩,⟨(R Z1763 u97 97),(R (R Z5778 u63 63) u127 127),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2526 49),(R Z6796 u82 82),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,Z5106,Z986,Z986⟩,⟨Z1838,Z5956,Z1838,Z1838⟩,⟨(R u49 Z2590 49),Z6840,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4246,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,Z5271,Z1193,Z1193⟩,⟨(R u103 Z2058 103),Z6138,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u120 Z2872 120),Z7249,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4567,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z5419,Z1411,Z1411⟩,⟨Z2242,(R (R Z6400 u64 64) u82 82),Z2242,Z2242⟩,⟨Z3158,Z7625,Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4812 u8 8) u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),Z6624,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3495,(R Z7826 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1003,Z5143,Z1003,Z1003⟩,⟨Z1863,Z6000,Z1863,Z1863⟩,⟨(R u120 Z2666 120),(R Z6868 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z281,Z4315,Z281,Z281⟩,⟨(R u93 Z1281 93),Z5316,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6192,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R Z7490 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4690 u63 63) u127 127),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1444,Z5454,Z1444,Z1444⟩,⟨(R u76 Z2281 76),Z6442,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u120 Z3310 120),Z7715,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4838 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1606,(R (R Z5692 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2473,Z6658,Z2473,Z2473⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4010 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),Z5193,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1957,Z6034,Z1957,Z1957⟩,⟨(R Z2758 u56 56),(R (R Z6958 u64 64) u82 82),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z299,Z4414,Z299,Z299⟩,⟨Z1337,Z5345,Z1337,Z1337⟩,⟨Z2171,(R Z6240 u82 82),Z2171,Z2171⟩,⟨(R Z2993 u124 124),(R Z7539 u82 82),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4763 u8 8),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1486 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6522,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3353,Z7748,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R (R Z4875 u8 8) u63 63) u127 127),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1737,Z5736,Z1737,Z1737⟩,⟨(R u113 Z2508 113),Z6692,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4142,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R (R Z1142 u82 82) u88 88),Z5224,(R (R Z1142 u82 82) u88 88),(R (R Z1142 u82 82) u88 88)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6082,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2780,Z7029,Z2780,Z2780⟩⟩,⟨⟨(R u103 Z345 103),Z4494,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1383,Z5375,Z1383,Z1383⟩,⟨Z2189,(R Z6370 u82 82),Z2189,Z2189⟩,⟨(R u60 Z3055 60),Z7578,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),(R Z4786 u8 8),(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5558 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z6558,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3427,(R Z7802 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z957,Z5077,Z957,Z957⟩,⟨(R u99 Z1799 99),Z5800,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2530 49),(R Z6803 u82 82),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,(R (R Z5087 u63 63) u127 127),Z967,Z967⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z5816 u63 63) u127 127),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2551 113),Z6811,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z179,Z4182,Z179,Z179⟩,⟨(R (R Z1147 u82 82) u88 88),(R (R Z5246 u63 63) u127 127),(R (R Z1147 u82 82) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6092,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),Z7121,(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z383,Z4526,Z383,Z383⟩,⟨Z1391,Z5388,Z1391,Z1391⟩,⟨(R u99 Z2217 99),(R Z6378 u82 82),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u60 Z3066 60),(R Z7587 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R Z4797 u8 8),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),(R Z6568 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3456,Z7810,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,Z5116,Z992,Z992⟩,⟨(R u99 Z1849 99),Z5966,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u113 Z2612 113),Z6846,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4258,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),(R (R Z5284 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6148,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2883 120),Z7285,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z459,Z4613,Z459,Z459⟩,⟨(R u60 Z1417 60),Z5426,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2248 60),Z6418,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3195,Z7694,Z3195,Z3195⟩⟩,⟨⟨Z671,(R Z4819 u8 8),Z671,Z671⟩,⟨(R u29 Z1554 29),Z5653,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z6634,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3503,Z7834,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3987 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1008 24),Z5155,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1906 109),Z6010,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R Z6877 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z287,Z4346,Z287,Z287⟩,⟨(R u93 Z1299 93),Z5325,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,Z6210,Z2150,Z2150⟩,⟨(R u60 Z2958 60),(R Z7497 u82 82),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z502,(R (R Z4731 u63 63) u127 127),Z502,Z502⟩,⟨(R u76 Z1453 76),Z5462,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2298 45),Z6496,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3320,(R Z7722 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z776,(R Z4849 u8 8),Z776,Z776⟩,⟨(R u80 Z1651 80),Z5711,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2480 80),Z6668,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4030 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),Z5203,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1967,Z6052,Z1967,Z1967⟩,⟨Z2769,Z6987,Z2769,Z2769⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4442,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1355 u82 82),Z5353,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2178,Z6270,Z2178,Z2178⟩,⟨(R Z2998 u124 124),(R Z7544 u82 82),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4770 u8 8),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1491 93),Z5521,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),(R Z6532 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,Z7756,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4896 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z5745,Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z6708 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,Z5092,Z971,Z971⟩,⟨Z1831,(R (R Z5846 u63 63) u127 127),Z1831,Z1831⟩,⟨(R Z2574 u82 82),(R Z6817 u64 64),(R Z2574 u82 82),(R Z2574 u82 82)⟩⟩,⟨⟨Z183,Z4198,Z183,Z183⟩,⟨(R u24 Z1152 24),Z5258,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2030,Z6106,Z2030,Z2030⟩,⟨(R u120 Z2820 120),(R Z7157 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u80 Z390 80),Z4545,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1401,(R (R Z5402 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u99 Z2224 99),(R Z6386 u82 82),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7606,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4801 u8 8),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1527 93),Z5599,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),Z6608,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3463,Z7818,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z996 24),Z5132,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u99 Z1853 99),Z5978,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2616 113),Z6858,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z256,Z4275,Z256,Z256⟩,⟨(R u24 Z1206 24),Z5301,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u120 Z2070 120),Z6158,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z7343,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z478,Z4651,Z478,Z478⟩,⟨Z1424,Z5434,Z1424,Z1424⟩,⟨(R u60 Z2256 60),Z6426,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3205,Z7706,Z3205,Z3205⟩⟩,⟨⟨Z696,(R Z4826 u8 8),Z696,Z696⟩,⟨(R u29 Z1567 29),Z5661,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6642,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3546,(R Z7842 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z3994 u8 8),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1035,(R (R Z5164 u63 63) u127 127),Z1035,Z1035⟩,⟨Z1924,Z6018,Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6921,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,(R (R Z4366 u63 63) u127 127),Z292,Z292⟩,⟨Z1311,Z5329,Z1311,Z1311⟩,⟨Z2157,Z6220,Z2157,Z2157⟩,⟨Z2978,(R Z7512 u82 82),Z2978,Z2978⟩⟩,⟨⟨Z510,(R Z4754 u8 8),Z510,Z510⟩,⟨(R u29 Z1472 29),(R (R Z5472 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),Z6508,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3331,(R Z7732 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R Z4858 u8 8) u63 63) u127 127),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5718,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2491 49),Z6676,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R (R Z4046 u8 8) u63 63) u127 127),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u24 Z1098 24),Z5209,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1972,Z6064,Z1972,Z1972⟩,⟨(R u120 Z2773 120),Z7009,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4466 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1359 u82 82),Z5358,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2182,(R Z6292 u64 64),Z2182,Z2182⟩,⟨Z3045,(R Z7549 u82 82),Z3045,Z3045⟩⟩,⟨⟨Z554,(R Z4774 u8 8),Z554,Z554⟩,⟨(R u93 Z1495 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z6544,Z2329,Z2329⟩,⟨Z3390,(R Z7762 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z894,Z5058,Z894,Z894⟩,⟨(R Z1760 u97 97),Z5772,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2522,Z6726,Z2522,Z2522⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z983,(R (R Z5101 u63 63) u127 127),Z983,Z983⟩,⟨Z1835,(R (R Z5868 u63 63) u127 127),Z1835,Z1835⟩,⟨(R u49 Z2579 49),Z6833,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z187 76),Z4226,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1167,Z5263,Z1167,Z1167⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6120,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u120 Z2868 120),(R Z7207 u82 82),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4554,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1408,(R (R Z5411 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u99 Z2232 99),(R Z6394 u82 82),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7614,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4806 u8 8),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1531 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2381,Z6616,Z2381,Z2381⟩,⟨Z3489,Z7823,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1000 24),Z5139,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1857,Z5990,Z1857,Z1857⟩,⟨(R Z2651 u56 56),Z6863,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4310 u63 63) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z5313,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u109 Z2110 109),(R Z6180 u82 82),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),(R Z7382 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4674,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1440,Z5443,Z1440,Z1440⟩,⟨(R u76 Z2272 76),Z6434,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3209,Z7712,Z3209,Z3209⟩⟩,⟨⟨Z715,(R Z4831 u8 8),Z715,Z715⟩,⟨(R u93 Z1591 93),Z5678,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2468 80),(R Z6652 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3575,(R Z7852 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4005 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1039 u82 82),(R (R Z5182 u63 63) u127 127),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1943,(R Z6026 u64 64),Z1943,Z1943⟩,⟨Z2734,(R Z6952 u82 82),Z2734,Z2734⟩⟩,⟨⟨Z296,Z4386,Z296,Z296⟩,⟨Z1327,(R (R Z5339 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2162,(R Z6230 u64 64),Z2162,Z2162⟩,⟨Z2990,(R (R Z7521 u64 64) u82 82),Z2990,Z2990⟩⟩,⟨⟨Z531,(R Z4758 u8 8),Z531,Z531⟩,⟨(R u29 Z1483 29),Z5488,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z6516,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3341,Z7745,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R (R Z4867 u8 8) u63 63) u127 127),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1733,(R (R Z5724 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u49 Z2505 49),Z6684,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3641⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4130,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 Z1108 24),Z5215,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1976,Z6076,Z1976,Z1976⟩,⟨Z2777,Z7019,Z2777,Z2777⟩⟩,⟨⟨(R u103 Z341 103),Z4474,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1369,Z5368,Z1369,Z1369⟩,⟨Z2186,(R Z6360 u82 82),Z2186,Z2186⟩,⟨(R Z3049 u124 124),(R (R Z7556 u64 64) u82 82),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4783 u8 8) u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1499 93),Z5545,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2333 45),Z6552,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3422,Z7798,Z3422,Z3422⟩⟩,⟨⟨Z908,(R (R Z5072 u63 63) u127 127),Z908,Z908⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5781,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2527 49),(R Z6798 u82 82),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3821,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,Z5108,Z988,Z988⟩,⟨(R u99 Z1845 99),Z5958,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2602 113),Z6841,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4250 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R (R Z5276 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6140,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u120 Z2874 120),Z7267,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4586 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,Z5421,Z1412,Z1412⟩,⟨Z2243,Z6406,Z2243,Z2243⟩,⟨(R Z3179 u64 64),Z7689,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4814 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1535 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),(R Z6626 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3496,Z7830,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3978 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1004,Z5146,Z1004,Z1004⟩,⟨Z1864,Z6002,Z1864,Z1864⟩,⟨(R u120 Z2667 120),Z6869,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z282,Z4318,Z282,Z282⟩,⟨(R u93 Z1286 93),Z5317,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6194,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R Z7493 u82 82),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4691 u63 63) u127 127),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1445 76),Z5455,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u76 Z2283 76),Z6444,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7716,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4840 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5701 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2474 80),Z6660,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4014 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z5194,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1961,Z6038,Z1961,Z1961⟩,⟨(R u120 Z2762 120),Z6963,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z300,(R (R Z4417 u63 63) u127 127),Z300,Z300⟩,⟨Z1343,Z5347,Z1343,Z1343⟩,⟨Z2173,Z6242,Z2173,Z2173⟩,⟨(R Z2994 u124 124),(R Z7540 u82 82),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4766 u8 8),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1487 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6524,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3355,Z7749,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z827 80),(R Z4883 u8 8),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1749,(R (R Z5737 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u113 Z2510 113),Z6694,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4146,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1143 u82 82) u88 88),Z5230,(R (R Z1143 u82 82) u88 88),(R (R Z1143 u82 82) u88 88)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6084,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2785,(R Z7035 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4509 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1384,Z5376,Z1384,Z1384⟩,⟨Z2199,(R Z6372 u82 82),Z2199,Z2199⟩,⟨(R u60 Z3056 60),Z7580,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4788 u8 8),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1503 29),(R (R Z5571 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z6560,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3428,Z7803,Z3428,Z3428⟩⟩,⟨⟨Z958,Z5078,Z958,Z958⟩,⟨(R u99 Z1800 99),(R (R Z5801 u63 63) u127 127),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2531 49),(R Z6804 u82 82),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3793,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z968,Z5088,Z968,Z968⟩,⟨Z1818,Z5841,Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z6812,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z180,(R (R Z4186 u63 63) u127 127),Z180,Z180⟩,⟨Z1148,Z5247,Z1148,Z1148⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6094,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z7127 u64 64),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u80 Z384 80),Z4529,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1394,(R (R Z5389 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2218,(R Z6380 u82 82),Z2218,Z2218⟩,⟨(R u60 Z3067 60),Z7589,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4798 u8 8) u63 63) u127 127),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1508 29),Z5588,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z6602,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3458,(R Z7811 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,(R (R Z5126 u63 63) u127 127),Z993,Z993⟩,⟨(R u99 Z1850 99),Z5968,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z6847 u64 64),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z244,Z4262,Z244,Z244⟩,⟨Z1200,Z5292,Z1200,Z1200⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6150,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u120 Z2887 120),(R Z7291 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z465,Z4614,Z465,Z465⟩,⟨Z1418,(R (R Z5430 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u60 Z2250 60),Z6420,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3196,Z7695,Z3196,Z3196⟩⟩,⟨⟨(R Z693 u16 16),(R Z4820 u8 8),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1555 29),Z5654,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6636,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3505,Z7835,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3989 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z5156 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6012,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),(R Z6882 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z289,Z4361,Z289,Z289⟩,⟨Z1304,(R (R Z5326 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2151,Z6212,Z2151,Z2151⟩,⟨(R u60 Z2959 60),(R Z7498 u82 82),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z503,(R Z4751 u8 8),Z503,Z503⟩,⟨(R u76 Z1456 76),(R (R Z5463 u63 63) u127 127),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2302 45),Z6502,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3321,Z7725,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4850 u8 8),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R Z1654 u88 88),Z5712,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u80 Z2481 80),(R Z6670 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3618⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4041 u8 8),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1091,Z5206,Z1091,Z1091⟩,⟨Z1968,Z6058,Z1968,Z1968⟩,⟨Z2770,Z6989,Z2770,Z2770⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4447,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1356,Z5354,Z1356,Z1356⟩,⟨Z2179,Z6272,Z2179,Z2179⟩,⟨Z2999,(R (R Z7545 u64 64) u82 82),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z546 76),(R Z4771 u8 8),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1492 93),Z5522,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6538,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3382,Z7757,Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4897 u8 8) u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R (R Z5746 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R Z6710 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3810,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z979,Z5093,Z979,Z979⟩,⟨Z1832,(R (R Z5852 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2575,Z6829,Z2575,Z2575⟩⟩,⟨⟨(R u76 Z184 76),Z4202,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u24 Z1154 24),Z5259,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2041,(R Z6114 u82 82),Z2041,Z2041⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7158,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z392,Z4546,Z392,Z392⟩,⟨Z1404,Z5403,Z1404,Z1404⟩,⟨Z2225,(R Z6388 u82 82),Z2225,Z2225⟩,⟨(R (R u60 Z3077 60) u64 64),Z7607,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R Z4802 u8 8),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u93 Z1528 93),Z5601,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z6610,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3465,Z7820,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,Z5136,Z997,Z997⟩,⟨(R u99 Z1854 99),Z5980,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6860,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z264,Z4278,Z264,Z264⟩,⟨(R u24 Z1212 24),(R (R Z5302 u63 63) u127 127),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u120 Z2072 120),Z6162,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7346,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z480 u12 12),Z4654,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u60 Z1426 60),Z5436,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2259 60),Z6428,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3206,Z7707,Z3206,Z3206⟩⟩,⟨⟨(R u80 Z708 80),(R Z4827 u8 8),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1580 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6644,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3547,Z7844,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,(R Z3998 u8 8),Z88,Z88⟩,⟨(R (R Z1036 u82 82) u88 88),Z5176,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨Z1936,Z6020,Z1936,Z1936⟩,⟨(R u113 Z2720 113),(R Z6946 u82 82),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z293,Z4381,Z293,Z293⟩,⟨Z1321,Z5330,Z1321,Z1321⟩,⟨Z2158,Z6222,Z2158,Z2158⟩,⟨Z2979,(R Z7514 u82 82),Z2979,Z2979⟩⟩,⟨⟨Z512,(R Z4755 u8 8),Z512,Z512⟩,⟨(R u29 Z1473 29),Z5474,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z6510,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3333,Z7741,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z812 80),(R Z4859 u8 8),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1712,Z5719,Z1712,Z1712⟩,⟨(R u49 Z2494 49),Z6678,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3633⟩⟩,⟨⟨⟨Z141,(R (R (R Z4047 u8 8) u63 63) u127 127),Z141,Z141⟩,⟨(R u24 Z1099 24),Z5210,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1973,Z6070,Z1973,Z1973⟩,⟨(R u120 Z2774 120),Z7011,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4467 u63 63) u127 127),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1360,Z5361,Z1360,Z1360⟩,⟨Z2183,(R Z6350 u82 82),Z2183,Z2183⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7551 u64 64) u82 82),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R Z4775 u8 8),Z557,Z557⟩,⟨(R u93 Z1496 93),Z5537,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z6546,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3412,(R Z7767 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z904,Z5059,Z904,Z904⟩,⟨(R Z1761 u97 97),(R (R Z5773 u63 63) u127 127),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2523 49),Z6741,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z984,Z5103,Z984,Z984⟩,⟨Z1836,Z5935,Z1836,Z1836⟩,⟨(R u49 Z2586 49),Z6834,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z190,Z4230,Z190,Z190⟩,⟨Z1186,Z5266,Z1186,Z1186⟩,⟨(R (R Z2056 u8 8) u56 56),Z6130,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2869 120),Z7219,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z406,Z4562,Z406,Z406⟩,⟨Z1409,(R (R Z5417 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u99 Z2235 99),(R Z6396 u82 82),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7618,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z618,(R Z4807 u8 8),Z618,Z618⟩,⟨(R u93 Z1532 93),Z5623,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z6620,Z2382,Z2382⟩,⟨Z3491,Z7824,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1001 24),Z5141,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1858,Z5992,Z1858,Z1858⟩,⟨(R u120 Z2660 120),Z6864,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z276,Z4313,Z276,Z276⟩,⟨Z1254,Z5314,Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z6182,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),Z7390,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z491,Z4685,Z491,Z491⟩,⟨Z1441,Z5452,Z1441,Z1441⟩,⟨(R u76 Z2275 76),Z6436,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u120 Z3304 120),Z7713,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z722,(R Z4836 u8 8),Z722,Z722⟩,⟨(R u93 Z1593 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2471 80),Z6654,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4006 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1040 u88 88),(R (R Z5186 u63 63) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1946,(R Z6028 u64 64),Z1946,Z1946⟩,⟨Z2754,(R Z6954 u82 82),Z2754,Z2754⟩⟩,⟨⟨Z297,Z4387,Z297,Z297⟩,⟨Z1330,Z5340,Z1330,Z1330⟩,⟨Z2164,(R Z6232 u64 64),Z2164,Z2164⟩,⟨Z2991,(R Z7523 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R Z534 u12 12),(R Z4759 u8 8),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z6518,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3351,Z7746,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4869 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1735,Z5732,Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R Z6688 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3672⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4134,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1111 24),Z5216,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6078,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2778,(R Z7021 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u103 Z342 103),Z4486,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1370,(R (R Z5372 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2187,(R Z6362 u82 82),Z2187,Z2187⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7559 u82 82),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4784 u8 8),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1500,(R (R Z5550 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z6554,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3424,Z7800,Z3424,Z3424⟩⟩,⟨⟨Z936,Z5073,Z936,Z936⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z5782 u63 63) u127 127),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2528 49),(R Z6799 u82 82),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z5109,Z989,Z989⟩,⟨(R u99 Z1846 99),Z5960,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2603 113),Z6842,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4251 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),Z5278,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2060 103),Z6142,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u120 Z2877 120),Z7273,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4587 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z5422,Z1413,Z1413⟩,⟨Z2244,Z6408,Z2244,Z2244⟩,⟨(R Z3181 u64 64),Z7690,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4815 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1536 93),Z5645,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),(R Z6628 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3498,(R Z7831 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3982 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,(R (R Z5147 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1870,Z6004,Z1870,Z1870⟩,⟨(R u120 Z2673 120),Z6872,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z283,Z4330,Z283,Z283⟩,⟨(R u93 Z1287 93),Z5318,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z6196,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),(R Z7494 u82 82),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4702,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1447 76),Z5457,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u76 Z2286 76),(R Z6446 u64 64),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3317,(R Z7717 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z748 u16 16),(R Z4842 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u80 Z1642 80),(R (R Z5707 u63 63) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2476 80),Z6662,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4022 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z5196,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1962,(R Z6046 u82 82),Z1962,Z1962⟩,⟨(R u120 Z2763 120),Z6982,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z314,(R (R Z4418 u63 63) u127 127),Z314,Z314⟩,⟨Z1349,Z5350,Z1349,Z1349⟩,⟨Z2174,Z6254,Z2174,Z2174⟩,⟨(R Z2995 u124 124),(R Z7541 u82 82),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z542 76),(R (R (R Z4767 u8 8) u63 63) u127 127),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1488 93),(R (R Z5508 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6526,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3357,Z7751,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4887 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1751,Z5738,Z1751,Z1751⟩,⟨(R u113 Z2511 113),(R Z6698 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3708⟩⟩,⟨⟨⟨Z173,Z4162,Z173,Z173⟩,⟨(R (R Z1144 u82 82) u88 88),(R (R Z5234 u63 63) u127 127),(R (R Z1144 u82 82) u88 88),(R (R Z1144 u82 82) u88 88)⟩,⟨(R u103 Z2013 103),Z6086,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),(R Z7082 u82 82),(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z347,(R (R Z4510 u63 63) u127 127),Z347,Z347⟩,⟨Z1385,Z5380,Z1385,Z1385⟩,⟨(R Z2210 u35 35),(R Z6374 u82 82),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u60 Z3060 60),Z7581,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4789 u8 8),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1504 29),Z5572,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),Z6562,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3451,Z7805,Z3451,Z3451⟩⟩,⟨⟨Z959,Z5081,Z959,Z959⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5805,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2532 49),(R (R Z6805 u64 64) u82 82),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,Z5090,Z969,Z969⟩,⟨Z1829,(R (R Z5842 u63 63) u127 127),Z1829,Z1829⟩,⟨(R u113 Z2554 113),Z6813,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4187 u63 63) u127 127),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1149 24),Z5253,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z6098 u64 64),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u120 Z2817 120),Z7153,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z386,Z4530,Z386,Z386⟩,⟨Z1395,Z5397,Z1395,Z1395⟩,⟨(R u99 Z2220 99),(R Z6382 u82 82),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u60 Z3068 60),Z7591,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4799 u8 8),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1509 29),Z5593,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z6604,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3460,(R Z7816 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3864,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z994 24),Z5127,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u99 Z1851 99),(R Z5974 u82 82),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2614 113),Z6856,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z4270,Z247,Z247⟩,⟨(R u24 Z1202 24),Z5296,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u120 Z2068 120),Z6154,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7309 u82 82),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z466,(R (R Z4618 u63 63) u127 127),Z466,Z466⟩,⟨(R u60 Z1420 60),Z5432,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2253,Z6422,Z2253,Z2253⟩,⟨Z3197,(R Z7696 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R Z694 u16 16),(R Z4824 u8 8),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1556 29),Z5656,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6638,Z2435,Z2435⟩,⟨Z3506,Z7840,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3990 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1024,Z5158,Z1024,Z1024⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6014,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2713 113),(R Z6883 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z290,Z4362,Z290,Z290⟩,⟨Z1307,Z5327,Z1307,Z1307⟩,⟨Z2152,Z6214,Z2152,Z2152⟩,⟨(R u60 Z2962 60),(R Z7499 u82 82),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z504,(R Z4752 u8 8),Z504,Z504⟩,⟨(R u29 Z1468 29),Z5464,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),Z6504,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3323,Z7730,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4852 u8 8),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5715,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2482,(R Z6672 u64 64),Z2482,Z2482⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4042 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,(R (R Z5207 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1969,Z6060,Z1969,Z1969⟩,⟨(R u120 Z2771 120),Z6994,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4450,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1357 u82 82),Z5356,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2180,Z6274,Z2180,Z2180⟩,⟨(R u60 Z3009 60),(R Z7546 u82 82),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4772 u8 8),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1493 93),Z5523,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6540,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3385,Z7760,Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4903 u8 8) u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1758,(R (R Z5752 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u113 Z2519 113),(R Z6712 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3811,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,Z5095,Z980,Z980⟩,⟨Z1833,(R (R Z5856 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u49 Z2576 49),Z6831,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u76 Z185 76),Z4206,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u24 Z1155 24),Z5261,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z6116 u82 82),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u103 Z2829 103),Z7165,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4550 u63 63) u127 127),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1406,(R (R Z5407 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u99 Z2229 99),(R Z6390 u82 82),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7612,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R Z4803 u8 8),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u93 Z1529 93),Z5603,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),Z6612,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3467,Z7821,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z998,(R (R Z5137 u63 63) u127 127),Z998,Z998⟩,⟨Z1855,Z5986,Z1855,Z1855⟩,⟨Z2628,Z6861,Z2628,Z2628⟩⟩,⟨⟨Z267,Z4306,Z267,Z267⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R Z5306 u63 63) u127 127),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u120 Z2075 120),(R Z6166 u64 64),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7380,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4666,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u60 Z1428 60),Z5438,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2269,Z6430,Z2269,Z2269⟩,⟨Z3207,Z7709,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z712 80),(R Z4828 u8 8),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1581 93),Z5666,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6646,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3550,Z7846,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4001 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1037 u82 82) u88 88),(R (R Z5177 u63 63) u127 127),(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨Z1937,Z6022,Z1937,Z1937⟩,⟨(R u113 Z2726 113),(R Z6948 u82 82),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z294,Z4382,Z294,Z294⟩,⟨Z1322,Z5333,Z1322,Z1322⟩,⟨Z2159,Z6224,Z2159,Z2159⟩,⟨Z2982,(R Z7516 u82 82),Z2982,Z2982⟩⟩,⟨⟨Z524,(R Z4756 u8 8),Z524,Z524⟩,⟨(R u29 Z1475 29),Z5479,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),Z6512,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,Z7742,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4861 u8 8),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1723,Z5720,Z1723,Z1723⟩,⟨(R u49 Z2495 49),Z6680,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4122,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1105,Z5211,Z1105,Z1105⟩,⟨Z1974,Z6072,Z1974,Z1974⟩,⟨(R u120 Z2775 120),Z7016,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z334,Z4469,Z334,Z334⟩,⟨Z1363,(R (R Z5362 u63 63) u127 127),Z1363,Z1363⟩,⟨Z2184,(R Z6352 u82 82),Z2184,Z2184⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7552 u82 82),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z564,(R Z4777 u8 8),Z564,Z564⟩,⟨(R u93 Z1497 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),Z6548,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3413,(R Z7768 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z906,Z5061,Z906,Z906⟩,⟨(R Z1762 u97 97),Z5777,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2525 49),(R Z6795 u82 82),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,Z5105,Z985,Z985⟩,⟨Z1837,Z5954,Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z6838 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,Z4234,Z194,Z194⟩,⟨Z1191,(R (R Z5267 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u103 Z2057 103),Z6132,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u120 Z2871 120),Z7238,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4566,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,Z5418,Z1410,Z1410⟩,⟨Z2238,(R (R Z6398 u64 64) u82 82),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7622 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4811 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),Z5633,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z6622,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3493,Z7825,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1002 24),Z5142,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1860,Z5998,Z1860,Z1860⟩,⟨(R u120 Z2661 120),Z6866,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z277,Z4314,Z277,Z277⟩,⟨(R u29 Z1255 29),Z5315,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z6190,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2928 113),(R Z7396 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z495,Z4686,Z495,Z495⟩,⟨(R u76 Z1442 76),(R (R Z5453 u63 63) u127 127),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u76 Z2277 76),Z6438,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u120 Z3305 120),Z7714,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z724,(R (R (R Z4837 u8 8) u63 63) u127 127),Z724,Z724⟩,⟨(R Z1604 u127 127),Z5691,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2472,Z6656,Z2472,Z2472⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4009 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1041 u82 82) u88 88),(R (R Z5192 u63 63) u127 127),(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨Z1956,Z6030,Z1956,Z1956⟩,⟨(R Z2757 u56 56),(R Z6956 u82 82),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z298,Z4402,Z298,Z298⟩,⟨Z1333,Z5342,Z1333,Z1333⟩,⟨Z2170,(R Z6238 u82 82),Z2170,Z2170⟩,⟨Z2992,(R Z7525 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R Z536 u12 12),(R Z4761 u8 8),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1485 93),Z5497,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6520,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3352,(R Z7747 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4874 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1736,Z5733,Z1736,Z1736⟩,⟨(R u113 Z2507 113),Z6690,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3674⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4138,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1114,(R (R Z5221 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6080,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2779,Z7024,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z344 103),Z4491,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1380,Z5373,Z1380,Z1380⟩,⟨Z2188,(R Z6364 u82 82),Z2188,Z2188⟩,⟨(R u60 Z3054 60),(R (R Z7565 u64 64) u82 82),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4785 u8 8),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1501 29),Z5552,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z6556,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3425,Z7801,Z3425,Z3425⟩⟩,⟨⟨Z941,Z5076,Z941,Z941⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R Z5788 u63 63) u127 127),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2529 49),(R Z6801 u82 82),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z990 24),Z5110,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u99 Z1847 99),Z5962,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6843,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4254,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),Z5279,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2061 103),Z6144,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u120 Z2878 120),(R Z7277 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4598,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1414,Z5424,Z1414,Z1414⟩,⟨(R u60 Z2245 60),Z6410,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3182 u64 64),Z7692,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4816 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1552,(R (R Z5646 u63 63) u127 127),Z1552,Z1552⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6630,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3500,(R Z7832 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3985 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1006 24),Z5151,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6006,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2678 u124 124),(R Z6873 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z285,Z4331,Z285,Z285⟩,⟨(R u93 Z1292 93),Z5320,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2133 u97 97),Z6202,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2942,(R Z7495 u82 82),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4707 u63 63) u127 127),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1450,Z5458,Z1450,Z1450⟩,⟨(R Z2289 u124 124),(R Z6448 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3318,Z7720,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z755 80),(R Z4847 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1644 80),Z5708,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2477 80),Z6664,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3614⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4026 u8 8),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u93 Z1082 93),Z5197,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1963,(R Z6048 u82 82),Z1963,Z1963⟩,⟨(R u120 Z2764 120),Z6984,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z317,Z4422,Z317,Z317⟩,⟨Z1352,(R (R Z5351 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2176,Z6262,Z2176,Z2176⟩,⟨(R Z2996 u124 124),(R Z7542 u82 82),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4768 u8 8),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1489 93),Z5512,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6528,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3359,(R Z7753 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4888 u8 8) u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1752,Z5741,Z1752,Z1752⟩,⟨(R u113 Z2512 113),Z6704,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4166,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1145 u88 88),Z5236,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6088,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7087 u82 82),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z380,(R (R Z4511 u63 63) u127 127),Z380,Z380⟩,⟨Z1388,(R (R Z5381 u63 63) u127 127),Z1388,Z1388⟩,⟨(R Z2211 u35 35),(R Z6375 u82 82),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u60 Z3061 60),Z7582,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4790 u8 8),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1505 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6564,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3452,Z7806,Z3452,Z3452⟩⟩,⟨⟨Z960,Z5083,Z960,Z960⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5806 u63 63) u127 127),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2549 113),Z6808,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33000 ok33000)
