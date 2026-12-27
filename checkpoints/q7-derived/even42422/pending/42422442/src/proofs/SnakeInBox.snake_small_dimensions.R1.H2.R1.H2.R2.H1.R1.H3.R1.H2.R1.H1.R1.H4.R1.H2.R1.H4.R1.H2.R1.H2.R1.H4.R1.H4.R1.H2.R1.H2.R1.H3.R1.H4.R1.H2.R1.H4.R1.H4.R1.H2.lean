import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def s35629 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440973) (lf 882787994900496406) (lf 155653)) (node (lf 7046832137) (lf 1144052856904466556) (lf 7046832137) (lf 7046832137)) (node (lf 59928551710789) (lf 1135030259721961550) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 1130537662458789992) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1677795333) (lf 3506557) (lf 8707800041680603316260) (lf 1677795333)) (node (lf 3557187603) (lf 9372026936926361485336) (lf 3557187603) (lf 3557187603)) (node (lf 5973368853) (lf 936833944040112140) (lf 5973368853) (lf 5973368853)) (node (lf 7584161841) (lf 7969930263337716285448) (lf 7584161841) (lf 7584161841))) (node (node (lf 99516071190675) (lf 783720904101576748) (lf 1044953867785797680) (lf 99516071190675)) (node (lf 1581241) (lf 864785691690139692) (lf 1581241) (lf 1581241)) (node (lf 2056395) (lf 1130517865746268182) (lf 2056395) (lf 2056395)) (node (lf 135255501242552) (lf 8781541968785162420236) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 19059408908) (lf 1080969471201927232) (lf 19059408908) (lf 19059408908)) (node (lf 4362543153) (lf 7896071253637961613364) (lf 4362543153) (lf 4362543153)) (node (lf 7047258181) (lf 135250333057072) (lf 7047258181) (lf 7047258181)) (node (lf 3293455) (lf 9076770939857856561166) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597579) (lf 3359063) (lf 8560226081394077073430) (lf 1597579)) (node (lf 59926672416781) (lf 7895981166252251250712) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132676) (lf 698134917183275016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 8559928836122088685576) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988683) (lf 864774695634100248) (lf 972868784883105830) (lf 11610988683)) (node (lf 93091568025198314593337364) (lf 9371729702649489375262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003847) (lf 1130494775464869902) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662547) (lf 8559928838321111941132) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893331) (lf 1135001675037114412) (lf 8560226100085774745656) (lf 10268893331)) (node (lf 1548459) (lf 1144008871808450604) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 1130512369127571492) (lf 8523603999) (lf 8523603999)) (node (lf 1139548161054572732) (lf 6051207674188580175886) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1843353) (lf 1080976068271767619) (lf 1843353) (lf 1843353)) (node (lf 15369609413) (lf 8855401024664405458996) (lf 15369609413) (lf 15369609413)) (node (lf 16443547813) (lf 1130537659237564472) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 8781388850795878055956) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 828752495148138532) (lf 11074084997)) (node (lf 1062952877763625100) (lf 810731501045317656) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100948774286038799349235726) (lf 891797947497889800) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110620845065368920025317422) (lf 8707538817509052563464) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9961593105864873598986) (lf 1134990677302861848) (lf 9076734924254977064998) (lf 9961593105864873598986)) (node (lf 9002857885867424759972) (lf 8855355976573503766558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 1130534357884059662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513980596) (lf 7305649320498383061004) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48929945346057) (lf 1080959575597277230) (lf 8781623064364780814404) (lf 48929945346057)) (node (lf 4362575917) (lf 8855247898978539700270) (lf 4362575917) (lf 4362575917)) (node (lf 15101305041) (lf 1130512369261789222) (lf 15101305041) (lf 15101305041)) (node (lf 8523620417) (lf 9076536752677232869390) (lf 8523620417) (lf 8523620417))) (node (node (lf 99517413499013) (lf 138546787237955) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564335815) (lf 1008911876090347584) (lf 14564335815) (lf 14564335815)) (node (lf 16577847527) (lf 1130517868967493702) (lf 16577847527) (lf 16577847527)) (node (lf 3457327) (lf 1071938082557001748) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 8781478931584518651940) (lf 4764852231)) (node (lf 1071961176664260774) (lf 8855355973274968883224) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132506252353741) (lf 698136016963354636) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211053) (lf 8707610875103090622472) (lf 7584211053) (lf 7584211053))) (node (node (lf 1712265) (lf 878307491057238046) (lf 1044942872669356080) (lf 1712265)) (node (lf 16577257623) (lf 9372080983420424912926) (lf 16577257623) (lf 16577257623)) (node (lf 1777817) (lf 1130522263658627092) (lf 1777817) (lf 1777817)) (node (lf 2023639) (lf 936825693676109836) (lf 2023639) (lf 2023639))) (node (node (lf 101715094462601) (lf 1135006070465912884) (lf 9076770976141740277840) (lf 101715094462601)) (node (lf 4362592303) (lf 1008901980485697582) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 107762541953072) (lf 1990885) (lf 1990885)) (node (lf 3449251) (lf 8560117990604973473806) (lf 3449251) (lf 3449251))) (node (node (lf 2617548809) (lf 1080987068958376032) (lf 2617548809) (lf 2617548809)) (node (lf 1044953874766020804) (lf 1144026463994495052) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1925227) (lf 1130534362313244752) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 8560262109091584475156) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 1062931982679670806) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 7084261376612771282968) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1144052852273938510) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 1130534364192292972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1122437) (lf 3408255) (lf 8560262117887677497380) (lf 1122437)) (node (lf 16308936883) (lf 7527046288075924013086) (lf 16308936883) (lf 16308936883)) (node (lf 5973254165) (lf 1044920335097200652) (lf 5973254165) (lf 5973254165)) (node (lf 132507192107217) (lf 9076734907762302648328) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 98966248267922) (lf 878307491996762156) (lf 1062977062656868400) (lf 98966248267922)) (node (lf 12953526425) (lf 9298023798844391161900) (lf 12953526425) (lf 12953526425)) (node (lf 16980386013) (lf 1062934734277804054) (lf 16980386013) (lf 16980386013)) (node (lf 1007731) (lf 8781587004781436207116) (lf 1007731) (lf 1007731))) (node (node (lf 1288063580368977934) (lf 1135014321366990912) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 565315) (lf 9371810779537410097204) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 891813891691561016) (lf 7315693605) (lf 7315693605)) (node (lf 3277079) (lf 6789077440436839301140) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3277145) (lf 8707836062781040951318) (lf 1089541)) (node (lf 90673421184014633310388236) (lf 9371720692151699734552) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854107422429315212) (lf 1130484879457419272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007367613317292) (lf 666607514862911496) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758472325) (lf 918817891968114712) (lf 8560118003799113007142) (lf 13758472325)) (node (lf 101716973740181) (lf 8855247890182446678046) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 1130504671069667342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566579) (lf 6124985642184786214924) (lf 8389566579) (lf 8389566579))) (node (node (lf 14429659287) (lf 1144021519279570988) (lf 8707836081472738623544) (lf 14429659287)) (node (lf 1564843) (lf 9371909854331165917228) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 1044925283906158628) (lf 17114587351) (lf 17114587351)) (node (lf 8523800687) (lf 7969669057857863204878) (lf 8523800687) (lf 8523800687))) (node (node (lf 303139) (lf 1135019269370642508) (lf 303139) (lf 303139)) (node (lf 12027736550504854511682) (lf 9298167918430513791028) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986815079) (lf 936856485035114564) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 7231871355800711905300) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 972867685371478052) (lf 13221601413)) (node (lf 61026184060943) (lf 9297969744653746339864) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412365) (lf 972862740790706184) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058031) (lf 6789140484234552836104) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745353871) (lf 1144003925751349272) (lf 9076843010646034153510) (lf 11745353871)) (node (lf 9002857885867424645268) (lf 1080950779504345118) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 1130494775867523092) (lf 6510288983) (lf 6510288983)) (node (lf 1684415537856004182) (lf 9002749775282748817420) (lf 1684415537856004182) (lf 1684415537856004182))) (node (node (lf 48932092846101) (lf 864790088998453300) (lf 7969930297422576746566) (lf 48932092846101)) (node (lf 499765) (lf 864786791201767470) (lf 499765) (lf 499765)) (node (lf 876645) (lf 1130522264866586662) (lf 876645) (lf 876645)) (node (lf 7584096321) (lf 8560036925811680657422) (lf 7584096321) (lf 7584096321))) (node (node (lf 1026915284114751620) (lf 1008923970718318659) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564253833) (lf 8265105220901695832128) (lf 14564253833) (lf 14564253833)) (node (lf 16577781927) (lf 1130533262130511942) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 7674674278363839266836) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 3211639) (lf 7969876235535350530084) (lf 10134560903)) (node (lf 3288719405) (lf 1008889885857792024) (lf 3288719405) (lf 3288719405)) (node (lf 1843409) (lf 698140415009931276) (lf 1843409) (lf 1843409)) (node (lf 62129856913489) (lf 1044909887320358920) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5570207763) (lf 963857187447791646) (lf 936857579513495600) (lf 5570207763)) (node (lf 1107986675349635222) (lf 8264925065921484406828) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1827037) (lf 1062934734143586324) (lf 1827037) (lf 1827037)) (node (lf 16577896633) (lf 7231952416195958210572) (lf 16577896633) (lf 16577896633))) (node (node (lf 101715094446217) (lf 1144021519816441908) (lf 8781713142954398154832) (lf 101715094446217)) (node (lf 8523341871) (lf 8265105211006091182126) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 114359611818032) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 8560172033800502018062) (lf 3178761) (lf 3178761))) (node (node (lf 7046832167) (lf 1144037461594194016) (lf 7046832167) (lf 7046832167)) (node (lf 1044953874766020744) (lf 9371909871923351961676) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16040943819) (lf 1044953871208480856) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 6125057705276382412822) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 7969822184643240591382) (lf 1335429)) (node (lf 11745452171) (lf 8855148807692109463576) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386380) (lf 9298239994716249522262) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104396091597) (lf 1130538762238869612) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9597722763) (lf 13086867491) (lf 8781695104366632828964) (lf 9597722763)) (node (lf 1482805) (lf 9297933719155262193694) (lf 1482805) (lf 1482805)) (node (lf 1531272257321074708) (lf 1071941932861472780) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 132507124990184) (lf 9076861008551869251592) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1237015) (lf 94568939372588) (lf 7674728341350577111096) (lf 1237015)) (node (lf 516147) (lf 8265060173910305767468) (lf 516147) (lf 516147)) (node (lf 6510338127) (lf 90170355744804) (lf 6510338127) (lf 6510338127)) (node (lf 2056435) (lf 8781695091172493295628) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777367054) (lf 112161125417036) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 9298077846437966217268) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 972878684984377400) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 6125057704176870785044) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 6789149506826970382372) (lf 4630585349)) (node (lf 95119232770189) (lf 783709903281045528) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806791) (lf 747682759421771784) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574767) (lf 8707529810309797806088) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171471) (lf 107212584894488) (lf 8560172046994641551398) (lf 1171471)) (node (lf 103916265447573) (lf 864777995108745246) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 1130512367651176462) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936101522781798452) (lf 7674512144379207122956) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429708439) (lf 878307492130979886) (lf 9076861034940148318264) (lf 14429708439)) (node (lf 1466523) (lf 9298239971626505338924) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 1107975678689460260) (lf 1843297) (lf 1843297)) (node (lf 1148555360443547838) (lf 6789140487533087719438) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1351843) (lf 117658683621454) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 9372080995515052818484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927751) (lf 1130531062973005892) (lf 7449927751) (lf 7449927751)) (node (lf 3211559) (lf 9002758786880050085908) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7231862348606289805445) (lf 3195245) (lf 1098968476816900132) (lf 7231862348606289805445)) (node (lf 91277957943850287122169870) (lf 7896071238244798824472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513262256791076940) (lf 1062934733338279944) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1144046262788374758) (lf 8560027915313891016712) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9597722761) (lf 774706001822973982) (lf 972878680487821360) (lf 9597722761)) (node (lf 12819308695) (lf 8855401012569777553438) (lf 12819308695) (lf 12819308695)) (node (lf 1549291054346977304) (lf 882790749048438804) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 17114783987) (lf 7231871351402665394188) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560988180) (lf 107214463942708) (lf 8560262136579375169606) (lf 10330573028832560988180)) (node (lf 1024061) (lf 9298023799943902789678) (lf 1024061) (lf 1024061)) (node (lf 942183) (lf 1130533259983028262) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 936826793187737614) (lf 3187075) (lf 3187075))) (node (node (lf 6912598055) (lf 1135024764781297750) (lf 6912598055) (lf 6912598055)) (node (lf 14027366537) (lf 8855446067257749012544) (lf 14027366537) (lf 14027366537)) (node (lf 1621357445551800420) (lf 1130537660177088582) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424565) (lf 9076626827968315326484) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3342711) (lf 7674737337554715590692) (lf 11208351879)) (node (lf 7583703087) (lf 8265105198911463276568) (lf 7583703087) (lf 7583703087)) (node (lf 712787) (lf 85221546786828) (lf 712787) (lf 712787)) (node (lf 62129856716849) (lf 8560117987306438590472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 1080971123556745246) (lf 1071965570347876400) (lf 14161207443)) (node (lf 4362543157) (lf 7527082324569524437036) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 1130537656821645332) (lf 1810587) (lf 1810587)) (node (lf 16443580633) (lf 8707691942095406694412) (lf 16443580633) (lf 16443580633))) (node (node (lf 7969822186296669536392) (lf 107215269249088) (lf 9076843038133824847960) (lf 7969822186296669536392)) (node (lf 17114341567) (lf 8855446057362144362542) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 127553751547952) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 8560181040999756775438) (lf 3326217) (lf 3326217))) (node (node (lf 3825606693) (lf 1135039055815114819) (lf 3825606693) (lf 3825606693)) (node (lf 5302214667) (lf 9298239989218691383372) (lf 5302214667) (lf 5302214667)) (node (lf 68727060930637) (lf 1130534362850115672) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162439) (lf 7305649325995941199894) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 7674728322658879438870) (lf 1335431)) (node (lf 59926403964941) (lf 6641602569237720039448) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 9372026976508780085344) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 1130538762775740532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3020005387) (lf 774702703288090648) (lf 828753594659766310) (lf 3020005387)) (node (lf 31339638464533) (lf 783713201815928862) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 698139315632504846) (lf 1761367) (lf 1761367)) (node (lf 132506990739664) (lf 6789041407241773760524) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 47830433718279) (lf 1008900885470511148) (lf 7674737348549831868472) (lf 47830433718279)) (node (lf 1007659) (lf 963864884029276204) (lf 1007659) (lf 1007659)) (node (lf 8523604055) (lf 882795697320525860) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675347516) (lf 6789068429939049660430) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12953313433) (lf 1008918477656555596) (lf 12953313433) (lf 12953313433)) (node (lf 1613893) (lf 1080962874132250676) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1062950677531951160) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 7305649324896429572116) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 7969741127546529169444) (lf 4630683653)) (node (lf 846771849111306380) (lf 9297942723055982067736) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 43435743043599) (lf 828747552714588168) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438291535) (lf 6789077433839769534472) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 43433863667727) (lf 1008889885857701912) (lf 8560181054193896308774) (lf 43433863667727)) (node (lf 103915996881045) (lf 9298023791147809767454) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 1130531059349127182) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 6125057699778824273932) (lf 16980549861) (lf 16980549861))) (node (node (lf 13745439023113) (lf 963865988708352046) (lf 9076689904751377694788) (lf 13745439023113)) (node (lf 2056347) (lf 7527082325669036064814) (lf 2056347) (lf 2056347)) (node (lf 1585320401457315920) (lf 1130504672680280102) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8523849825) (lf 7969732108252646506510) (lf 8523849825) (lf 8523849825))) (node (node (lf 1351717) (lf 123158389325902) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 8855355995265201438784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 1130534361507938372) (lf 16040927463) (lf 16040927463)) (node (lf 3391789) (lf 936830091722620948) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3162479) (lf 7674674287159932289060) (lf 2617319431)) (node (lf 131403384971407) (lf 9371810764144247308312) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513271053890756684) (lf 1098963530357309448) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1144046262788341934) (lf 6789149491433807593480) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1712271) (lf 810737553727979550) (lf 1098979471933243440) (lf 1712271)) (node (lf 12013854871) (lf 9298167906335885885470) (lf 12013854871) (lf 12013854871)) (node (lf 14564384921) (lf 936833944576983060) (lf 14564384921) (lf 14564384921)) (node (lf 17114783959) (lf 8560036924712169029644) (lf 17114783959) (lf 17114783959))) (node (node (lf 119307280507029) (lf 1008913530995081268) (lf 9076861042636729712710) (lf 119307280507029)) (node (lf 12685058221) (lf 8265060175009817395246) (lf 12685058221) (lf 12685058221)) (node (lf 942115) (lf 1130537658029604902) (lf 942115) (lf 942115)) (node (lf 3293443) (lf 1071934784022118414) (lf 3293443) (lf 3293443))) (node (node (lf 127005338427527) (lf 1144031961552699459) (lf 127005338427527) (lf 127005338427527)) (node (lf 15638143185) (lf 9372026958916594040896) (lf 15638143185) (lf 15638143185)) (node (lf 16175145189) (lf 1062963871671484496) (lf 16175145189) (lf 16175145189)) (node (lf 3391803) (lf 7969885233938512265236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 8781541981979301953572) (lf 13356032135)) (node (lf 62126769446957) (lf 8855446045267516456984) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 882790748511567884) (lf 14430134419) (lf 14430134419)) (node (lf 7584194641) (lf 7674737322161552801800) (lf 7584194641) (lf 7584194641))) (node (node (lf 3556974613) (lf 1144003926154002462) (lf 1062963868517138480) (lf 3556974613)) (node (lf 1405158271937314840) (lf 8855247897879028072492) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1826971) (lf 828747553654112278) (lf 1826971) (lf 1826971)) (node (lf 135256306680024) (lf 8781532961585907662860) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 4093812749) (lf 1008911880586788928) (lf 9076870070726705397868) (lf 4093812749)) (node (lf 12819226783) (lf 9372026949020989390894) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 130852286480432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162383) (lf 8781587005880947834894) (lf 3162383) (lf 3162383))) (node (node (lf 7046897701) (lf 1144046255204073539) (lf 7046897701) (lf 7046897701)) (node (lf 1053954476615417994) (lf 1080981565829988430) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 1130533264412213352) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293511) (lf 9076536757075279380502) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 891795194289455126) (lf 286725)) (node (lf 7046897673) (lf 6346391613663047041048) (lf 7046897673) (lf 7046897673)) (node (lf 42336231399437) (lf 1144037459110920270) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 1108013062084804712) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1188963496369373188) (lf 3539325) (lf 8781587017975575740452) (lf 1188963496369373188)) (node (lf 7717953587) (lf 9372080980121890029592) (lf 7717953587) (lf 7717953587)) (node (lf 7852417093) (lf 1130517865075179532) (lf 7852417093) (lf 7852417093)) (node (lf 62129454063665) (lf 8560226073697495678984) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190661) (lf 878297596391964716) (lf 1062968266563715120) (lf 99516071190661)) (node (lf 1515673) (lf 7896071249239915102252) (lf 1515673) (lf 1515673)) (node (lf 1663131) (lf 1130522263792844822) (lf 1663131) (lf 1663131)) (node (lf 134155989614776) (lf 7969930265536739541004) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 156134677839884) (lf 1080971125838446656) (lf 156134677839884) (lf 156134677839884)) (node (lf 11806208975238779568176) (lf 8265006135112823734324) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 138005219033136) (lf 7047258149) (lf 7047258149)) (node (lf 3326223) (lf 8781695092272004923406) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3408215) (lf 8781587010278994346006) (lf 1335443)) (node (lf 59926403915789) (lf 8264916047727113371672) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 1130480481410842632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 8707502788712033533960) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472331) (lf 864780748853870616) (lf 1044926379994775590) (lf 13758472331)) (node (lf 93091568025196665124454420) (lf 7084360459103108497438) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 47834326425623) (lf 85221681004558) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662515) (lf 8781289767206029213708) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879251) (lf 1135014320024813612) (lf 8707800052675719594040) (lf 118207768879251)) (node (lf 1548443) (lf 8265105209906579554348) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 936838892849070116) (lf 15101321431) (lf 15101321431)) (node (lf 1139548160517701820) (lf 6789077437138304417806) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15101075609) (lf 1080976073842098252) (lf 15101075609) (lf 15101075609)) (node (lf 13758931077) (lf 9298122882434240004148) (lf 13758931077) (lf 13758931077)) (node (lf 15369543845) (lf 1130538758749208632) (lf 15369543845) (lf 15369543845)) (node (lf 3473695) (lf 9002749779680795328532) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 882795691481890852) (lf 13221568645)) (node (lf 1433647) (lf 7896017195049270280216) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 1130512367248523272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735787) (lf 9076473698983914684424) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961593105864873598982) (lf 1134996726496591896) (lf 8560262118987189125158) (lf 9961593105864873598982)) (node (lf 9002857885867424759956) (lf 9298077834343338311710) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 1130537656418992142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 7674584201973245181964) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846103) (lf 1135002771931029550) (lf 8707908145663846449220) (lf 48932092846103)) (node (lf 532541) (lf 9297969756748374245422) (lf 532541) (lf 532541)) (node (lf 15101272273) (lf 936839992360697894) (lf 15101272273) (lf 15101272273)) (node (lf 8389533793) (lf 747675606690611214) (lf 8389533793) (lf 8389533793))) (node (node (lf 125906229502117) (lf 138551552344142) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638077639) (lf 1080969471202017344) (lf 15638077639) (lf 15638077639)) (node (lf 16040911047) (lf 1044943975603830854) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 1098959680723877908) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764917767) (lf 3195253) (lf 9076626836764408348708) (lf 4764917767)) (node (lf 1071952929991475342) (lf 9298077831044803428376) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206733) (lf 1130481581190922252) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946257) (lf 828737101985349640) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114358739894408) (lf 918821190502998046) (lf 1062957271447273520) (lf 114358739894408)) (node (lf 855785096216887446) (lf 7084333445201925619756) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 778323) (lf 1044920335634071572) (lf 778323) (lf 778323)) (node (lf 17114783959) (lf 972854491231944716) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268876937) (lf 1135014320561684532) (lf 8707908152260916215888) (lf 10268876937)) (node (lf 4362592287) (lf 1080959575597367342) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 138001863180336) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 7305793436785970806798) (lf 3482023) (lf 3482023))) (node (node (lf 7046750245) (lf 1135030262339436640) (lf 7046750245) (lf 7046750245)) (node (lf 972891882010476680) (lf 8265105227498765598796) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7449976939) (lf 1098992668690514000) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 8707836061681529323540) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1107967979624464406) (lf 1106053)) (node (lf 11745468587) (lf 7526983234382605828120) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 8855446079352376918102) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 1099008061853302892) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1253513) (lf 3506559) (lf 8707836070477622345764) (lf 1253513)) (node (lf 1466515) (lf 7895981169550786134046) (lf 1466515) (lf 1466515)) (node (lf 7852466197) (lf 1130531059214909452) (lf 7852466197) (lf 7852466197)) (node (lf 132507192074449) (lf 8560262102494514708488) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 810731505810817156) (lf 918828887084204067) (lf 1071984262045827120) (lf 810731505810817156)) (node (lf 516157) (lf 9371810775139363586092) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 1130534358420930582) (lf 16980353229) (lf 16980353229)) (node (lf 1007723) (lf 9002947933666353479692) (lf 1007723) (lf 1007723))) (node (node (lf 1288081172555022350) (lf 1144019869408149568) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 581699) (lf 7896125296833490157620) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1130512370469748792) (lf 7852564549) (lf 7852564549)) (node (lf 3326231) (lf 7231799298206673846292) (lf 3326231) (lf 3326231)))) (node (node (node (lf 872488965) (lf 3342681) (lf 9076843001849941131286) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 6641611576436974796824) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 698140414741495816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 6789068426640514777096) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 918841536568459288) (lf 7305793449980110340134) (lf 13758734477)) (node (lf 99517816152213) (lf 9297969747952281223198) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 882790748645785614) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566565) (lf 666609713886167052) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546515) (lf 810743594935025710) (lf 8781623057767711047736) (lf 10671546515)) (node (lf 1564827) (lf 8855446056262632734764) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 1062939682415673380) (lf 14967038111) (lf 14967038111)) (node (lf 115457101795695841518534718) (lf 9076473702282449567758) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 319523) (lf 1144026466477916236) (lf 319523) (lf 319523)) (node (lf 12027664488512300269574) (lf 9371954894725486215220) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274567) (lf 1130517868833275972) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 7674593213570546450452) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3260777) (lf 1044925280483147812) (lf 11074183301)) (node (lf 61026049777679) (lf 9371756720948718764056) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434573) (lf 1130522262853320712) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735727) (lf 7305649318299359805448) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938911371) (lf 1143997876692082712) (lf 9076861025044543668262) (lf 96217938911371)) (node (lf 12416606375) (lf 1134993975838097438) (lf 12416606375) (lf 12416606375)) (node (lf 5973401625) (lf 85222083657748) (lf 5973401625) (lf 5973401625)) (node (lf 1684411689229664342) (lf 9076536751577721241612) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 48932092846089) (lf 878307492533633076) (lf 8560226107782356140102) (lf 48932092846089)) (node (lf 8389107765) (lf 7896071250339426730030) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 1044926383417786406) (lf 942181) (lf 942181)) (node (lf 1729451534465237056) (lf 8781397854696597929998) (lf 1729451534465237056) (lf 1729451534465237056))) (node (node (lf 1026919682161262724) (lf 1008923977362178134) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15637995657) (lf 8855401031261475225664) (lf 15637995657) (lf 15637995657)) (node (lf 15503777959) (lf 1071965573368102982) (lf 15503777959) (lf 15503777959)) (node (lf 3309873) (lf 7969822183543728963604) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 8560172045895129923620) (lf 11208302727)) (node (lf 35737416622125) (lf 1080947480969461784) (lf 35737416622125) (lf 35737416622125)) (node (lf 1974481) (lf 738675560435449868) (lf 1974481) (lf 1974481)) (node (lf 62129856913457) (lf 1062924286098276360) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 1008893184392585246) (lf 972886377069330480) (lf 10134659219)) (node (lf 1107989974287171734) (lf 8855220876281263800364) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810643) (lf 1130533258775068692) (lf 1810643) (lf 1810643)) (node (lf 16577798361) (lf 7305739392490930634764) (lf 16577798361) (lf 16577798361))) (node (node (lf 119309428007061) (lf 918839882200645667) (lf 9076861048134287851600) (lf 119309428007061)) (node (lf 8523341855) (lf 8855401021365870575662) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 138002668585008) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 8707745986390446866446) (lf 3211529) (lf 3211529))) (node (node (lf 3825524745) (lf 1144037459110920259) (lf 3825524745) (lf 3825524745)) (node (lf 1044953874766004360) (lf 8855446073854818779212) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16040943787) (lf 1130531064315183192) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 738672805482364950) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 8560117995003019984918) (lf 1597573)) (node (lf 15772016811) (lf 9297870665461944008728) (lf 15772016811) (lf 15772016811)) (node (lf 12249124496039062568972) (lf 9372026971011221946454) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104396091565) (lf 1099009161364930670) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476787339) (lf 131954482479139) (lf 9003056033251550101540) (lf 11476787339)) (node (lf 31339638579237) (lf 9371720695450234617886) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531287650886631444) (lf 1130534357749841932) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 1085498367919587536) (lf 6051171644292049518604) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 17044108140563) (lf 107213927071788) (lf 8560172056890246201400) (lf 17044108140563)) (node (lf 516139) (lf 8855355984270085161004) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 137999715532836) (lf 8523620447) (lf 8523620447)) (node (lf 2056427) (lf 9076861010750892507148) (lf 2056427) (lf 2056427))) (node (node (lf 10671546511) (lf 112155421147203) (lf 10671546511) (lf 10671546511)) (node (lf 1630403) (lf 9371864822732938641460) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1130522266074546232) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 738671705970737172) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 7231871364596804927524) (lf 1409392645)) (node (lf 130303739125925) (lf 7895990173451506008088) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523106831) (lf 1130494775062216712) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856700463) (lf 8781316786604770230280) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 25840603750411) (lf 963853888912646168) (lf 9002893904764476096550) (lf 25840603750411)) (node (lf 101716973625493) (lf 7896071241543333707806) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 936833944174329870) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549875) (lf 6051207673089068548108) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429642887) (lf 918829992434565166) (lf 7674737355146901635140) (lf 14429642887)) (node (lf 2056371) (lf 9372026947921477763116) (lf 2056371) (lf 2056371)) (node (lf 6510338137) (lf 91269867372582) (lf 6510338137) (lf 6510338137)) (node (lf 1148555359906676926) (lf 7231862345302922264590) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1368227) (lf 117653516173379) (lf 1368227) (lf 1368227)) (node (lf 15503909063) (lf 918839882334961728) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 1062957274601717828) (lf 7986798663) (lf 7986798663)) (node (lf 3227943) (lf 828743699055116308) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3244397) (lf 1107975676205858852) (lf 1105927)) (node (lf 91277957943849737030778894) (lf 8265006119719660945432) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513271052884099148) (lf 1130533257969762312) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 9372026984762366017710) (lf 8707601867903835865096) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1171597) (lf 878296495940796446) (lf 1044936275599491120) (lf 1171597)) (node (lf 12416508055) (lf 9298122870339612098590) (lf 12416508055) (lf 12416508055)) (node (lf 15101272279) (lf 891797948303196180) (lf 15101272279) (lf 15101272279)) (node (lf 16577880279) (lf 7305658327697637818380) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330573028832560988168) (lf 963869287243235380) (lf 8707836089169320017990) (lf 10330573028832560988168)) (node (lf 12953559221) (lf 9371810776238875213870) (lf 12953559221) (lf 12953559221)) (node (lf 843811) (lf 1071947981182058534) (lf 843811) (lf 843811)) (node (lf 3195139) (lf 972855590743572494) (lf 3195139) (lf 3195139))) (node (node (lf 10847144907794593103878) (lf 1135024762163740739) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638143173) (lf 9298167925027583557696) (lf 15638143173) (lf 15638143173)) (node (lf 16175145191) (lf 1130522267685158992) (lf 16175145191) (lf 16175145191)) (node (lf 3506485) (lf 7305793440084505690132) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 7969885242734605287460) (lf 13355835527)) (node (lf 62126769446959) (lf 8855401009271242670104) (lf 62126769446959) (lf 62126769446959)) (node (lf 942163) (lf 137998104920076) (lf 942163) (lf 942163)) (node (lf 7584194665) (lf 8707691939896383438856) (lf 7584194665) (lf 7584194665))) (node (node (lf 7748434236364146507923) (lf 1134996726899245086) (lf 1107994367903711280) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 810742496161595436) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 1130538756333289492) (lf 1827027) (lf 1827027)) (node (lf 16443580601) (lf 7305793435686459179020) (lf 16443580601) (lf 16443580601))) (node (node (lf 1302683) (lf 963875884313002048) (lf 9076861052532334362712) (lf 1302683)) (node (lf 1564847) (lf 9298167915131978907694) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 138004279394352) (lf 1925283) (lf 1925283)) (node (lf 3195149) (lf 9076689875064563744782) (lf 3195149) (lf 3195149))) (node (node (lf 3288637449) (lf 1135039060579942512) (lf 3288637449) (lf 3288637449)) (node (lf 15772262603) (lf 9372026965513663807564) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 1130537661385048152) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211591) (lf 7674584207470803320854) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 7674737329858134196246) (lf 1597575)) (node (lf 26941055082509) (lf 7084324427007554584600) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 9372081019704308629600) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 8707493781512778776584) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3020005381) (lf 810737553325326360) (lf 882796790993518630) (lf 3020005381)) (node (lf 64325255864357) (lf 8264925058224903012382) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 738675560569667598) (lf 65426915254343) (lf 65426915254343)) (node (lf 1990771) (lf 7231763265011608305676) (lf 1990771) (lf 1990771))) (node (node (lf 84023517438318590189256710) (lf 1008900880973979692) (lf 7969885253729721565240) (lf 84023517438318590189256710)) (node (lf 11585104751533025017898) (lf 1008900880974069804) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6376054815) (lf 1130511269615927332) (lf 6376054815) (lf 6376054815)) (node (lf 139104664527069) (lf 7231790287708884205582) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1581215) (lf 1008918473160097859) (lf 1581215) (lf 1581215)) (node (lf 6778626117) (lf 1135006070466002996) (lf 6778626117) (lf 6778626117)) (node (lf 15906676933) (lf 1130533261190987832) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 7674584206371291693076) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 8560036937906308562980) (lf 4630814725)) (node (lf 1062952877763674276) (lf 9371729699350954491928) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 52232104501263) (lf 1130504670667014152) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826438291503) (lf 7305586267904576503816) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961448981879698046982) (lf 1008913529116033048) (lf 7969930279830390702118) (lf 9961448981879698046982)) (node (lf 134702859460757) (lf 9371810767442782191646) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061571270) (lf 1062934733740933134) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 738667307924226060) (lf 16980549813) (lf 16980549813))) (node (node (lf 31337759301653) (lf 1008901980485435427) (lf 7969930296323065118788) (lf 31337759301653)) (node (lf 9224227824150015983770) (lf 810743595673223214) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321433) (lf 882796796832153638) (lf 15101321433) (lf 15101321433)) (node (lf 8523849793) (lf 8560027918612425900046) (lf 8523849793) (lf 8523849793))) (node (node (lf 3557138469) (lf 131948912164899) (lf 3557138469) (lf 3557138469)) (node (lf 14564253893) (lf 9298077853035035983936) (lf 14564253893) (lf 14564253893)) (node (lf 16577798375) (lf 1130537660042870852) (lf 16577798375) (lf 16577798375)) (node (lf 3457325) (lf 972858889278455828) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764803079) (lf 3244399) (lf 7969822192339821985828) (lf 4764803079)) (node (lf 131404458746023) (lf 918817892102406168) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101206733) (lf 1130537656016338952) (lf 15101206733) (lf 15101206733)) (node (lf 1144045712696983726) (lf 7674593206973476683784) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1155209) (lf 810734798842003486) (lf 891820483057057840) (lf 1155209)) (node (lf 16577355943) (lf 9371954882630858309662) (lf 16577355943) (lf 16577355943)) (node (lf 14564384921) (lf 936830094608564244) (lf 14564384921) (lf 14564384921)) (node (lf 2089207) (lf 828739301008605196) (lf 2089207) (lf 2089207))) (node (node (lf 10268893321) (lf 1080962874132160564) (lf 8560262142076933308496) (lf 10268893321)) (node (lf 16980091061) (lf 8855355985369596788782) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 1130538757541249062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 7231952417295469838350) (lf 3318163) (lf 3318163))) (node (node (lf 1035923583015338118) (lf 1144031966183538774) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564335753) (lf 9372081002112122585152) (lf 14564335753) (lf 14564335753)) (node (lf 16175145189) (lf 1062963869524000848) (lf 16175145189) (lf 16175145189)) (node (lf 3473723) (lf 7969930269934786052116) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 9076689887159191650340) (lf 7305658333200028598407)) (node (lf 7583834161) (lf 9298167903037351002136) (lf 7583834161) (lf 7583834161)) (node (lf 16309182611) (lf 1130511268005314572) (lf 16309182611) (lf 16309182611)) (node (lf 7584194609) (lf 7969885227341442498568) (lf 7584194609) (lf 7584194609))) (node (node (lf 204821) (lf 1144001175226966046) (lf 1071971067906097200) (lf 204821)) (node (lf 12953526453) (lf 9297969755648862617644) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 882790749182656534) (lf 1728715) (lf 1728715)) (node (lf 135256306679992) (lf 7674737324360576057356) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 156134677839884) (lf 1008911876090257472) (lf 9076897092324469669996) (lf 156134677839884)) (node (lf 17114325167) (lf 9372080992216517935150) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 138004682096688) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 9002947934765865107470) (lf 3211535) (lf 3211535))) (node (node (lf 7046733833) (lf 1144046259834699888) (lf 7046733833) (lf 7046733833)) (node (lf 1679437) (lf 1135024762163740750) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630988) (lf 1071984265065775208) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3342663) (lf 7674593214670058078230) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90119) (lf 3539277) (lf 936831191234248726) (lf 90119)) (node (lf 10920940896786848202788) (lf 6420178589958019465240) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 59928820162629) (lf 1135039055815114830) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 1130538761970434152) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1122439) (lf 3359103) (lf 9002947946860493013028) (lf 1122439)) (node (lf 1482931) (lf 6420241643651337650206) (lf 1482931) (lf 1482931)) (node (lf 5570600981) (lf 972862741059141644) (lf 5570600981) (lf 5570600981)) (node (lf 7583965233) (lf 8707800026287440527368) (lf 7583965233) (lf 7583965233))) (node (node (lf 810731505810817156) (lf 810742495423397932) (lf 1071975465952673840) (lf 810731505810817156)) (node (lf 12953526453) (lf 8265006130714777223212) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 1044920335768289302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 8560226075896518934540) (lf 1024123) (lf 1024123))) (node (node (lf 1302559) (lf 1135012670153392192) (lf 1302559) (lf 1302559)) (node (lf 12953559225) (lf 8855301945472603127860) (lf 12953559225) (lf 12953559225)) (node (lf 7852630117) (lf 882806692436803640) (lf 7852630117) (lf 7852630117)) (node (lf 3162391) (lf 9076861011850404134926) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3424599) (lf 9076734915458884042774) (lf 1597587)) (node (lf 90671650296583557193433100) (lf 8855211858086892765208) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707800064226900869260) (lf 698136016694919176) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368015970476) (lf 5534689829625983565832) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552835723) (lf 864774695835664408) (lf 7231952430489609371686) (lf 112711552835723)) (node (lf 93091568025198314593222676) (lf 7896017198347805163550) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003799) (lf 137998239137806) (lf 65426781003799) (lf 65426781003799)) (node (lf 9224480056519836713138) (lf 5534689831825006821388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893319) (lf 1144008874291871788) (lf 8781587028970692018232) (lf 10268893319)) (node (lf 2056381) (lf 8855401020266358947884) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 1130517866685792292) (lf 17114603743) (lf 17114603743)) (node (lf 9335178535360133824700) (lf 7231799294908138962958) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1843393) (lf 1135019267223158860) (lf 1843393) (lf 1843393)) (node (lf 1026932878448541828) (lf 9371909858729212428340) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 891820488761327684) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 9076536755975767752724) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 891802890870849572) (lf 10000375941)) (node (lf 26941189316623) (lf 8264952076524132401176) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 936833943771676680) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090799) (lf 6125057697579801018376) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745222795) (lf 1134990677303123992) (lf 8707836071577133973542) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 9371864810638310735902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 738675560972320788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260759) (lf 7969732107153134878732) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 31337759285257) (lf 1144009973803499566) (lf 8781695121958818873412) (lf 31337759285257)) (node (lf 8389140541) (lf 9371756733043346669614) (lf 8389140541) (lf 8389140541)) (node (lf 1013431976714764496) (lf 1130517866820010022) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 8389533761) (lf 7305658328797149446158) (lf 8389533761) (lf 8389533761))) (node (node (lf 810742502000967812) (lf 139646433083459) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027382921) (lf 1135012667535769664) (lf 14027382921) (lf 14027382921)) (node (lf 16040911015) (lf 1130531063107223622) (lf 16040911015) (lf 16040911015)) (node (lf 3522863) (lf 1107966880112836628) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 7305793448880598712356) (lf 4765048839)) (node (lf 1071961176664260750) (lf 9371864807339775852568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16174948557) (lf 698139315498287116) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946225) (lf 936823494652854280) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1204243) (lf 86866653634590) (lf 1071964470836232240) (lf 1204243)) (node (lf 1107989974287270054) (lf 7527055302971760164908) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 680011) (lf 1044916485665652756) (lf 680011) (lf 680011)) (node (lf 16577896681) (lf 1044912086343614476) (lf 16577896681) (lf 16577896681))) (node (node (lf 12416393365) (lf 1144013272338382900) (lf 8781695128555888640080) (lf 12416393365)) (node (lf 8523358271) (lf 1135002771931119662) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 108862053597232) (lf 1876131) (lf 1876131)) (node (lf 3514795) (lf 7674728318260832927758) (lf 3514795) (lf 3514795))) (node (node (lf 3825606695) (lf 1135030259721961539) (lf 3825606695) (lf 3825606695)) (node (lf 1044949476048404616) (lf 8855401037858544992332) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040960235) (lf 1130537660848177232) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 8781623037976501747732) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 7305739397988488773654) (lf 1138821)) (node (lf 11611234443) (lf 7895918115857467949080) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 9298167937122211463254) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057823949) (lf 1130537662727225452) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1006739467) (lf 3211649) (lf 9076770951952484466724) (lf 1006739467)) (node (lf 1990835) (lf 8264916051025648255006) (lf 1990835) (lf 1990835)) (node (lf 7852302357) (lf 1062934733606715404) (lf 7852302357) (lf 7852302357)) (node (lf 132507057856721) (lf 8707836055084459556872) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 98966046916740) (lf 918828892922937388) (lf 1108015258624950320) (lf 98966046916740)) (node (lf 499755) (lf 918828887218683948) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 1130537656955863062) (lf 1826911) (lf 1826911)) (node (lf 2072827) (lf 8560262104693537964044) (lf 2072827) (lf 2072827))) (node (node (lf 1288081174635470870) (lf 1144019866924638272) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 614467) (lf 8265060178308352278580) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 936849887965347896) (lf 7852564517) (lf 7852564517)) (node (lf 3408153) (lf 7674521155976508391444) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 9076861016248450646038) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 7084333434206809341976) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523139655) (lf 738675560167014408) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826572574827) (lf 7674512142180183867400) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552835717) (lf 89620398850072) (lf 7674728331454972461094) (lf 112711552835717)) (node (lf 134702322573461) (lf 9371756724247253647390) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 1130511268139532302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566517) (lf 6789068428839538032652) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642899) (lf 864786796906020910) (lf 9076770962947600744504) (lf 14429642899)) (node (lf 2056383) (lf 9298167914032467279916) (lf 2056383) (lf 2056383)) (node (lf 17114587295) (lf 1071946881670430756) (lf 17114587295) (lf 17114587295)) (node (lf 1148555360443678942) (lf 6125057700878335901710) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 352291) (lf 1144026463994478659) (lf 352291) (lf 352291)) (node (lf 12027736546106338197510) (lf 9298239976024551850036) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274535) (lf 1130522266879852612) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 7969741118750436147220) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 1062939679261065252) (lf 13221666949)) (node (lf 91276186993368266130636814) (lf 7527136356769936703512) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192783) (lf 1044920334828765192) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485231) (lf 7674584199774221926408) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96217938911367) (lf 1144021517937393688) (lf 882806686598234160) (lf 96217938911367)) (node (lf 12416606359) (lf 1144001175227056158) (lf 12416606359) (lf 12416606359)) (node (lf 53332287348761) (lf 137998641790996) (lf 53332287348761) (lf 53332287348761)) (node (lf 1684415537855905878) (lf 747674507178983436) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 10330428896601853558792) (lf 918833285130903604) (lf 9002947965552190685254) (lf 10330428896601853558792)) (node (lf 499757) (lf 8265006131814288850990) (lf 499757) (lf 499757)) (node (lf 827459) (lf 1130531060959739942) (lf 827459) (lf 827459)) (node (lf 1729450434148171840) (lf 882783596853985294) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 8412526040113556504708) (lf 1080981565829988419) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564335813) (lf 9298122889031309770816) (lf 14564335813) (lf 14564335813)) (node (lf 9076870068535266164902) (lf 1130534361642156102) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326257) (lf 8707691946493453205524) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13355786375) (lf 3277175) (lf 8781532974780047196196) (lf 13355786375)) (node (lf 62125695688749) (lf 1134990677303214104) (lf 62125695688749) (lf 62125695688749)) (node (lf 16175079633) (lf 747682759690207244) (lf 16175079633) (lf 16175079633)) (node (lf 7584211025) (lf 7674674271766769500168) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013707411) (lf 1008913529518686238) (lf 1044943972181000240) (lf 12013707411)) (node (lf 1107989973884518550) (lf 9371729710346070769708) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1810635) (lf 1071941933398343700) (lf 1810635) (lf 1810635)) (node (lf 16577798329) (lf 7674674273965792755724) (lf 16577798329) (lf 16577798329))) (node (node (lf 12416393353) (lf 918841539252813888) (lf 9076870055333542608976) (lf 12416393353)) (node (lf 1581247) (lf 9298122879135705120814) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 118757658394672) (lf 1892515) (lf 1892515)) (node (lf 3227913) (lf 8781532962685419290638) (lf 3227913) (lf 3227913))) (node (node (lf 7046897703) (lf 1144037463741677664) (lf 7046897703) (lf 7046897703)) (node (lf 1663051) (lf 9298167931624653324364) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1062968269717995608) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293509) (lf 6789140491931134230550) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3260753) (lf 9076626829067826954262) (lf 1138823)) (node (lf 8633859947400709554314) (lf 9371657641756916432920) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 9372081014206750490710) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 1130537662861443182) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7453250302387237781643) (lf 734173610880778264) (lf 9076843009546522525732) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 6641611579735509680158) (lf 31339638579221) (lf 31339638579221)) (node (lf 1531287650483863572) (lf 1098963530625744908) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 132507124990160) (lf 6124958620587021942796) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 47830433718291) (lf 963864884029186092) (lf 8707746009480191049784) (lf 47830433718291)) (node (lf 1007679) (lf 9298077842039919706156) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 828752501791981604) (lf 6510338079) (lf 6510338079)) (node (lf 2072701) (lf 6051198666989325418510) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140077751713934) (lf 112163272900684) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 963869282075787316) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1044936279022436408) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 6789140490831622602772) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 7305658340891777351716) (lf 2483134469)) (node (lf 130304812884133) (lf 8264925054926368129048) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784527) (lf 85221278351368) (lf 52232238784527) (lf 52232238784527)) (node (lf 69826438324303) (lf 6051207670890045292552) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 43432789794827) (lf 963859940656201752) (lf 7674737338654227218470) (lf 43432789794827)) (node (lf 134702591025317) (lf 8265006123018195828766) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1130517865209397262) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662517) (lf 7305586270103599759372) (lf 16443662517) (lf 16443662517))) (node (node (lf 7895918115861830975622) (lf 918841538044854318) (lf 7969885260326791331908) (lf 7895918115861830975622)) (node (lf 1400987) (lf 9372080991117006307372) (lf 1400987) (lf 1400987)) (node (lf 6510338129) (lf 137999849750566) (lf 6510338129) (lf 6510338129)) (node (lf 9408965512754617893054) (lf 7305649321597894688782) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400995) (lf 117660831105102) (lf 1400995) (lf 1400995)) (node (lf 14430036103) (lf 7896125303430559924288) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 1130533261996294212) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 882786895388868628) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3309933) (lf 7231952429390097743908) (lf 1006706695)) (node (lf 96218744414351) (lf 8855301930079440338968) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078771788) (lf 1071941932593037320) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1080995317913796782) (lf 9076536749378697986056) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1171593) (lf 783713199668355102) (lf 1062950674377408560) (lf 1171593)) (node (lf 16577405095) (lf 9371909846634584522782) (lf 16577405095) (lf 16577405095)) (node (lf 15101272279) (lf 891794098334777364) (lf 15101272279) (lf 15101272279)) (node (lf 2023667) (lf 7674593209172499939340) (lf 2023667) (lf 2023667))) (node (node (lf 10330573028832560971784) (lf 963869282075697204) (lf 8781623065464292442182) (lf 10330573028832560971784)) (node (lf 12953559213) (lf 918829986730311726) (lf 12953559213) (lf 12953559213)) (node (lf 942187) (lf 1130534359494672422) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 1044913185855242254) (lf 3219847) (lf 3219847))) (node (node (lf 11745419399) (lf 1135024766928781398) (lf 11745419399) (lf 11745419399)) (node (lf 14564237449) (lf 9371954901322555981888) (lf 14564237449) (lf 14564237449)) (node (lf 16175145191) (lf 1044949473161969744) (lf 16175145191) (lf 16175145191)) (node (lf 3277113) (lf 7674728321559367811092) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 8560181053094384680996) (lf 11208417415)) (node (lf 4362477613) (lf 9298122867041077215256) (lf 4362477613) (lf 4362477613)) (node (lf 679955) (lf 828747552983023628) (lf 679955) (lf 679955)) (node (lf 62129722695761) (lf 8781478916191355863048) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 1134993975838007326) (lf 972891874627551280) (lf 1220629)) (node (lf 3825639449) (lf 7896017206044386557996) (lf 3825639449) (lf 3825639449)) (node (lf 1827019) (lf 738675561106538518) (lf 1827019) (lf 1827019)) (node (lf 16443449529) (lf 7674728317161321299980) (lf 16443449529) (lf 16443449529))) (node (node (lf 1269907) (lf 963875879145463872) (lf 8781713156148537688168) (lf 1269907)) (node (lf 1564831) (lf 9371954891426951331886) (lf 1564831) (lf 1564831)) (node (lf 1990851) (lf 129752774836272) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 7969930266636251168782) (lf 3244301) (lf 3244301))) (node (node (lf 7046832165) (lf 1144046255204073507) (lf 7046832165) (lf 7046832165)) (node (lf 13758980235) (lf 9372081008709192351820) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 1130538760896692312) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227975) (lf 7969732112650693017622) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 8560181045397803286550) (lf 1204363)) (node (lf 59926672416805) (lf 7527046284777389129752) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629957) (lf 9372081028500401651824) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 6051171642093026263048) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5167751181) (lf 810731500307120152) (lf 891803990382477350) (lf 5167751181)) (node (lf 64325255864341) (lf 8855220868584682405918) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 1130493675953225742) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 7305550241306580729868) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777027746147745798) (lf 1080958479508570156) (lf 9076689898154307928120) (lf 10256777027746147745798)) (node (lf 1564861) (lf 1080958476085739564) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 891802896575283236) (lf 8523604047) (lf 8523604047)) (node (lf 1139548161054703836) (lf 7674512145478718750734) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1843359) (lf 1008918479804039244) (lf 1843359) (lf 1843359)) (node (lf 5167947781) (lf 1144013269854961716) (lf 5167947781) (lf 5167947781)) (node (lf 15906676901) (lf 1071957876786708536) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 7969732111551181389844) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 8707610890496253411364) (lf 9463472261)) (node (lf 1062944631225090188) (lf 7084360455804573614104) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197523471) (lf 882790748243132424) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 7674521149379438624776) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961593097067773902854) (lf 1080947480969371672) (lf 8560226090190170095654) (lf 9961593097067773902854)) (node (lf 134702322458773) (lf 7896125284738862252062) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 1130533258372415502) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547829) (lf 6789140486433576091660) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945346069) (lf 1008901980485607470) (lf 8560226106682844512324) (lf 48929945346069)) (node (lf 1548349) (lf 7896017207143898185774) (lf 1548349) (lf 1548349)) (node (lf 15101321425) (lf 1130511269750145062) (lf 15101321425) (lf 15101321425)) (node (lf 8523751521) (lf 8781388847497343172622) (lf 8523751521) (lf 8523751521))) (node (node (lf 29140078338053) (lf 131948912164931) (lf 29140078338053) (lf 29140078338053)) (node (lf 15637995717) (lf 9371864829330008408128) (lf 15637995717) (lf 15637995717)) (node (lf 15638257863) (lf 1130538759554515012) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 1044916484390125588) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 8560118002699601379364) (lf 1543626759)) (node (lf 131403384938639) (lf 7896125281440327368728) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 1107970729612066824) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 7969741112153366380552) (lf 1974385) (lf 1974385))) (node (node (lf 14026907785) (lf 864780749256523806) (lf 936856480001851440) (lf 14026907785)) (node (lf 16577355927) (lf 9298239963929923944478) (lf 16577355927) (lf 16577355927)) (node (lf 1843417) (lf 1130517865612050452) (lf 1843417) (lf 1843417)) (node (lf 16577781975) (lf 882782497342357516) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 1080971125033140276) (lf 8707836094666878156880) (lf 12416393367)) (node (lf 16980091053) (lf 9371864819434403758126) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 101165472088112) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 7674674275065304383502) (lf 3326211) (lf 3326211))) (node (node (lf 3288653861) (lf 1080987066810892384) (lf 3288653861) (lf 3288653861)) (node (lf 15638077577) (lf 1008918473160114252) (lf 15638077577) (lf 15638077577)) (node (lf 1908965) (lf 1130533262801600592) (lf 1908965) (lf 1908965)) (node (lf 3350935) (lf 8560226080294565445652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3416479) (lf 7969930278730879074340) (lf 1122313)) (node (lf 11216124835161333678124) (lf 9371954879332323426328) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1089988771729391762) (lf 891797947766325260) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129722499121) (lf 8560181037701221892104) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3556974613) (lf 1144021518340046878) (lf 1098992666072973360) (lf 3556974613)) (node (lf 12416622745) (lf 9371756731943835041836) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 1130511268676403222) (lf 2056403) (lf 2056403)) (node (lf 135256306548920) (lf 7969885229540465754124) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 19059081228) (lf 1008913531800387648) (lf 19059081228) (lf 19059081228)) (node (lf 17114325151) (lf 7527136372163099492404) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 134150821412912) (lf 7315726437) (lf 7315726437)) (node (lf 3244303) (lf 8560262105793049591822) (lf 3244303) (lf 3244303))) (node (node (lf 3825606665) (lf 1144052854756982908) (lf 3825606665) (lf 3825606665)) (node (lf 44535388921925) (lf 1144031961552699470) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016382146554406048989228) (lf 1130534363923857512) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3375437) (lf 8560036930209727168534) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155659) (lf 3359055) (lf 972859988790083606) (lf 155659)) (node (lf 1400875) (lf 6641539518842936737816) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1144046255204073550) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 1071986464089030764) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268778629) (lf 3383707) (lf 9076734923155465437220) (lf 10268778629)) (node (lf 12148170899) (lf 7084324430306089467934) (lf 12148170899) (lf 12148170899)) (node (lf 7852466245) (lf 1130522263121756172) (lf 7852466245) (lf 7852466245)) (node (lf 132507192107241) (lf 9002947931467330224136) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 83572884127876) (lf 864785697394393132) (lf 1108004263508508720) (lf 83572884127876)) (node (lf 12416622745) (lf 8855301941074556616748) (lf 12416622745) (lf 12416622745)) (node (lf 15101305037) (lf 1130531059885998102) (lf 15101305037) (lf 15101305037)) (node (lf 1040507) (lf 8707800028486463782924) (lf 1040507) (lf 1040507))) (node (node (lf 34636696838159) (lf 1135012667535679552) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115624304824) (lf 9298023803242437673012) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 1130511270958104632) (lf 7315693637) (lf 7315693637)) (node (lf 3227927) (lf 675621311187435540) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 8560262110191096102934) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 9297933715856727310360) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 698139315229851656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 6051198663690790535176) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11610988677) (lf 878307490654584856) (lf 7674674288259443916838) (lf 11610988677)) (node (lf 101716973740197) (lf 8264952079822667284510) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 828747553117241358) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 6051198665889813790732) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879239) (lf 1144008871808360492) (lf 8560262128882793775160) (lf 118207768879239)) (node (lf 1564851) (lf 9298122878036193493036) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 972867689868099620) (lf 15101321375) (lf 15101321375)) (node (lf 2089087) (lf 7305586271203111387150) (lf 2089087) (lf 2089087))) (node (node (lf 123158188507288) (lf 1135019264605519939) (lf 123158188507288) (lf 123158188507288)) (node (lf 1630279) (lf 8855446060660679245876) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1130512371275055172) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 747678905225494548) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 936838887815643172) (lf 11074117765)) (node (lf 61026184060967) (lf 8855247886883911794712) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 1130517864806744072) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 738665108900970504) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11745222791) (lf 1135014318682636312) (lf 8781623047872106397734) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 1008893184392675358) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 747682760227078164) (lf 1777753) (lf 1777753)) (node (lf 13798732086116386390102) (lf 8560027917512914272268) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 48929945329673) (lf 864790095440904244) (lf 9076861041537218084932) (lf 48929945329673)) (node (lf 4094074925) (lf 7527136368864564609070) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 972868789379727398) (lf 843877) (lf 843877)) (node (lf 8389402689) (lf 7674593210272011567118) (lf 8389402689) (lf 8389402689))) (node (node (lf 1026919682631049378) (lf 139651063988302) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15638143175) (lf 1144019866924728384) (lf 15638143175) (lf 15638143175)) (node (lf 16577781959) (lf 1062958374113345606) (lf 16577781959) (lf 16577781959)) (node (lf 3211569) (lf 7305739396888977145876) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9597689991) (lf 3162487) (lf 7674728330355460833316) (lf 9597689991)) (node (lf 1071961176664227982) (lf 963853888912998424) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16175079633) (lf 1130484879725854732) (lf 16175079633) (lf 16175079633)) (node (lf 7584211049) (lf 972852292208689160) (lf 7584211049) (lf 7584211049))) (node (node (lf 1543675923) (lf 963859941058854942) (lf 1107993268392067120) (lf 1543675923)) (node (lf 1107989974287270038) (lf 783720898397323308) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1558312547588390986) (lf 1130531059751780372) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 16577896665) (lf 1071933684510490636) (lf 16577896665) (lf 16577896665))) (node (node (lf 14563877013) (lf 1144013269854871604) (lf 9076843033735778336848) (lf 14563877013)) (node (lf 4228243487) (lf 1144009971320078382) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 138001997414448) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 7969876223440722624526) (lf 3547567) (lf 3547567))) (node (node (lf 3288653833) (lf 1135030264486920288) (lf 3288653833) (lf 3288653833)) (node (lf 1044953874094915720) (lf 9298122895628379537484) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906726059) (lf 1130538760359821392) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 9076861015148939018260) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 7674674279463350894614) (lf 1204357)) (node (lf 15772000427) (lf 8264852997332330070040) (lf 15772000427) (lf 15772000427)) (node (lf 12248998395249496195084) (lf 9371954913417183887446) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507057823917) (lf 1108015261108060268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5033271307) (lf 3277185) (lf 8707908128071660404772) (lf 5033271307)) (node (lf 16308920467) (lf 8855211861385427648542) (lf 16308920467) (lf 16308920467)) (node (lf 1531287650886631492) (lf 1130533258238197772) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 1085498367919587536) (lf 8781623031379431981064) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 98966248267908) (lf 918841537910636588) (lf 7305793459875714990136) (lf 98966248267908)) (node (lf 1007677) (lf 7896125292435443646508) (lf 1007677) (lf 1007677)) (node (lf 6510338135) (lf 747687708499165220) (lf 6510338135) (lf 6510338135)) (node (lf 2089211) (lf 8707908114877520871436) (lf 2089211) (lf 2089211))) (node (node (lf 1288081174635470862) (lf 1144021520621748288) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 680003) (lf 8855355988668131672116) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1130517868027969592) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 7969669061156398088212) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 747687701318516772) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 7527055291976643887128) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523139599) (lf 1130493675550572552) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826572574799) (lf 7969660047360073564168) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918828891447050372) (lf 83568118751256) (lf 7969876236634862157862) (lf 918828891447050372)) (node (lf 103916265447589) (lf 7527136360068471586846) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038389123694614) (lf 891797947900542990) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852564533) (lf 7305577262904345001996) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546503) (lf 864786790463569966) (lf 8707908139066776682552) (lf 10671546503)) (node (lf 1466539) (lf 9371954890327439704108) (lf 1466539) (lf 1466539)) (node (lf 1144037465621446814) (lf 1098968479434702884) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1148555360443678910) (lf 738668407435853838) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 417827) (lf 1144026468625399884) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 9372026952319524274228) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986864231) (lf 1044942876092203076) (lf 7986864231) (lf 7986864231)) (node (lf 3162407) (lf 8560036929110215540756) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3178861) (lf 1071946878650023972) (lf 13221798021)) (node (lf 91277957943850287122169894) (lf 864774696573861912) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 1130531058946473992) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 7969732104954111623176) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783713206178758790) (lf 774708756708950046) (lf 936849882931986480) (lf 783713206178758790)) (node (lf 12819308711) (lf 8265105202209998159902) (lf 12819308711) (lf 12819308711)) (node (lf 6510288921) (lf 828747553519894548) (lf 6510288921) (lf 6510288921)) (node (lf 13798732086116386390102) (lf 6789149493632830849036) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10330573011789929414664) (lf 98961281540148) (lf 9076734941847163109446) (lf 10330573011789929414664)) (node (lf 8389107757) (lf 8855301942174068244526) (lf 8389107757) (lf 8389107757)) (node (lf 827427) (lf 1062940781927301158) (lf 827427) (lf 827427)) (node (lf 3162371) (lf 891790796242944014) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 1080981571400237142) (lf 1368103) (lf 1368103)) (node (lf 15638077637) (lf 9371909865326282195008) (lf 15638077637) (lf 15638077637)) (node (lf 1908841) (lf 1098987171132375110) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 8781478922788425629716) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 3309943) (lf 9076680879959936892964) (lf 10134610055)) (node (lf 4362477615) (lf 1143997876692172824) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 1130494775330652172) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 7969822176946659196936) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161191059) (lf 1080950779504255006) (lf 1062958370958917680) (lf 14161191059)) (node (lf 1515577) (lf 7084360466799689891884) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 1130534358286712852) (lf 2056413) (lf 2056413)) (node (lf 16577667257) (lf 8560117989505461846028) (lf 16577667257) (lf 16577667257))) (node (node (lf 14564139161) (lf 105558351306816) (lf 8781695132953935151192) (lf 14564139161)) (node (lf 12953575599) (lf 9371909855430677545006) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 138003205521456) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 7969885230639977381902) (lf 3260681) (lf 3260681))) (node (node (lf 7046750217) (lf 1135039058432458864) (lf 7046750217) (lf 7046750217)) (node (lf 5302231115) (lf 9371954907919625748556) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1130533263338471512) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 7231862349700968775702) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 7305793441184017317910) (lf 1204359)) (node (lf 1417261) (lf 6420241640352802766872) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 9298240000213807661152) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 1130538762373087342) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 711652308504789016) (lf 9076861023945032040484) (lf 1155085)) (node (lf 64324987412517) (lf 7084333437505344225310) (lf 64324987412517) (lf 64324987412517)) (node (lf 1531287650886516756) (lf 1130537656284774412) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 132507124957392) (lf 639588116121894924) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 47830836387863) (lf 963877534184423468) (lf 8781532985775163473976) (lf 47830836387863)) (node (lf 417835) (lf 9371864818334892130348) (lf 417835) (lf 417835)) (node (lf 6376054863) (lf 1130504672546062372) (lf 6376054863) (lf 6376054863)) (node (lf 8389566573) (lf 666610813397794830) (lf 8389566573) (lf 8389566573))) (node (node (lf 1302681) (lf 963882476215304259) (lf 1302681) (lf 1302681)) (node (lf 1728707) (lf 1008905279020580916) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1130531062167699512) (lf 15638241445) (lf 15638241445)) (node (lf 3473693) (lf 7231862348601457147924) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 7674593222366639472676) (lf 4630618117)) (node (lf 130303739076749) (lf 8855220865286147522584) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 137997836484616) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438324271) (lf 675614714117668872) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 25840603750407) (lf 963853888912908312) (lf 7969885243834116915238) (lf 25840603750407)) (node (lf 134702591025301) (lf 8855301933377975222302) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 1044920335231418382) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664576181) (lf 7674521151578461880332) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1253401) (lf 107214061289518) (lf 9002902928456405270596) (lf 1253401)) (node (lf 2056363) (lf 7084360467899201519662) (lf 2056363) (lf 2056363)) (node (lf 6510288977) (lf 828753601303609382) (lf 6510288977) (lf 6510288977)) (node (lf 8523849841) (lf 7674584203072756809742) (lf 8523849841) (lf 8523849841))) (node (node (lf 1466531) (lf 123151745400899) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 8265060184905422045248) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 1071964473856475204) (lf 6912794663) (lf 6912794663)) (node (lf 3457321) (lf 891794094777827348) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1543577607) (lf 3342701) (lf 7305739405685070168100) (lf 1543577607)) (node (lf 131403384971431) (lf 9298023787849274884120) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271053890756686) (lf 1130534357481406472) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1144046262788374702) (lf 747672308155727880) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14026924169) (lf 783713201077731358) (lf 1071957873766367280) (lf 14026924169)) (node (lf 16577405079) (lf 8855446048566051340318) (lf 16577405079) (lf 16577405079)) (node (lf 1777879) (lf 1130512368053829652) (lf 1777879) (lf 1777879)) (node (lf 17114783975) (lf 7969741114352389636108) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893333) (lf 1008905279020490804) (lf 9076843028238220197958) (lf 10268893333)) (node (lf 16980123837) (lf 7896125293534955274286) (lf 16980123837) (lf 16980123837)) (node (lf 942147) (lf 1098969578946330662) (lf 942147) (lf 942147)) (node (lf 3260675) (lf 1062927584633159694) (lf 3260675) (lf 3260675))) (node (node (lf 15503581351) (lf 1144031964036055126) (lf 15503581351) (lf 15503581351)) (node (lf 15637979273) (lf 9298239982621621616704) (lf 15637979273) (lf 15637979273)) (node (lf 1908967) (lf 1130531063778312272) (lf 1908967) (lf 1908967)) (node (lf 3359035) (lf 7674737328758622568468) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 8707755005684329529380) (lf 13355901063)) (node (lf 7583703085) (lf 9371909843336049639448) (lf 7583703085) (lf 7583703085)) (node (lf 16309215443) (lf 1130504670935449612) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695729) (lf 8707745983091911983112) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1677893651) (lf 1135014319085289502) (lf 1044949469739221040) (lf 1677893651)) (node (lf 4362543129) (lf 8264952087519248678956) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 85222217875478) (lf 2056415) (lf 2056415)) (node (lf 15638143161) (lf 8560172032700990390284) (lf 15638143161) (lf 15638143161))) (node (node (lf 1269899) (lf 963877535526600768) (lf 9076861061328427384936) (lf 1269899)) (node (lf 2089151) (lf 9298239972726016966702) (lf 2089151) (lf 2089151)) (node (lf 1990819) (lf 138004547862576) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 8560226076996030562318) (lf 3293453) (lf 3293453))) (node (node (lf 3825508361) (lf 1144046257687216240) (lf 3825508361) (lf 3825508361)) (node (lf 15772246155) (lf 1008923970718318670) (lf 15772246155) (lf 15772246155)) (node (lf 59930162339885) (lf 1062977065811017832) (lf 59930162339885) (lf 59930162339885)) (node (lf 3260743) (lf 8560027923010472411158) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335435) (lf 3539285) (lf 7969930271034297679894) (lf 1335435)) (node (lf 33538393350157) (lf 774702704026288152) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886822541) (lf 85221278965768) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167116) (lf 6124958618387998687240) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9887797121270128132100) (lf 878300893584719896) (lf 936839987327270950) (lf 9887797121270128132100)) (node (lf 93089501971846011145191444) (lf 9297942726354516951070) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 747682759824424974) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 7969633027961332547596) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777031044682629126) (lf 1080971124496269356) (lf 7969930289725995352120) (lf 10256777031044682629126)) (node (lf 1548467) (lf 1135001672419491884) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 891802894427799588) (lf 6375989279) (lf 6375989279)) (node (lf 1139548161054703804) (lf 8559955861018387841038) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1581209) (lf 1080976071694614604) (lf 1581209) (lf 1581209)) (node (lf 11953940561512599404548) (lf 8265105214304626065460) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 1130534360702631992) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 8560027921910960783380) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 8781397866791225835556) (lf 10000343173)) (node (lf 1062952877763674252) (lf 7527082313574408159256) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465414) (lf 1130511267736879112) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110621361578709332567834670) (lf 7969669054559328321544) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9961593105863866925062) (lf 1080971123154092056) (lf 8781587019075087368230) (lf 9961593105863866925062)) (node (lf 6936804533563976614036) (lf 8265060166213724373022) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 1071941932995690510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461493) (lf 7231862344203410636812) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31337759301641) (lf 1008913530592428078) (lf 8781587035567761784900) (lf 31337759301641)) (node (lf 4362575925) (lf 8264952088618760306734) (lf 4362575925) (lf 4362575925)) (node (lf 15101305049) (lf 891803996086911014) (lf 15101305049) (lf 15101305049)) (node (lf 8523751489) (lf 9002749776382260445198) (lf 8523751489) (lf 8523751489))) (node (node (lf 88255274414894044026257412) (lf 131954482479182) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13356277897) (lf 963875879145553984) (lf 13356277897) (lf 13356277897)) (node (lf 15638257831) (lf 936857584546742342) (lf 15638257831) (lf 15638257831)) (node (lf 3408175) (lf 1062930883168043028) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617368583) (lf 3309935) (lf 8707691955289546227748) (lf 2617368583)) (node (lf 855780147877691534) (lf 8265060162915189489688) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712333) (lf 1130538755527983112) (lf 1712333) (lf 1712333)) (node (lf 62129856946281) (lf 8560036922513145774088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1712269) (lf 864777994370547742) (lf 972885277557686320) (lf 1712269)) (node (lf 16577454247) (lf 9372026940224896368670) (lf 16577454247) (lf 16577454247)) (node (lf 15101272217) (lf 972858891627593748) (lf 15101272217) (lf 15101272217)) (node (lf 2023655) (lf 891789696731316236) (lf 2023655) (lf 2023655))) (node (node (lf 14563877015) (lf 1135006073083625524) (lf 8781623070961850581072) (lf 14563877015)) (node (lf 1564735) (lf 963865983540903982) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 138001057775664) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 7969822180245194080270) (lf 3350935) (lf 3350935))) (node (node (lf 3825524773) (lf 1080987063388209219) (lf 3825524773) (lf 3825524773)) (node (lf 15638143113) (lf 1080976068271784012) (lf 15638143113) (lf 15638143113)) (node (lf 1974505) (lf 1071971070926241872) (lf 1974505) (lf 1974505)) (node (lf 3375425) (lf 8707800032884510294036) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1677795335) (lf 3441021) (lf 8560226089090658467876) (lf 1677795335)) (node (lf 1466419) (lf 9298239960631389061144) (lf 1466419) (lf 1466419)) (node (lf 5973368901) (lf 1130512367516958732) (lf 5973368901) (lf 5973368901)) (node (lf 7584161873) (lf 8707754990291166740488) (lf 7584161873) (lf 7584161873))) (node (node (lf 434197) (lf 783720896249823267) (lf 1107999865461932080) (lf 434197)) (node (lf 1515701) (lf 7527136367765052981292) (lf 1515701) (lf 1515701)) (node (lf 1728667) (lf 891797948437413910) (lf 1728667) (lf 1728667)) (node (lf 1108019664322756792) (lf 8560181039900245147660) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 19059408916) (lf 1080969474624847936) (lf 19059408916) (lf 19059408916)) (node (lf 1581121) (lf 864790089736650804) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 138005084799024) (lf 7852597349) (lf 7852597349)) (node (lf 3260687) (lf 8781623034677966864398) (lf 3260687) (lf 3260687))) (node (node (lf 7046897713) (lf 1144052852273938499) (lf 7046897713) (lf 7046897713)) (node (lf 44535388921869) (lf 1080987063388209230) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091627) (lf 1099005862830047336) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391821) (lf 828744798566744086) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p35629 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x498208dc8870fae0c6a000d07f02c6014c08d807900ee01b481b8ff31c9a1b3437b86ed0de641f48439085028216d424f869d0d9621b4438885d0fba1dbc3c580008d9b01b403c90811c99046e0b1805320fe41c4366811b00d201ac7f990370b6e1bdc37686f320fa421c842849d247a1a743f648658e2e2c52363c3d520cd046e83f81631c9a494c72686cd20e2014c03a80711fe6046c432907d0282127437686f3210e130484282df0b661a743fc87f10bbe20dc43a8a7310de209c363873d09a1495e21e926d0aa5219637b86cc823741c47f98e4d1e6e05bc83e849d026e046c0b28f9a823700b4073811b01051b3682c86cd00d62192923c5910f0b179434386228aa716c421e83ac82371da443a87850ee21f743fd876b10ee1d4c1c583af02360eac2a980b50011420681b81eb20b11fa62b786548d9b495c72641638d9a393483f83cb02c51ece3d980be873f1b8417441638d9a393483f81630dee1bcc83e908507ae121c8334163a0e2058c2eb83df07ae41f4833839f206e49a482c439f87160b8484385b30936036c761803701aa3cdc030923d0fe61fe443b88370fd221bc2a886cb0a960e7c20592472101058e82c816310cb49a481b416382c641c47f983df20fa127482c81430bae177c0d981db24e229cc06d904704f609dc52888651441058e1ef907d07ae419c2448162a4e31b84260526f875a49b605f926ba4621fd2934c1e5208d499e197825ea4cb035479b526390ea1e123f6c7f90fda1b2a930c5e30bf9497e0b282b702114976073811ca4b715ac2b68026a4a319443c4c6d10af10b7e02d923c85b70b6c16f833a8d9b41fc92d925120b2494c37990850dee41f484382d31fe61e2483884870d991e260a085b30f11496e3769256908321dc420855a8d9f16cc1c582eb094e1fe436787ed906e21ba3adc75b0fd9496643a88668d931b240415257a4a2416292ac7f90c8220dc42f5253a06e079c823478980b60e2c24e83af0fe21fdc43a885d0ed21e24000c08300020472928c1fd208d493e2f28622a49b091c320524b8bca1952924c6870b721952923c7270e52420c34391c2a48b1e4c3cf520384260cea366c3bd20cd1b2690187e88aa31b342a886c8a48721f4920c83b0a7148fe0ab804523e948f61c585b309360eba91dd1a90fe548e615b810a89871fe426185d0a46f13d421052358ade196a261c8371099130626084f30985058e0b18f9a85d716cc25383ae85d30ba419382eaa46702ec3d9c7b3246321ac3be522f801604d2164c85d0f110b16164831f058948b62ad86c7108221dc434522ba4562e1c1a78aeea4570d1419f834115f548a627784e906ee1cc2913c6db23bd48960d88047038918a607581048c4b3b9477086691dcd157e314855f0c49488e22d850708551eee43087baa4430824128521f8b46073290ec37305c5486e0758134a433166c8cd52178bca189a90ad0f921f6197c87b52138722141c1d2486390ee218a154c2a9020948460da820d004d483e00c8578a41b16dc1d6c38b0759482e142833aa41301340835207836617142bc52058b8a01ac0ed520390ee1daa3e4c86b0f9148068fd880ea3ff082c12f486586aa219243fc87f103b21cc40e47ab83521eac0df51fd87120e7a1d4c38b075147ee43a87f0a3f313c42818422a3ef0e242c0839ea3eb03ac08351f387de103a399c52d06fa1cca371c70f0a521b8c39851f186ce02e40c751ef8bbe117434c51ed8e1e0dc439944ad895a1d843d051eba3d62f545e8873717a547ae8f58c190e76305a8f5c73f0e8a306a8f4ca7914f61d1452947238a161c8a8f3c70d0e421c8c34f85990af10426084800f021d47960d880410b420ad40e5475580121d543a943b980ee0ee28f1c70f0da21cc427986a48f1f21cc3c743b9872612e42e383b8a3c30c0c38051df86ee1cba8eec28d0675476e14282e4a3b312cc1dc51d7803a04d239ac70f0e691f5642e87d4a3ab0e440d8804f004d474e2cd841d07492196105823890b321d442c475b8eb6219265fccc1197e14128d1c8370fd91eb639f8a288ebf1d7c3d6409582ee0252414c85d10511e768d1879ca3a3170c2e58260a39f145428f8b1aa39b0dbc1c351bfa37e1e728e5c44123931d8c3d151c78b3a188a8e2c70f0e65470e2f28650a3831d0c55c51bf910e20e28dec20b04c946ee5408743150546e62e391b787260ee28dac3930b960ee28d2c615234946ce283845b084546c63f5877590d61dd2403c887100d214e4358852a35f141c21151ad86b646ae3868722a35321dc3f451a7907220864438820a34b1174212480b8f2620ea3b1c76310151ee643e87b8a347221c43c47618ec220923d5c7ed106e1eaa8d0c3552319467e3e888730f291cbe387872ea33b1fa443b8846a33717943105199841609828cbc5690ade19428cac55d0abe19428c9c765110146462f7918ca31f06d40db833aa31b082c11f518b8fc21e4e43e8792a3130e541cb8504a30f11c4256483f850a1f8e105835906751ebe23785048cb321d43d746578cae159c32c47678ece1f8a3e2c7670f891d463a8883f0ab51f0643087c08f7b221c3de487b90fa21ea8c2c7df107b221c3ce47a5907a1e92442c88711091e6618f82e48ecb1d943cc5183868605fa8c0c51506c606328bfc3f3084145f62f683350a09) (ReplayFast.packedGroup 6 0x47f2838c001251241c41eb906507be41cc822824500be036c7608037080e1a1429b84591022203c8d4865923fa151c0e952a789123e62944c3cb077e036c03692a703d2091402f928920d63b1c0468037080e02fc3bd87790ee6203c04f827708a54a9e036904b20863aec2d6904b110e46a442385810ba219a4948904ea54b061494fc531034d3e5e8d4806107163e5c75f80e7011a4a7c3aa51f7880a47da946d2a507924a32952d073077e41a2951ce4d24021142950c5070a894a7e44380331f2d4a7641487f6a52748f424d9292a537142438e52998a6e000294bc57d0cea174294ac53709a14a4e3fb882909a14a462e191b6a51f1f6c3c8528d87aa4192945c507084140fe21b91b70b8640fa944c437236e170c84852879fe23fbc759843300c202342039085a10a02fa437d04b208621bc75d4887806e221a942c6ed20a5205e824849f20a51ece2db82450f651e0e18e82ec88ab02fc22a8783102d4a0e253908c9ff33fd424d8ff8a4ff3fa47fb81e91fd549ee2798544a4f306cc0139275851603ca421c84320ba40c40f49040a47700dc2d5888724760eba437c037110e16ac43752739d663fdc7f88fef0b5610cc030803710de221a934c49d093e41ea932c8130fd548e6759849d1d89487e42285d0a41b10dc2199078a40b14b40ca51f38a4a15128f8c3f50129474e68e8d210a0945f61648008a10f10cc030907d017a0b842df81db0486030c3bd923123521fd41d685470b6641bc765840723f902f603084331d7240cc833808d017a42163bd923123521fd4841d1fd0a8e0eb2439c87320ad41f60308f9b0fea48c405e80c3011a091475d5071a0ea40d40f49044a0cf3ae42039032a0b320f40c650478b560eb27f9c5ab0d060eb4447d20108ad1e663cc8386910f101c8fb487d8e061a7c380487780661d5243ac6eb0de21a942bc4873a08a07fc83a486d83fe4122435c43308623cf2430c6690496217621b8b629087210c82581e52075210e0f681ff205d20de2e281da8f671ecc0e94835a08a1a0c83a46cf80c61b3a3f2c71322f91b1e0ab86c685d7055c8fa410f82ca043a0b1c66502c50aa61c582ea81db03b415447dd889247ca38cc7050e3106fe0d481be83a706ac0e943af87160eba395c7070e550eae1c583aa87630e2c1d847a78fca1e9a3cdc7e50f351d763ee875c8f9b1f743e647838fba1e0a3b8c7dd0ee11d6641b87588ff320dc3fc4781906e1e023bbc8370eed200e43088028f6f21843db47d190e61f423ecc87d0fb11d5e43e87568fff21f43ff47db910e1f6a419c85d111d20c642e886c902721ac409477390ee1dca3a7c8750e9d156e421855a89cf20d4273482f9062139a416c83309cd1f6e41684e68fb320bc273431b8fb60c6a3abc7d9063500263ab80088e9f1d3c00447598eb200223aec75d00113e6e2db806508660eb22a9c0610aa53cde0d8921e9d8706cc9024e4d80ca4832391c70d0e45349628f91f09a470e448e940f382ea03ca352c7110d4908560da82148e5b1c3c39647318e1e1cc20edc1b303b50fe61ca83f8839b06c40e641cb8362072a0e3c1b1038d07260d881c8874b0e441d245ed8e2617b2390c70d0e411c7e386871e8e3b1c3438e447d872e11f20e2c1b1038906560b981948e4b1c34392487186ee1b8a399c70f0e65219e03080651e59047e197832905c9000608f800124f60b4c82c47878cba1942363c2bb0c510ab62a4864084830ab419d411f823e49ca11ec23d064209020b4c6e10dfd047e726811f20fa49e4726811f20fa3fcc03183c920e1047e7268ff3023e0174932411f9c9a49ec3638169026e0efc08f4169a4f639340d9806b0d8e172c0ed82cf05960e4c16a90871fe6127c00085a91a4634940b483bf20ce0e242c084891f3600fc3c38f37208e036c0878ec304b60cec04680372106084433580270ba203943a947878d8e0e4c726927b00d606cc7f9800104ba03148239083004e19ac07285d124d204720b4ce4d0d8e05a47cd848924e91df632f85d0823f0004833858107123934939927f20fa3fcc16a9087093e16a406d8ec301aa00dc79b808d023e044c4388753908e211443b88750ea6219c00485590d95047e93f907d1fe63934363806d24e604f47cd80db1d8600fc06a8f37011a06cc2e581db04860b54843849f01761df44358787090e047c84280e5247149d61df9066a0b349d482c5281811a02fa93fce4d24f30f2436350378bca187a437d23b07591b1e93c86c6907f0dcc41f46c7a06e49cc93f87f9106e213443786c7208e000483882d5210e41f424d85ab00021a042a546c7a4fe1fe441b884d000241c42d586c684b706cc902825704b649f2363c6c710e149fe16a908720e20e2c17582d31fe51ed63ee87b490e317444389046a4fb0b2c19d46c79c9a00042c086c6a4f740dc93cd04703d2000293bc5c10bca15e293ac1ff208d49ce82c904703fe0002934d2631089152e365854b0ba149860a380828fe31fc443a87690272020a087c2b1021d494e3f888750ed2020a40dc87d1035490e8c58382a3b30e2c8ec4e4da08e39341008000a3b312741d7482589ce20944398830a10301cc8db507fa486206a438c6810001216e1c985cb23b1214603c91b48faf039c09e811c8f1721dc428477990ea1de2366c86b10b5058e11085870816)) (q (ReplayFast.packedGroup 6 0x419c79a80c11e42018c10f8f39093a10d416a8f4105521fd43fb88130592043c79e886b1e5e19c443b410f993a326c12d87d7021e3c5221ac00720ce3cd40608f21043e3ce424e800101163cc40a18f311e5e07fc79d85df14e61a14797421f800202f400390671e6a0304790806307be0f5479d8f33043e3cc416a8f41094e48ec3da421f800e0f7c79d81ff1e5d030600380bd043e3ce406083d71e66122421a8f148183001c06080bc843f0f7c060cf3b1e5e0b4c0ff8f30800f02f42a4806b01b616fc0ed824307ae0f2c1ef8001043e10cc03080c10a96001c762808d080e00dc842400780d616fc0ed824301b610cc2a580610d8e48e475983ab0fea1fdc91882c9017e001c243811d0aa23b22363c0610866023401b80bf250e48c424e87f50755152e030854b250249ac1d5455182861bcc75e40c1843e01840008433017a1524035808b01b616fc0ed824307ae0f7c17080c11d8a423404685b324dd030603084330aa21b1c90d81850182421c91880370fea48f476546c78d8e122475346c780c210cc04680bf246212243fa923d1f4915460308ebf20de0234936923c886b00fc175421f817a1524035808b01b616fc0ed83d70796173c0008f9b1a3e4194760808d080e00dc363842f086a483412b9045251241dc34385e50ca21c9c36d907b106a3fc493484890aa221a43b9809f08fe087c947817e906b16440358d211a3a16fc0ed837305b20cec953803f0c5220fc1ad86208d8f0f5c1e5906500d6036c7608001080e02342df81db048620d412b90450d8e3fc402e80bf0ef2203c436c68508a51b1e03583cb07ae41946908d1d0b9e3e6c2df81db06e60f7c16982e105b20cec04492a70d8e1bf241ac06b01b63b040008407011a16fc0ed824320f220d47f8805d017e1de440784530ce2411241ac0db1d8200dc20382e120f616bc822867108a6204440791a910b23e648fe454ba0d212747f74549817a00042a5843300c221b416a80db0a92425476385b3011a0eb43fa9231017e090c76190910492412a2a4c0010a9610cc03085ab075a47ec42287f50d9a48c43f9886d017a036c1d382d31fee0f54939883510de17442d580db086615242a78581255a346c68c8f9720da096c087c03f021d20d606d88349fef000421980610b560eb43fa88132462036c1d383e1106a114c1fd804300c216ac1d691fb108a17442bd83a4906b1a0c41a8ebb1d86023412180be91670fec30f486d8002152c43683d5116641ac03084331fee4a8c83ec037080e40d218dc7bb063540d62298811101e46a48fd90829fef00042a5886d07aa22cc342904a9167018421988b29f33152495648b38b560eb48fd884520fa1a0c2e8858103fe4152436c54b00c2000421980bd00d621b4844904b01b63b1c0468873212217140ed8243017e48c43fa83ab247a127484a82e11fed21ce0308553049249b2436c54b00c2000421980bd00d616ac1d687f5246221b443985c501b6076c12180bf011a3aec0ff8ebc90e7000421980610b560eb43fa8813106a21da436c86d20b520d63418669209d1dfe2e481da8a9702f4000854b098e0f249468f9b0b021dfc16a80db20f63b042d488872352211c41a85d08eff152c1e488728a9702f40358001256a0b540b680db0112419c68e8d2120ea41cc41a8ec1011a152c906825b05a63fc402e92690efe043c7cc484b8ba21b2c418884a8eff00cc073813d0fae22cc45b917c8a9702f406d8ec1011a4114000854b20f2092481a88768a970b5483d85a91d86090c1698ff100ba49a405f877f0ef220c4422854aa56b419c43952819fde3afc02e9280a567084c2bc40c3a06a114a060c0c3000a0302906d1b524194ac624f86caa55f48041d652ad84921902955c5670c3d419e05e806b236940d62d3880f1026216442486410a9217427f4d2691fe13e6e7cd907507be41ca7cdc3c90796422279fc3fd0fb5219e8ce85d0817b02f47968f2f10ce3ce41ef8f9a90cf02f479680011fd23cd44338f2f0d0a07a479d853707ae3ccc06d8e93080e116440791fb090e48f479f86e51e813fa679783cb1f3707a479d47b581b63a4a05ec001206a10cc03087b5205e02f481c83df07aa40ec2d583ad0fe61fd43b992311026419a05ec0010f6a40bc81a80610866022c05e8fe9093a0eac3f987f50ee648c44098f9b07ae419e06d90331d72419c046803708a6027c13680be9f3740d400087b5011640bc05e8fe9093a40bc219806107561fd4409903b0d0621da05ec06901b602f41eb8f9b207502f675c9033006e02f40c2921b09123e427cdc061086616ac34183ad0fea204c43bc53708ad1ed681a806100023e6c3fd87b50b6e21dc94ac24503a541c606d8eba90ef40d4000808b10ee3fac83883df209212741eb90431f361fdc41492952553121c3799050a52b3fac8208143252941c681a80011f361fd49188061086641c412280bf03d20234951c0db1d8d41c681a800100c210cc838904907aa41f606d886ea0e340d4000904b074e131c1f080431f3647ec42285b708664a5c826859b0a6e4a8c81fc3fb074921de7cd87f303560184219838b00d2036c83e8ebb030a023490d81351f26039443b5035800241c48179035079601b41df903f2076036c819868320ce3ae42299265110d4a262c3808d006e08848d8c09f2362) (q (ReplayFast.packedGroup 6 0x247e97288cf06460cd411f850302ea0cac278817708520e4401381b304c24bbc978890325e6247c64652f38436088469552f1a5e209241228d52a5e3140c27c84f109fe327c1238cbea5df05dc0b980cea5cb233c1918335047e140c0ba832b09e205dc0b98d7518e235e468892f1044610a41c880270366098469989030496033c65148cf86460cd411f850302ea13c40bb88cf1aea31c49728d1125e2109c9778428a5e33444111817502ee2434204840b1ad23584977c391004e06cc69983d125db078461a52e586460cd411f8912923f31b46308c6b048a0874481491382ea05dc48948cfa5ca0c8c19a823f02ea05dc467821d044231ac489c1c90362158c01348cf86460cd411f891f25ca4bb427885030852233c486890f81b22442486c17502ee2434487802692232444204840518f12446640840b1b51233e19a8175065605dc0b9825f1206234c0138911119e4bbc48648d382e6244c48788d325df02e4655840b18c14bb61918335047e247c0ba817723aa4bae97383d725d34ba40ee81f318614ba668781e718594b9e97381f503d2343a973cd2903ba352a972c323066a08fc48f817502ee353c972802703624b9a972c323066a08fc48f8d4f25ca4b9e0ee8d2aa5cb158c0e4491f8a0605d427881770366009c1c885630852247c64692e5039234aa972c3911b66086c48784071bb207d46fb81f307ba314248fc4f10a060e4421492e5043a243c973891f03ea322248fc4f10a060e44214821d121e4b9c63c8405123e3202973c21d0722102c2048da903ea36bc48fc68b0cf6247a972c56307224b94110890f0816072468c52e5839231aa481c17502ee240c4808026a5c7087463552e1822e062a96fc2b5038d4b7604e8180a5b718043068578a5b3112404e8181205a104296bc52b0dc204c425f52d58e2617a428252d3836a06cc12f52d18a261c1c3ec52cf84220992966c391072a1082965c60b0bfe15e2964c6b70d7e15e2963c50f0a262f3a962c3eb07c616f48db422f89f613d425f4229845e0c3411452c38a26145455d52c18906104a43fc6ad0e3221fc95fc4710996124a95dc34104d64aea95ec4e507fa1242133c37b0dc5098e133832904c54aee104822aa573184421052b788e21f6a953c64b254d4ad608f8260a55b11fc3ed52a786f64712128c0b90c7a0942951c47901e54a361ab91aaa50f13ac25f5283841202e41285281869a419c356879b1106494a939c09704591f0e3e18250a4db16740e3526b8db61cc23e1c7a50f8549a6104826d0455494e2fc8718a473192c913441187de104290ec6bb0e4148360ea921ca3b3183c3018578a19714241ae852506ee46ac39891c50c0e432a8a3c35d228d46c605380a1004d45f637084bea2f70a14161517989ea109a8bbc20b019d45ce27d8426a2d70d742848720a2b30fbc20651478a124212898c64b06f609840388264a21b21043f950cb8b82479a84bc1e1214542560ea80c704bd42463cd881e88870fbc221508780e2009a842c6132355420e30a80ab047d41ee8e48442a0f30fbc5cc506f81f205fa836c36f04c941a614b822ca0cf0d1c04e80ff030541960648264a06b1e340a6502d90061e5a7fcc5a1038d1e363c9878c9fef467c1524ff1809607127f7c597038d3f9e58e809d17bd3e6e0e381c50aba002c0ed4f978b2e3a4602081c89c230df42968730993b149439847c58f8a139a21ac07108691fa62b487e8885738448bb8c9d22621bcc8bd842b1fce1bdc2459172885738448bb8c9d226244342158e911f2e3b2e0258eca9f3310cc1d54f9783e6425a7c2c5a3009e1ed215ec04b0b420af40e54f4194d6112453c4f3d896e46da79cc5a3009e0e9279ac16502113cce02380e28bd7085c2bd81c8842b17ac10a4f218822200c4164f13823a12648db4ecb8b2e3b2615981ca9d8f163c8fe4ec587e617b2761c28505cd3b0603a88349c2310ac7088e909d7f172c0ed4e1184024432434c02b10d1383e2d8805b005610c492983ac90d301544344c9d88563a440fe910c90d3494c2a9442b81b621a421583d51e2632748169147006e101c215910d07920f7c8ac917700c61a0c0f49035219610c4219806b22f210d47c24c9d993a44c4215910d07be45dc0f482d3219532768868c9d03fe45da417c81d105d34862d081ca993b0f7c215486b850a0dcc173442b9c22383c4359097008232740368d210856432c75f85cb03b620fc0e485a10dfe0bfc75f442b9a4210ac8bb4ebf993a21ac84b804103960efc8a391730b42121c8bd4eb389d212fa753c359231934861e58c9c9a3f010403588349a37165c0e44c9d90d2456464e808510d6425c020910d1c22383c22383e1106a165c86581cb1a3607948984d1b993a451c435909722e60acc2448fe6993b21ac84b8041221a384470785a307ae0f440e581c922ee45ac1ac80d51f0a10cc06d8f1303fe07a40469131219621cc12d917890ef036c213486f88663fca435d10d10d60f5c0fa917690d7451c01d858f221a035407080db1f0a45ac789821b080e02348d8486981c245aa41ac5bf0b2e1ed60ed81cb107e0722363c5a3039515462d181c88a9701040e2442b83d24432212c42509da10aa2a4c6150d2510d612e8836843f3fe424e9282821f0dd417340c180c6476205ec6b30af1001e00380bd0002) (ReplayFast.packedGroup 6 0x1acc2438d7c90cb35e42ef8d691ada13e427885450a6e19b45f547e581121f94071485b811230d406b8d610022004c6388087066a0cac1ec8d6923f2101c1e38d6500b6216c2dc85bf0fca35e46998261194610c41258b5490b7164419884ff10ae35e42f2887490af10c4336907c8fcb0cd4195817702e616e42df8261019d1e162b3862681af021c63883350646013c11c83d3009a332c0218c351ada051c0218c350b220e8c1e783bd1ad2359470787851af1021e19a8323047e035c0438d7518e21f946b0804f0086344461a885703f607dc6b886f71ab9215e0218c35009a332c6b68147009e344411184f909fe07dc0f08d5d1a660b541698d81097e33dc24f8a2101fe0bf457a47e5810e31c46ba80d706460cd411f858708161f941118d110096332c469804b1996216c0e385a110ad216e0208c35005247f43f7877110ca020c02d805900ae3594699885b19ed21960258ccb008230d40ba8173026e04e40a28cf71aba04d417d84d3034d1f962788503073210a40438c711aea102c2c380d700520c8c19a823f0fca01040258c35199621946ae8145040635c48fe87ef0ee2240c1e38d6500b6020a481cccb11a712246b6486590ca332c15a80ff15e121966658857891a35f23f2c4f10a060e64214808718e235d420580d706460cd411f87e500a2215c79a82b70e4a21946be4857986a34440fb8d5c8fcb344401f8ccb0fca0a6407c8d5d02da28723f2c32306622bc415f816d25c91eae07f87ab23f9021e06b80870fca022462847e5810e0c8c19a823f0fca21561008df68fcb07cc695859703fa071c17f8d98810f035c0448086811f023404f408781ae021c3f2808f11a6140c27888570732102c214885490af243c61e83cf10ad215606b808706460cd411f87e5011e234c11080d9184a1a6c42a48d3989208841918335047e140c27c84f1084e311420485450a6e2c4242ac3230662243c61e81b9009a309c07d80ff143a2bc418382be811f0c8c19a823f01ae021c3f280290a0613c40448855084e3114071808f121e30f41e9885783ea3132047c221081205cc544867d183e05dc2c391fd0fd61dd43e4808f019d215604380d701121f9442a80d90d36309242ac0d7010e02241e68c3c8fcb30840218041007e31ac0fa8c890fca1bc46328c79091232123f2cc6518f2123464a4087810e08046448323066a08fc0f981fd18d631d42cb82ff038d12160bb8173019e09740f38c6c810f021c06b84850fca080465b92ef04ba213e0f38d4a8fcb080434d8daf009e1f360f98d288eef47541f2448583e6121403e92e901ae0c8c19a823f02ea05dc8ea804b0b2e07f43bb92df03ce34ec663848d1aad1dde0f38d36890b07f4043822106460cd411f817502ee10d424291d51fde0bfc6538d850d37102c944448586460cd411f84f909fe345416982d519ea34c437b8d27097e127c0a083031441058e19884ff05aa2152043c0d70022004c1918335047e140c27c832b09e20cc427f87e5010e098424281f3040207f43bb81631a5a37ec34d8d9c8eef0cc427f8c6b191231d434dc5970b7e0b5442b416389e2140c06b84f909fe1f9419a832b010e098424281f3040207f43bb84290cca0994014801100260c8c11f822102c61a6c3e6840b12220f0c6d247cd89f213fc4698d851b4a0b4c16a91b50dee12fa34dcdaf08162c4c06c869282c7058c4818dae82c716c41c582210bc616fc3e68d151b0a165c2c38163081615e4427890b0d361d423e6c5bf066213fc16982d50f9a165c42bc57910ab4b7c35247cd89f20e9c27f84c51a3233d4698840b094e2c3a3bbc01100260cc427f804f1a521ddc68a4485866a0cac043826109e213e428184ff0fca035c0088013066249742428399121e07d40f88c4d18721dde2df859505aa15e437986a4890b49746108221183e0c8c19a823f01ae0cac0438265198a1994014850309e205cc2148c3d02c6102c42a885715121ddc3e6808f8162090c04f827d161a023c1b183430a3e063c3cf87930fb212140bf525d866a0cac04391a381aa0992662c0d518a9243e487804f008630b2487cc3d008234623afc145027234541698cf4810f243c043875f123d2b960268cc4923f30b4974820103b616fc694475f810e243c97481f303ea076c2df8c4c8b13015c09c925c810f243c0438c6b03ea07746448e0718d9021e278850301ae010c2148323066a08fc48791a325c6010c0438d1908162b94123891f1a1d021e02181f503ba021c2058daf1c0e34ea043c1dd0b1200fc33285e3005217f442b875f010e247c0df8a1d01f2331a8d1cd2d03ea07748d152e581f62872487c0d70082243c62a81e70402468e6a98dfb1c0f16fc0ed490f89e2140c0bb817523aa10a406b804106460cd411f890f1842079c63681db0b7e0804644490f82ee05cc110890f08162b9448f80cf25e1247e57284f90656076c2e48735162e18f4586490f987a079c69d81db0b7e08046d749038816234e2c388cf82c621548d191fc81af0c8c19a823f1226233c1918335047e05d4195817725ca247c971890d11a6099413081b3004e0e444878391191a34ac6d984071bb2035c0f98c5091a74b8c0ba81771206234c70382471a9e06cc013856b03b5234e481817702e6033c0ba817725e206cc013839111a54b8e97992e31919)))) (q (q (ReplayFast.packedGroup 6 0xcd41918163047231e40bb817523aa30f41ec87e51891355e6138c3d0912312263cc0d701b202ec6ab85bf0b7a31e26abc0d701b20cd405d832b04ca0f0c0ed8c7983ce1fde6368d531a7e21cc64f47d7805600c463c46cf826a0b9a0b1c45f010e1a3419184f10abe1c8406c816285f307cc0fe8d1482c7021c34685910c46159c0b180bb01ae0cd4195826503ce07f40ed86f31a6d058e06b80870d1a058c22f855e82c7058c19183311fde244c35d804b05fe0b0a0b1c32309e230b40f88c390de61c8205dc0870bca1a2405d82f902c500be017802b18d51566935865085f3164431085b9064613e419584f10ca21c84372873082c7021c05d87f101ae31342f281e703e607f46a58d291b2a06cc2e2859d1226058c00985788177021c3f880d7066a05d419181770472475417c87f7191236bc01580bb1bd2079c0fe8cc51a963654701843505a632dc68280550282127c041876924c6121c3eb8dff057a338a05dc17702ea47546d780bb0b8a213a05dc3c11b86016c1c4802b0d1217946628e0303ce07f46a58d95086a076c1698cb70486341404682a90fe61fd43fd92310ee2194405d80830e4e044c36785590ea933160f381fd1a960b546ca4b0d8d12492a3fbc7f7161a021a64ac5b90ca12c3627c85b90d1217941958c948fef021c2f2868906460cd411c859d09e21b9439087d588be187a17cc0d70fe2021c1918335047205dc0ba91d5036230f462683d918920be4013804b0912309a17cc3d918920f0c620817702ea475461e859d0d12004c5868c31039610d417f8291184a018417c86e5090e316217ccc39189231040ba84f906560cc427f817318ba12ec173849b247a04d44e787f7026e09ec3ea82f8961b004c1ec8c491882167434484f909fe072c5868c5d0976126c4e7827b03ca25dc1828c38961b1bb44d5c1e518711fc606b82010fe115be2b786268fe3331406b89ab187a1fc46248c2107822c346224cc581ae331462a89ab1842173c6208873184a03641f24873811a10f44394cc5810e179461089ab187a1fc462480d7161a311434484f9065607a40ff8c311872171416a8c958e621942586c6810b02221c8d488470ba216942d485ab18ba310425891b69357035c0ba817716191fc606b817502ee1fc44d58c3d161b4754544c1f5185926ae10080d68fe31fc406b486580b60eba3f8c2010fe1215e0ba804b020d1fc60fa8c2d0fcb12242438c27057a3162364c5e5240d035e06b8d710fca357443280d71ae21f946ae86c903621fc2364c0d71ae21b243f28d5d10ae131c0ba8177004e0e441c9890f81c20f8242bc0410fe307e468847e581ae1f9436487f1098e05d40bb816d10ae009c1c8839307cd1fc63f286c901ae35c43f8816d18691fc60ba817703f634448ea804b0fe11f9636480d71ae205d40b987e5026a0b4c16b8d33135613fc26384f909760e4c0ba8177004e06c454447e58d9205d40bb890f0fca0e445868027036634ca3f2cd610fca05d40834b0d81ae35c40ba817723aa2a260f18d10921f1b2406b8d71121e34cc4d5c1e303de34440208c34921f243c6b285cb098e13e427f82d5133b12fc8db491183f63442487c02919ee35c42d580c100c61fec3b8890f186a0504041490f808600fc3f8cd610fcb122466546c981ae35c463887e50d9235942d587f1186a010c0208d611a2207e40f180e11aba34cc6b482d5110e0b4c6c087e719ee47ec03184a7075d1fc60fd820303de34446ae8d3300960b546658d8100b600a41698cf70fe20aa2364c7e5005235b406b8d7118e2243c61a81fb0d9234440258cca921f0f246b646c982ea05dc0fd820303de34446ae8d3323aa0b4c43a8d6119ee04e41e08d690d92221a485c1c1047121d602c80571a660b4c67b47e582ea05dc43a80270ac61f92481c20303f635747648d108fcb1f9406b8d7101c230d410181fb1aba344417f81ca91a705d40b3810690eb035c42bc8571ae121961018c348fcb035c6b8817502ee1f940138857836206cc68881e31a651f966b480d71ae231c41c883931ac235941f2867f110e1fac409840701aa114c2198ca281af31c4043850302ea13c40bb80d70fca009c1c883931ac235944328d690846101c4698d6d07be30d402d88750d0e215c6bc48759ada15c42c8832309e221d430f48d3898e35a427c84f10a8a14dc4ce486598e205dc0ba80d70fca009c1ec83931aca0f7461a805b072235846b6803711a6216c6ae814b0105216e6b6839110b51f960438591066a0c8c27881b10ae608e43f28d6d10ca1a3431088758de21c82432c7e51ada0c8c19a81b1047215cc0d980870b2231c428184f9065613c46b483d31ac2108c20386230d0e35e413091c5126626ac31e89908fcb1f9461a81b11a2206cc69981df1aba0f5c42dcd61090e1bcc6be47e5836234440d981e11a650b7e0ba817724b5035e043859118e20cd41918013002200a406b8089186a216c6b687e50d1a117c43285670b7e16f42dd86231a6635946c0823900b20b7c02587fb19961dc49304865986a35846b6845f0d1a16441e188751aca179406c886491a71da48fd848705be35f43728d8090cb016c651808d19460cd41958d7904ca495c0ed824b1a651f9606b8d6110b635b40088013010e16446388d6923f2101c3f288650d0e179443ac5790c3e) (ReplayFast.packedGroup 6 0x9145734769890a0c8c19a87770472021c28184f10722108c0b180d70656097c3b4876d25e2491c973477782c600bc06b80870a060cd40ba832b09e205dc0d891d50082108c16f8027055a121412f87690eda4bc4925865d0d0e1ddc64f8d3b0faf10cc030907c8eef09140f48cb68edb24d449b8407086632aa3b4cc6d18c21d7e2198245126d121606a802e855b0e4c01780d718fa369420380d5072634fc19a832b04be32bc122893482c7350c01780d702ea05dc0f481dd03ca37540008d8d23aa3b2c8f28da919b212346f140bb819e038a017c0bb005e311406b87f102c61ddc0ba817703e607f40008ccf1b1900be3af802f055a035c3f880bb02c61ddc04384850fae215c2038c7d0ed21db242bcda5086210cc6db8cab0bca1a1c2dc865504ba079c69d47d7855a1d7c017848501ae02ec1fd87f102c61ddc0438503066a05d419184f909e213fc0bb91d50472491c3eb81f323a51f5e21888568edb1db463e402f82ea05dc01791d50fad12163af816310da31f406b80bb0fe21ddc43985b119221214071487380b60eb40f381f303fa1fec6368c6b18ea1dc476582d30106319409c8c6890db1d7c15683fb01ae1fc405d81630eee021c203886d1b4a21cc92381e703e607f469d89171a3121ce06b87f10176058c3bb82ad080e21b4439875f1b4a021c19a83230472244c34381e703fa34ec48bcd851d960b4c67d491386460cd411c81b10176058c0ba8177137e009c1f1804b038233445cc84e101f229aa439c68501ad21b63af80d701760ab41fd87f102c61ddc043833502ea0c8c0bb91d50472491c2ef8fe70ce2215e0f98d2c8ebf0ab41fd80d70fe202ec0b18777010e0cd40ba832309f20cac0bb8173184231042038c3d23aa08e461692470436315421880e3238a033c59082610e5231740f882d518710ab604380d70fe202ec0b187770a0605d427881770ebe308442b8c2d23aa108c61e886d0559001601b845320fa20440028773013d21b62dc86870bca06c4620865510da10cc612825d18621a144d18c79135521b6343868517bd0ab6620803702ee05cc62a8671086216c4439891f184a204440780cf2352216412182ad23f9215e06b875f1842058c62087f101761ddc0438335064613e427f81b9043608e40f892e9187206cc2df82d305aa30ac2628c5d094e245c63c8b19086231523afc0d701761fc40b1877702ea05dc3af81f303fa31ac6678c748edb10c4648476988661214630475f81ae07cc3b4802b01ae02ec0b18503066a05d419184f909e213fc0bb876d0472474c02d81fd25d20be468a81b305a60b543fd8cf5098a34c43b884a70106245c587875f004e2b948fc476d81ae02ec3f881630eee1db40bb817523aa07f44898d888edb02ec3b4802b01ae1fc40b1877700b61db43f987f50ff61dcc4098771011e020c0f381fd026e21b421880fb10ae2672663cdb719fe32aa4cec99d198e10d464c476d81761da406b87f102c61ddc0fe876c99ff10d469d476d99fe1db267dcdb719a233ec09c8e0e99ff05dc0ba8ccfa3aa244e37b83e28edb016c0bb817523aa00ac6c281e71a6e1db43b588110106244c3f58775011e329c21a8d9d123f19c42188452922704dc0bb817523aa36140b991fd0a8e219442b8499199e04d409c8cf88edb46a43b991fd011e151c65383ad086a10c46ce476981ae02ec04387f102c61ddc2c8850302ea13c40bb82170436247c3b4876d23f6204c67f8d1523aa108c923817702ea4754489804b1a8e19c422984311b12369466992df091a373a6a3cdb7133a367424692df1c25345628184f909e213fc8e98d1500b64ba416982d519ea0aa46984cff83fa035a48fc0d702c6247c02d805900ae34fc67f82d3190307f46c4491f81ae086c01580bb0fe2058c3bb808303ce07f448f8d3f1a3a36241698ecb19fe04e4669491f81ae09dc0fe81e7043602ec3f881630eee021c0ba8177123e114c40791fb075a16942d88d47072247546878d2d1902345248fc0d703fa079c10d817502ee10c42198d4723aa343c696891f04ba326a6a3c0d70436085c3f880bb02c61ddc043850309e2108c92380fb133b34b46ce8ecb19d91dde626817502ee07cc3bb8d2882c7035c3f8899d189a05dc0ba839302c606cc01380290b9607cc694804b19c6351c6828d6180ae039c09c80830ed2498c7894d4785a61f924cec1630176021c6a3899c9aaf1acc3524d478b220e4c2f292070d0e140c278833109fe0ef436a84230d4a1acc30f4c81836631e24cec163017613e427f83bd133a0b4c37b82d5097e4b124cec5df01ae02ec4ce83c70a0613c41de8423064613e419583870a8a32040fe8d8d1b3a36146c884070ce214dc5f54cc5826e069a640c4f109f215146408c9118ea321433883810a6e2f424cec503017613c41de842301ae30846228c55187a19c420385df18720c8c195838707022ee20b1c99d1862058c06b817502ee07949748c3923aa3b2c37b8d5698f3164419884ff0bca15e437986ed0d4926760b180d702ea05dc0f381fd25d234dc8ea8ecb0dee34ec66384891a8d213e359872082c71fc406b884f189902ee05d87f102c6313406b84f909fe0f040f381fd198a352c6ca85cb05a6267205dc7f102c602ec6e147e583fa365205dc7f102c602ec6fd8c8901ae21cc06c8cb682c7)) (q (ReplayFast.packedGroup 6 0xe4c6e385031a9e0cd41958cbb04be1d7a03dc07b1a1221546ba407b8f96140c088808700f632ea42ac5031a9e01a43f8c1e718a101ee058808500f51f2e0368c510a061f2c6a7450380ce3234023850300d631446ba87f10b2e072c42a8ecb056a1bdc6748e0b091637b242ac1fd1b311fc642a8c508a07021c0bb81750362019c6468047004e0e4c6e38cbb086635d406d8c5103fa366416a842b05a60e4c6e384f909fe131468484a71369021e03380d31919019e04b80871976140c0338c510f97079c6ba45039a9e01c40174067810e32ec04b8066810f025c3e58c510a0610cc6e3806d010d140e3f88d4f0162111c28184f1012e109c19a8323065608fc6ba825f048a2d5404e8ae68fe31f2c628809700d6021a3e5c0b1088e025c03e80e28f930b4c2df84f909fe01e416a91b7078e12fa3e3c521031d019e03380868f5749948fe47818ba24674443458f8bbe1a5a2acc32b2389128e6bc81e71aa510ee0ec84370866372a164c0791d7d0ab626e854484fb0b5425f41d98a0613e427884ff196632fc2188cae835b06b469982011a9506b60f381ef1ae1058e37a872081ef07f469b40d782c600bc06b8c2500e201bc6188c3503ca30e437680f682f3006400d85b918f1058e01780d7184a01c4618858f186903de195833105d9035e61a802f01ae310403c8c310b1e30d401780d7188201e419a81ad00160c8c0b1859101ee08e40bc81ca835b26ac61841798dee3b2c15a8c490ab2309a0b1cc35005e035c6208079066a002c191823f01ef346c97440e9883208fa06bc0b101c603dc61a80e9049231542e28243055a312461083cd187a035c0b1411d88061f6a074c11d055a31241e6802f186a30841568c4901ee03a419a80b10656099408e81d90032002c00d845f01ae30f41ec869b189a31442f281f5185a1674469861f0396309c964848d18b1035e61e868901ad047605880e281d302c40718447005e03dc03a8c2b055a31241c58c21011a307c029854301d204dc0b781671872309c073803302f200243aa82c90ef602fc21d8439035a14e408e8838835b30d40cf8381169904763ed84a3023905e60b981ad035e24ec46a81790a2a14e40c3811b107103a61568c490a8600bc07b807518563084046805302e6069c1bf80e9017e48c43fa827d18aa16c45188a99022e0ec213ec02f00a6308404680bf0f021f2c07b8c350b8a09f49258c3518420cd4191823f18a2088457340e9855a31242a18173034e0dfc01780f700ea30ac1c58c21011a30d40298335064610ec21c843d18aa17143d58c270f921a2413e823f18a21f1c11088ff01d11f266108c35066a0c8c925823f18a2088450b813b060230e23d5c00b11a509f632e868904fa088462840f7855a31241d3838b184202340588c35005e014c0058335065630c412f807b035616dc122815f01c6150c3d9843b0872074c3d880e911a6309a074c447183e00cc3aa80e901ee1f6c51a88390a71163e0f48c4c855b02c4071802f0b1e30c403a8c2b093a131c27c84ff074e12f46108c35066a0c8c0b982ad0486092462a87ab047e31441108a8b01722c623d5c5c516190ab6017858f1862075401780751856127426384f909fe0e9c25e82ad18aa10f45af42ad805e01d4615849d098e13e427f83a7097a30d42e282ad189a11ac5b5924b0cee3142156c5c518420ab461a458f986a00bc00581cf25d207a40f28c4d1872165c76581cb184e0ad42acc48b18b10b7e36c84ba855b0f3c3458c3d02c7492c06bc69b18a100be01f80e1005d00fe043816305be00fc06b85591ba9035e017803f01ae021c156859d0082072c0ff82ff1b190ab601f80d703ea000201fc58f007e058c16f85c503b6090c42b862b005e06cc15681cf0f56369466385ab00c20234219926e8f5705dc0ba816303661eac01385630b1e035c01f868305be17140ed8243086a215c017832309f20cac27f8173080e221c3f5808b03ea1f2440984590a62069c1bf838704fa0b5416982fb042e13140e680068f570224017458f82c600bc0d9817502ee0e4c3f8403f810e058c28184f1005e06cc156842305be156421a80d710ae05d40bb8daf080e00dc4368393004e010401f8d2919c6086c2c787aa90db32dc0ba81771b8610cc4ca87f08ab317142f284f90656156242bc16305be171404385e509f20cac42b8c890ab31a1c2ac485781ae058c16f843518c200bc0d9808702ea05dc0b988570b3a01040e58027072631f421980611fe614c40ff808b034e0bec63a485783ea31aa16fc02f02c60cd4195886d00820b7c42b486d805e058c436850309e206cc1568423010e0cd41918239011205d40bb80270ac615c434b862290db00bc0b18335065616fc42bd1a303b51dde18181290edb1b841734005880e0012242c0fd10fd058e24283350eee035c043832b04be058c97892e70ed31794924416381ae1db4195833504be1da41918777047200bc0b189010436027468e8933077e47e20b1c02f02c60ab60ba81770722010c013416382c61da4017850302ea13c40bb8423055a1fc604480268edb1ddc3b680d68ed31ddc06b87690edb31b40ee8c6a8ed30cac19a848504be140c3b483230eee08e40b1802f01ae13c497584230eda101c044817502ee009c4868991043610cc64d476d9a3232ac69d821b0866) (q (ReplayFast.packedGroup 6 0x1daa659c30d049932be8c491e6995706e41604ca7812e0602651c6110e45327e2708170993706dc6224c9188164442646c4e922f13226389820f0675070e1ac81c30d7a0b02624c5df189132162f98209044d1e763ce8718819b05d414387e2819703340654c81a57631f63dd879698f302c420e4c7588ba1522638c07503b5035e1bb82850bbe313491386db18821c0443886430c8e384417282e709c2035c9038025026931b62a882be98d711c442a4c69812e247a630c3a1183d30e61978321066a30e262ec32f06420b02065c0cb004d316614486a498ab0b04161804b039127764ee89e10af131462f98b10989b0a2435a91e29893138437f4c45850e009a620c6bd0df51f0e69283670f8530f660f800b008646dc1f44c39a31e4acc19d4c35808e346a618c289067530b61c8839307c130ae19d918f041e15e2613c1c3047930968c28382984301241d24c1f87d60f8403691b696ab0a9c19d4b198c9e15e2587c20f1d892c361ba833a95cf1e9c42a4ae58aa2072402083ea951715e454481d705c91aa6354884095131b5436f8578821f0a140874a3186b2070c105823a9357191432485788f6701943d9499d869a4b62251c5a7094510ee223843a9323016c1d644858696121249dc449082124de28d92e0926b0d248374933869a4b723fbc35b0fed247e1a88180807700ec76349178b863cf2489c34f24a524462cb81ca921b018c1544641887a19942d882490bc61902281c59f0a05021e1c980868aa3013c2a84903809e3cda47fc37123da49dc39848d5a4864b72469c0fb11670d440bf487f8daa1b7c96d48758a4a0ddc39848738a0e11842a2486da1ea050480248698c961cca42dcc87190a1412256c4ad0319215e28d8117031921561f784e68fef1aec38f409184c2099404890868fcb0ca418e8615047d1f3624d8f288f971b6437e47c98c3a1c8a3c4c37b0c961cba3bec6d70f111dae1be852d0e661cc43238788883b0df49024415882a107428246898b321b2231fc5e30c7d16be28f91cb0315140e02683a4894715f43be406782ea05dc03344198bca170c328433189ae1c0217cc4190c3d06b603780ce82f301241f540f78702260a06fc43d1b7d035e00d920e813f034c01740678362011c01340538b360f92015c06701ee035c0d68331046e00bc03c80f701ae0cc42ce8237005e002c0e4821702f2072c15a82b3035a01c403a8053066a13e419584ff005608046e18ce31912341465b802d0272027c17c82d504ca37ec2628e030492037a04fc08d1b86167419184f1087a10cc6fd809f1ba900ae07b80d7035a0cc411b802f00e2167400581c9042e05e40e582b5056601d4029832309e23594651802b199631c467b808d087a10cc01681391af235a404fc0830bca1a243b587730e4222cc04f4331866224446b8433184021f3206bc0f70a06035c61a8c4d046e2a2217cc5e501ee0cc427f81ad02f20b4c015820103e634a42ce8237005e006c005920703960ad416a86a4805703dc0bc8cf71aca35c443a81fb0b5634441d6859d046e1fec0178c710ee2002c0158083120604e4665417982f2080c1008d5c82f31f946b840f78b220be40d88237005e006c25185bb01ee1794343925081ef0be411b850301ae16bc07b8d7903fa367207bc50305f208dc06b85af005e03dc03c87cb00e21f2421e81788f9732046b247c9994e07f465141798b62140c17c823701ae16bc3e4802b005e014c1d687fb0ee205e404147c998e207f463a417985f208dc017850301ae16bc07b807100f2128c0bc86eb0f9607f409f8cf68b5f1bb4251c5af02f3140c17c823701ae00bc03a807700de03dc0bc84a3005e014c3e481e718e2328c125808d24ae35923e4c7f71a6516be17c8237005e002c2c881cb05fe0cac19882e681ef16bc07b8d328b5f079c0f58d5c846f011c11b42f98a061fc417c8c35185a07c461c82d30a0607c461c8c2b09f20cac27884ff0dee1bcc37684bf1892316462e8731093e16bc3468687188a151462a85370e52303a2d7c5031892127c27c84f10b5e1f2462245af879e121c61e42f98a061fc427c84ff0b5e344417c82d319ea1bdc37986ed097e349c6978d31093e177c42a83cf090e346242acd2709f213c400087c98a8a1a1429b8c0a8b5f07dc0f98d5d05aa0cac27c8857238a35e41698cf7035216fc0d98591066213fc6c087c90de616bc3948d65098a35f4352838b094e1a742c6885490af16fc0d98c790dee216a42ad22d13b617842bc47f1a5d234cc9768d108f9733e46538d891b2231d40a088688ebf1f2c3af8c4c8f971f2c6a581e11a511f2e0f781fb1a1d1d7e61881e3185908de2ce82370391140e042803e87a3041c163403f81c2036c01f40df894e2d7a033c0671bb2037c69583d118a20f746fb81f51ae90f4628180df8ebe0af406f8df700ce37641ec8ded19d20f442448db28ebf019c6ec80df1bee0f646f683d10f9636ca06fc3d11b66019c6ec80df18a20f6c6f6875f0f97121c705475f80ce376406f8c5107b637b41e88db3057a122467443d180ce37641e88c51079e37dc06fc2011ae901ee06f802e80cf01ec03380db191901ee628807b0a0734ac0f98d74810f05d40bb81b300f2009a03dc067191a140c6a78d7500f603443f8407b80ce32340bb804702ea01ec6ba81b1004e) (ReplayFast.packedGroup 6 0x107c610534583f6078485e5333a6664404733820321a14d0e1a6817e81df03bc083534183ba07cc72d533b83624cea99fc4e107d14cd64298b551ae630dc694c1ef1a69349e6948d2680e301c499a533986a22c22734ce5d26712c360b98b0c9a5334a40fe82011b2d34ee69d8e68a67b0d0c0c0533b836a08ea99cd0d11cce07dc82453378b3a189a99ac77f1d853c1e10e821b1e0d4cce99981fd03fe3a2a999ce6f0402449a998ce6503d6427a997c5930b2e0b02996c4cf09922942995c4cf099229d2994c34d04ea2352738d049214207847334d3b9a7639c40f481ff1cb139c669d8e5f03ca39c22b7c5610add4c9e3058611074939769938e5d03ba393a993c1f303ce40e2992c0a9004d4c8e2ce8e908f0b15743c24c2b86b230aa990c81b091d32466489122a5bb0d3c96e531f84de214a610c59b18414c768df818c96ab0abc5aa50a3a1464c740f181fb1cb94c7672781ef2071428e8448e8b03c2430a734ce692132428c1018e569cd34c7473481ed1cc54c760f781eb21a54c6e03780711a6131168c78c450675431e1248245218d4c6698a8e67028a3eea98bd0071cce04e47dd486d90da399298ad0d11cc6051c7d953138a1e12a2988c01700160432657c37d195d353e04e85f51a9e24ca830d0610e52418a987c36506c62b6a63ec09d0bea31f216ec17305ba0652986c1bb04ee3e4a985c55124da4c269128424a60f0bd453c53059fe23eca7fbcff723394c0e0848f94824b04940ea82e8a60316442cc86faa5ff1d1459642dd85ba0cea97ec74515b14bee0db8023003204d417652f98c324bde35c871ea5eb3fe4936871c995f05cc387918f195d48b62cc86c0853348b414c8182a5e7078c74152f183762caa977cff924da1c7a0a6c14d03194bb63708134a5d70d5c93bc36d24ed057e0af82e8a5cf1b4c97352e98d4e1be2973c6dd25b54b9607e92bea4631cac3619230a46b08241a387569c170d2c38c4c858ad248d20afc15f0e010a4e104834f0e0a1ee43ab8293190931466288bed165a17d460b4c519c1617c46284e0b9c162caa427c35d109d4b8e1ae833aa5c31d145b952df8b3a187a83ec34920fa467296cc6070c321df2964d2451269421e1a480f9210e24d295dc28d05c911ee23d86a4a5671a9c38c528980160e923e4c35d0f91462e8c5919c9bef136c370870093c737dc4f1527786020e1a918c31704fe48c283ec0ff20f949be3178b60a4d70a2c17352698c221c72930c11702a1497639f8beea4a7142c929525b8a36303a92bc3570e41494e30b92518d721c7205ec50b0e461c843028617017949262de8578a47b0c7c1734d798e7e2eaa18dc3751af10a6614c829506360892916c347245931f69348c7d25b91e661b686db0f3136ce6928b1a84b336cc3ca409386760964049522d8f221e5c08d87bb245948c617281cf049d48b618b8293044933e603e8cf8a43f0d8c1c1520f8d4e1bea906c59d23a948160ea825ea4070a2c19d51f9841646348f6c23b008e24428eac0410395474e2f78698a36b1b84094839f059234ca8d1c6a70df946761a480ff02fd461e93690d4a12f013c36350878f2a1f4414f507da33e0a82837c8810eca24d2696c3511a5a247a81ac23f04763fce0238d20808b011c02282be9fcf0d041134b198c9a2c627a7c5c50ca13cf635d8d809e6f399433f8e689e53002c0834da9a3ea36a2789c2c300960b02763cd990e3d3afe290836b03191f1e1b587c69c2713841f54e0b8bf22faa701c3b307d137fe2cb8593058937ee2cc86269bef25e439d89e89bdb25f439d89ec9bd306d40d982609bc714a439a4dd9a1aa41041118eda9b530afc6d481c89bab46540e44dcf850a1af435a8a8a9b971c4c90146218ace18826e3c12f0256009a618c711186108561ad921c8127024c10a4caf8a161c8c3028cae9b871cec53e4dbf88f214126dbc7a11b671e3c0a84cf586ea33d2655c6a7195536be1bb926a9b530afc2d082c2961b0a145864da5841235d2256c51b099612b26cec5f10e31086610c87569b330b042ce8c54829b1e843c7814c9b2b18ac6c8c88b0e55331e66386fa845731f41154d89826234c26c2c6db05cd36062708d7d8bbe1c0a0a7c7950f1e053a6bcc52b026206526bac6330f8535c663e82249adb07e48514d2d8f3634b26b4c6470e5d353e3cb87bb04511e363c6815490a7214c82590971cd1214e6a781ef03f640ba424c853109135961a18d5d81f605fa6a9c125241932be3868e110e6614b42e08cae9a570d641538d2a9a9f391c0f18e569a9703ec95f4d47874a3ce402482389a8715ac2b886509a7f004c01281069a7707f410081e72151054e0a987a09a6f11dc36986b518b112b623884ac9a67136c2604d31850a0b8a0a9c78f02a534be2188f4e9a5b220c38c4d2b84660cea694cd27187607fc6274d27986e357c1018d729a3b357c69a81eb186d346619782389a2b172403881da88fb11f42824d0f8c66300a684c351206a05fa155c2ab0675341614286db05c933fe035877e99f71b6c7084cf9898e0552518c60f146133de265918699eb1b8409882e699d31d4490f4ccb850a070c41f87111995338e1ad8ca2999f184c3fb417ba48605ea665c285107e0dcc3898a8a998f1b0c315872a997f1b6c9148720997718ac9134cb78c2a08f23b5c7330c86))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0e4823f086a34f46b181e71853034461f49f5912636c42cb81b11ac627d42d285b90b7e36e469e85e3249927d638987110af2177c4df464197be26542ea85788aa7224c6d8859701ba36ac0d88cad0866154c3fa86411ac5154e03087130e1e0eb42a985a51b721b362ef86508c8310cc38987110e1a1c3c40986cd08ae19046dc85b90af2270c39c89c6912716ac06e8dab1ac607fc10081e90d06361c61f8d3d23ca0b549c58dbd0ba221148fd890d05a633f2448cd3d03d2358a433c0610866411a432c8591b69216e06e869890b3177c30f47d58e261c4438681b1046e167464585790baa187a3a8c0db047d1c5e06d8c8e8d5310142038ceb046e319a316c5df1859037606e84c70c5a0e9c07083e68a030ad436043db98a608046bb416b8936356a06ec62d01ba05ac1ed86a70e050f6e1ed80dd0c5a349a1c0d1a70a7105ae1c0862d02d637ac70086e71c0905ae06e816b0a02364a0b5c0dd02d603741c086a90dce368a354c20307b61b9c62f416b9b4207fc6bf40dd8702037437a816b0dde38620b5c0dd07021aa46de848d19e605ac6de86ab091a33ca355c2b302111aa637780dd870218b41d38df50dd237cc6d680dd091a338206ec66105663fc42ce80dd07cd0e0623583808c7f130c486450183fe35ba1c0c3810c5a14046f58dfd1ae618b4389870f0c7e3d3c6a6463f8c5a18fa32fc7171c0118fe0f383db189d14061c085011be20f6c62b82011af51406389870f0ca2171428081e903de30dc1ed8d6e8a0335241ed8c33040234d21c0c3810cce0e9c31685010aba18fc361870d0e1e197c37d86610e52307427084dd150230643a38bd9060a2ebc9bd80fd19e119860258ec88cbf0e9c31686ab0c7f1b0c1f386f923ca1c021c0c62d0a0215746f587130e1a0e04700863f0faa37e231fc7290cc2197a1c0c7290dea365c192832d0e1e35cc1c3866f07022f62280c62d0a0218fc35486ab8dea1d42354c1b10e221c4c2bc8013039618b435486ab0ea30f6c69346ab8e1e0acc355866b199a358c2468d7e8d571ca44fd46a98026072c3618db11c02123467382b30df518fe2ce863f0cc218b43338df88c7f18b42ce857b0b6618fc6fc85d1108a47ec2a980d9197918fe2d0857b0a0218b431f8e010e52197e386870f0e2e307231fc5e30b660e2c38785d1108a47ec42c890d0aa6197c3a8869d1a1a330c03786a90d8a18fc1ed824318b6076c0f78d588d5321941ed8c5a8cbf1ca44fa45018b661b0c31683a7071613dc27e8deb1b5a12ec2c085010b3a16846f78df30cbe178c34e85d1108e211442091fb035624346a486ff05a6340a280c5810e26140438884f709de1c3438784fd036215e43548def046e187c42d8d6f07f600dc335886723f91aa632f85e3112627ec4e786c519d118b638987110e1e06c42cb8c2907b211ac22f84692742175c2bc86510c5a37bc6f886a91bea1ca433089fa8d531c343728df30cc21c5c4f9462d83621c4438985970af21c3c328805b0e1a4eac9d693b1275e16c41c5870d274e18bc31683ad138622443f986ab0d514ec62438db8a75b4eb470b86e51c294eb60d887110e26165c2bc870d0e1e4eb43728e0d0cc24ebe4f989fb0e7227729d6ce191b7a0af42448cf2a7570e9c27b870f09fa1b0c24d84bb2756273c4ed862f13694eae6dc8df1090e122470a82bd19dd4e9e386870f135e28042f88db51bde12242438ceb057a3832614c59718524e9622f93a0985330a49d1cf9701bb0cdc19280dc98534e8c62d8c3f1852317c3758487189530a661f93a518523b2c9d353a98bae15e29d3c6c307b21bf29d2c48d18b54e8e61f82bd0de230a42448c4aa7431c4c386868d0c3d108628084ef084608dc210539f879a375a06ec0dd047d4e7692481b10b464d249cdcd4d03ce35ca9ccd3491a6917f62f1865f0bf94e5e61981e9186d49260d8859724914e5601891f6a6931c4c3888393269117ee3c586a90bf54e4e34186691af50be6389870d0cba1a0c33b8c4705f2314a9c8cd830d3a35fa924c7130e220e4c924538f81aa32c2654c0d519514e36389871103620e442d18578a71716042bf8dba8f5710142c387ab08b14e2618291cc9b2314841b48d250c7a1e946c8538781f609646ae538588ca185434a4da58172369290ec35b0a1248727f9c3710e611f8e15a8ff28cab0d643f18c890ca920961f98426895f209425748cf881600dc46753838cf2433a9c0c27507054dfe3a08baea5e34bc45d3518ba3160e0a9bec1bb05ea41029bdc6ad175d4c1e9838ba6a6f307f40fb904ca6ef036c212537580d6076a794c0171e514dce1b88353070d4dc60be936f901614e29b6c46326d7141c91b854486130c246c05369916649140c65367926a491442b536586ae328a9b1c37b0e5d4d860dd8000a6bf1814762535d817241ea6bac0b91ae94ce61a4817ea5f30dac0c84d0585fe341206bc2ff01ad21be030886e9ac30d0c99c447b86ba4be2147c28f08f5245e03b8916866b0cd401585ef064608fa016c02d1ac102466f4809091ab0d3446a5357a6ae1e7a85ec1f503ba42f272ece5d1ce14d6e37084baa6b30d340c053578f264cf29aac31d05cd4ce61a69338a6a739940f0909ea6a3144c28a850f15a94d3e3c988d2a69b167c1d2534b86c6215a9a4c5cb0af14d1e2648bcc9843) (ReplayFast.packedGroup 6 0x12c43658c5e8123313c2d685a91866317c16a8d2680d701ac61b80f700d630fc2028c4f0afa198c31585ef0726111c2108337065a1c3419984fd07b6233c3498b5b18462fc413080471a4e0b4c048850101e6316c15986ad171d01ae07b86630c5617bc2238421078215f425186930bfa101446783c900d603441e28c870b42121c64b406b8c560cdc196826505922d6c124806a8bfb198c3158337065a17f40688265059207a469e45fd8bde0cdc192823f18f610241108b128947128c2d08d630aa735fc1e484871add128e02080f70cc618ac2f7844708420cb438781b1269207246b18693233210145f98b5b0c7a2f7a1e2c0410392085c2be80f7078a31ec20484a3109217f21e2c0410392085c2d3857d01ee10142fe878b108e4a5a1e0c0f70cc617bc6d884051ae636c431580f7088e1a4c1e48deb078216842438e00878303dc22384210c560cb40d8934915ca35348cc824716b503de00280f7078a17bc2a983c10faa038462747d5a4924e8c62143c18aa600141e08da71b8a12363ea8ecb0a0212323eac0051b1600140fe8d66878303dc2a992491ae601f469381e70782353232fc2011ac5154e07b865f0b9e154c0708d268aa71f540708c370782154a3eac00501c2310a32fc0050c7e03dc32f83c10f030804694465f80fa197a280c7110e1a168428043c189ee13f42e5807905a60b548db83c1097d197e2e78d2687b7090c12382c918650f1600283c51b4e37242ce8d6707b6371432f8c430082072c0ff8d8b23ca0acc246cdd1091a335a366c1e91a81197e1ed8dc50c7f08046b343db8b3a4e921e2c1b124920f6c6fc859d269235cc6a681e7078a313a1edc1b10c7e4d242ce83c507b518fe2a98d3503de038461b455383d208040708c3281ef00140d88dc12492375c07b8ddd0b3a4d24261cd6b03d2351207bc0051b8249246eb86cd000a37049248dd701ee37946d585810986351416982d51a02379c34e85a91ad619dc2e8884524b21b2c24f8dd30792080462344c3800a37049248dd703d235aa07bc0051b8249246eb87110e1a06c42d093490a0235140f68d8e81bb1c4c3869336800b03742a9800501ee375c32f8de5098618fa366cd8f03fe35aa261c59d1ad607fc6c78661098518fe00280dd1bba154c07b8dd70b0216ac6b581ff03d219dc6c78d4505aa379c169863f1a01197e32f8d6a8d53080c623465f840207fc62391e51b1d03de06e84210b2e03dc389870d10b103de2cb80050aa603743898711036203dc2bc85bf1a8a35ac0f381e5188e363c8f28ecb0cbd130e2468cdc81ef001406e8ddd098637846b586650026346c19b8325047e0cb435486951b1e0e1c07b44c38bbe130a354c0050aa6037476587e30cbf33742468de489871c4c2dc870f0ca10016389870f000a130c2dc86cc8987154c2618405080e1aa46fc82371915130e00280dd08420e9c38684c300721aa46fc84c51ae610d433e8d4d17e207941f28d9723ca197a354c0dd0842130c01c8005074e0cdc192870f098a1aa404b823f07ca01046ea44c58e260cdc196870f0ca2195c2e2825e898700142a9865d098a216c11b8c8b0986318c354c4350b0e1aa469a820101a230ca354c1ef03d2034461b458798e607a463744c38b0216ac2618866898b037434c85530cba1f5c002859d0b0e35cc2628cb9086a3532262c55303ce07946278d9723ca1984700848d19cd01ae65c8ca503d23282002c553000a01ac32e84c51c1208dc64985df1bfa161e2d585810f01131600285530b0e10142628c5700b600c48fe87ef23521dc442386a91af607f40f380831b3e355476582d319de04e468546a99bfa16ac94b44c58aa610142f7806b000a037421086930cba1c4c19b8711064a06c42cb8f970c8210cc2628cc080d7001406e855308421c4c38881b100723824202806b1bfa165c6bd867d13464ea2035c553000a037421080391c12101433a806a898b034411f406b81ba0e9c21084f709fa35ec0ff81e91b3e355416982d5098a342c70b84a717c9001606e8553084210c4449800510ca00e46fc866917be03742108553074e224c218800510ca00e46fc83e5080e323c354855d066e0cb442f806b03b6034413246a98aa6101c06e84210072323c6bb81ff1b3619843f186a9091a383201cc7130e1a4b7a002c0dd0842154c1d3889308621c4c388870d036219744fa82370b3a189c10b8005007247644ca83e5080e31cc0ff87d518ed00e62a98431046e037421087130e1a16743138217000a15ac01c840718e607fc1008c7718461f5633091e50d52123464b40398aa610c411b80dd08421c4c386859d0c4e085c0028581007247f48d48c28800b001464540398b3a08dc01c803718ce1f54639866103fe31da614c4311022114a4fac0dd0842154c347889388621c4c38881b10b2e224c2bc8995080a177c389870d0c3e26fc3388d769127165c21887130e1a16fc2e9861f10ca217e19b832d04c2217a432c4050cc62f7a42fcd511aee19c41238b628aa7037421087130e1a224c6d8859710ca224c6d880dd1b561c4c38785530cba198c64a8db88aa703746d58c2d1b7210c46168db90b6203742a988931b62165c6d584210e261c440d8864113ea102442f8c7b0ff20eb402d8c28985b154c2f788931b62165c38983370e220c940d885b90af2)) (q (ReplayFast.packedGroup 6 0x38542458cee8123000c00283bf012210c421b938e812313dc00185a3000a0efc1ea84fd271a01ac2e484bb0aa200b42e78f390e260e44388920718ea4e4c5fc80911b9a385c24d8df0812300b400185a3000a0efc1ea8f39271a01ac2e4871307221c4490384f709fa12ec9c985510b9e31d45fc809103fe0fec84b80dd0486030a06ecb6304de09245e182fb195102466b38d83093635ba035c0030b4600141ea802d00d634d46b781ed1abe47943308d7f09163332035c003005a168c00283d503d201ac6a491e50cc235642458cc880d707a40ff8d38805b001400185a307ae0f546f5802d23ca1984700848b19cd00b6002800307ae35cc1ea8deb005a3714223938d0b4615441c887130e2213dc27e8d9703ca353490385c91bfa381425d86710862126c5fc85491e7100b61df8002800b000c002802d00d64e74001938d1b8a16fc6b381e71a8101ae01680050c7e06c400185a32692173c06e802d800600142d181b1188649240b44005805a111c389800307221c442d18005240e4e342e485bf0e1e1a5c03582011bfa3814338827c80d7111c34b870f1ae635ec6c1939304f900b6223871300060e4438885a3000a481c9c685c90b7e313c62b8c5f272610c434b870f02d50016001938d0b4600140168c3705f219c462785b918ad00b6002802d0d0619c407b800300d64e32016c00500064e3484b802d012235ca016c5b90cda35ea002c00500064e34016832d078a35dc6b982370b7231cc6bd8e0f1a3a3b2c666814707a635ba1e2c003271a00b419683c500d716e403543c5800a000c0f38d4d1aa2355411b81fd18de34e47078ecb1992051c1e98d48865b0cdc1968c371866313c2dc826118ae10c412385d516c503760489096805b173c001909701224e5a002c0030b4606c4002802d01ba05a41e28c4282d330dc627934902d10f16002802d01ba313c61b8169005a001406e8c4f0cea000c2f78447271a168c1c887130e221c3c90385c90d26315c62f827d886205ae3948c0681bb000c2a885ef066e0c943a8402d800600149c685a50b9e49242dc85bf01ba0f5c0164039886610c4660402d988630dc62b8c330bc610c412392551c9900162f7800500064e342ea802c800b001403e844700064e3401c939d01ba0fa427b84fd0b7216ec2df84bb01ee05ac0f38d6f1ace360c218849b17f105ae27b84fd097635046a4843102d62fe207bcd7b03ce355206ec67d0cc635cc2dc8d7a8073173c002807d088e000c84b85a303620fa49a48090800b000c00280390aa217bc19b8325047e034c262409180fa0cdc19c832d1a4e080499a403980060f4c2f7802d888e1a62002c0030776111c1e9807d0bde4e342d28551066e0c9411f8693000a19f410081e71a9a172469387e31b8a38046fe8e050716016c2c284310bc61a741d689bb2219001600183d3088e17bc3498551066e0c9411f83bb00fa4e342d2909706720cb46b38d7b1ae60e2c02d84310bc6198c2be83ad1376349c99a87f30fc617249c888408007001404880790b964924001807d01ee111c1968333007246dc1f584b30962136468382e7005a1aac67340398362001404893490af600e4924800300fa03dc33a80dd272a46a442382011a4e0b546c185a90ba1037632f80028123000c00292490f024e6a035c1e71a9900e601c80052492000c0d88d731aee07bc2ce9398807300149248393000603dc22384210e2206c410081e71bf2353401c80dd0b964762002c00300fa03dc22383e5000600142468da6800703dc2238421000a1c4c19b8711064a06c400185972492369c6218f9700d602446e4823f080a09f46e6864101a20f0213ec7130e2216e42bc85df1345024607b84470842177c01c406b800a000c9248d6701ee111c210865d0cfa00e46e44003800a000c62180051b8a359c366800501ee369c6e2806b1b92359c0488c7f088e108413e8dcd0d26034443283c1886e32c213ec00501ee37140358447086a1a6426240918b02233c34d86cd1b9a10d4658406b800a369c2c080f7088e108411b803901ba31fc6b3865d042e00dc20388870fd646a43ba8847011e32c436684351b9a169c2e840038362000c035809118a616749a4939682d307a4619409184fa024438b827d07820f2404887131c12170c2c080f70e1e221c8d488470f0e01b42e885ad02d23542048c3930e261c440d8859d269215e42e1809087830e4c3898711036236d46dc859d0b8615e213ec1b104fa36d42ce9349112109f62d380f70cd216042e888472352221c0d88717046e16749a4858680d7000c1c980f7088e108438983370e220cb40d88df91b62313c11b859d19164d242bc8d73080e35342e18dfd04c2091c1e483b3011637ac5ab84cb145d000e035800304fa36c406a8cb901b635cc34d8c8a84fb09f46dc83c9112206c438887130726170c2bc85a11b5a36ec07b86750afa0f0416982d519fa36f42d4869d093e212a1e0cd6303fe361a13ec3c9078201b40b4c1b1269216842e591b702d213dc27e82d304f90f061c987130e2206c404885c30af216841e08d590792121c6a443c183d2154a048cd5503d235ea001c06b072603dc38987110362313c62b8c3f0afa19d42e18389080a15e42d08c5b01224a5c4238845235249648fb84870006312c2fd8555272e170c03c91b70932) (q (ReplayFast.packedGroup 6 0x14fc8c44969869a08840c0495d869a31f24acc5f5133923c60a6810d04fa350a432c27d0219216e0a28f8e84fb33ec13e45e3899a113444945878f2624d213ec27d253e0dc413e802500361b8c432448d822e10861a4938685bf0c0442d427d832e1b3c16f8421139e1384264850f07260e44478848d0a72111c13e448d8d9e10842468983107220ec41e879323024674088895912b91236367842106fe178a210c19f09c2161c3678749091a08544a580ff0db60c0c6d786fd0d4e10822c3c4e10b0e1d240cf898892b30c0c33446cf99f60f6c29886cf12a30dfc0d3493f885a1f62487cd5d01f61e3216fc4db05bd22462668891269523b6463934b13a91d461bd8750919f0d0c45dc4cf0a72202c6ae48ab86fa1b8a016c0010bbe00160168004913f224469248938a72202c49a4891a37e14e2367c02500361b3c0cf88710336219609a885f86ee0c0436d885ba47a49da367c6cf06ee489c37183db0c9633ec4bb88a71262238442cc36726cd1b3e36780d712951b3e1bb80250036067c4389277060233ec36d831f0d9d1ed61a987b490970bec9b947b5860a0e1a3b6c0f902a115562aa896c8ad7025c9ac41ed9a4a0fbc05c844920f5076e00187b4821b043445d81db03da25f42b582ef1a7e1db2424c35d0c261c7a2fec35d210915ae2fe81ed12fa0d0c0bf87950f1e04342b588ba908f06ec13a90408fc71194196c50b0659124e8ce9091092504361ed810c8ad704342fe8393072211ac2ef83e519f20f820edc10d03da25f43f189e7068a17f42b5801b11661e4c6f687e1108e0e0c1788959244e15f432581da908f09bc91c893e8fdf4d2c08b8db68fc70d841b28363127e27b443488ec8f8709ac3c0c209082302e43e141cb88961042086c02500261e040e5810d060e041a3c0c9e103da25f439f89ed0e8a279c3c0810d0fab1aec1ad8cbe821b0094009810c8f0307b44be89e10e8a279c39f89ed0f021b6c914821505e225623c0c1ed0f0222ec4be85fd07263f1c0cb88ed06c61b6c43892291b5e3f444e582150a1a129c4ac878b831a1e1e922919c8f0304dc3baccfb034d1db61798959050a1a6a0e5c2ff03951c5e1c187e10aeb1e4c6ae41cb8aea158c2b5857113ba07b44be8013039609ec2fe83931f263edc38b8fbd03c63e9c16a82d31f8a3e1c25389cb09ae49c238bc5fd07223ed437986f71f86121c7dd41ed83da4bac4f341ed93721c5c49f85fd11661e4441e8d2503d91c5e38b89ed0d9a25642fe80250036004c0cd88ed0602067c45d810510e2272c09a811705ea3e223a8c64b04c91c5e1b7819f033622ec476852106d60c0436689590bfa0e1c18f835713ce4da49b381110eda272a366c35324ed198e1b886e28bfb198c2fe46ab8a3e11c4573934a8d53142c10a466389c2198a34dc6bb0ceb0d6c1614669850a0ddc6c246638cc6161c4f3466381ea03fc4ac835b0d76197e183917a8c830db4171463f8bbe1a622fec0fb117510860a6897d0a1a260c21084c908e225c4249844d20fd161e0a68587033e25f41ed8743130517ee2fc899c8bc7067c4c14587829a15c42b585630aea1d1c3a283db13b915f61bb8d04898b03ec9b8448d89d205344be84c5130636bc2464555889225c2262c3930722177c23583e0829b15542ef814c872f1e6c42a432d872a0e4495c414d80360e541c883970afa1c3428484c5243a01ec0b485050a1a148c19681a503424b1403e80db2366178c2c3814d06d626d44a893671161178e4ed88fd131e25a446685ad86c64d9a0a6c587029a273c39f89768b0f23c439f88e0829b1c1c1b585ad12ba227c4a58587022e03ec0a645ad88e246749b3879b10aa22aa196c01b0afa1424196807b89f201ec2a244c58a121c341ca839709890cb6386832c8b0f0bc439f89688b0b161421e84311e8d161685f84331e9515f62be85818a4a36ba2bec57d0b0228043a281a5131d160639b873f034a26222bec9f313f61cec0d289828aab0e4c1c8890f07cd154e29184ba8a9314248f944c582e613122a0c6c10e0514f60fa81dd218503a607490ea8a03148c25e44fd8e72262227bc36f23fd13662918544898b149c28244c3891a260c3a089fa891b1d2424644b385de468a258c3552399128e251873d0e7227ca251c9fb0e862802246c73d131d10864c189770e7a263c16fc52905bd106e4df89c70e7e25c2196c395072e0cb21edc3930722177c270808b07cd0f3607d8395072235740be834d012e469449143c58a0e4b32196c5410a7a141217cc35327110b7e1c9839705bd09f604583e283db066c47641798f2a2074248416b8a7e05a63878525231103de8c988b2807b00f40bc40e9a20e129c80340dd859e49f2061c55d0ace188a035c3731c0d00b60fa800503f2433a002d12103e243da001c00500d6000c6c78d6b018607fc6eb4003805a00140358dd30006425c2d182b50cc237942458cdc8187000c2eb938c81231b7425d406b8006154419b83251e72106c074402d80060f340358005005a375a035c3d3000500b601680051b1e000c1ea86a8805b0014001806b005a0f5462382011ad501ae1e68002805b000c9c6802d0b7e00149cf402d800a000c1e6802d0dee375a016c00500060f3426140058006168c00283d500d600b438983910e22481c0488d7b1be207fc6cf91e50cc2) (ReplayFast.packedGroup 6 0x32e00980ca914f004c61c476b80261daa447c01319951df6009877c90ff004c43f46c980261b22344c0130d11219600991d88fc7004c545477f802626aa367c01315111b1e00988fe8c5b004c965462780264b6a2bcc013236115c600990ca8ac7004c93c4559802648422aac013240d150e00991e68a7f004c2bc40278026009a29dc5290db21cb227ec88f10cd137e26f8f7f0866455226fc431086e3dba262c2ff23b5130e3bf82e68947000c2518c3b03e230ba251c00303e607f468b441b80b64a4a1cac39508362dac3178b6e883718f43198c12872b2ff45af863117f10e4e07d817c808b004c1b9820b050a20fc0668177066a0114013931b24090e461b88de284fb013c2a88ea70d8d08a62af859b084505ae0dd822882d3004c0519324804b4cb401241618026167436440678026019c017400f801e48ba0a6c68d0e3d043606481a6804b2f242658a528027004c086827d0049037e17e886a8073058438040258946004c08688f10985004e00984df0299008640e8800803703241bc91bc8027004c086841b00361b3c25189710e82271a00dc41b08d6004c086851108361b3c00d87e300421d0431689af119a11249b791828043106c00d87e30026043428884a30aaa131200dc0130946043420d86cf09f9004e20d816b0ae2158c1ca8391029a14fc2a1853b02d2004c8c4870d00360084069869512c6108c313402182d600e200dc4a312e221944e34013829a14fc29d81690a8600940098107083619741c9801b072200842ac809f01be271c43288b101f61f8c8a38c9919a6334466c80af0fae3192432c73b138515660128013020e128c1c988a712e203ec4988cd3086233620b4c16b02d1106e0b5841b10ca053429f853b02d315640b4486590ca106e01280131246053429f85430a76041c47b841b119a03ec39f88be8837128c1c9893112da4624669841b19b125b6251839319ba335c20dc431083524c60b5893091ef00940098107094605ac45388f701f624c66768cef2311248e25184c3021924261bc9064919b03ec46648fd8a4a1cb247bc4a31306263c3178970894723c40d2810d25d6128a17dc36d05f523c60b588ed88d6163a470c34d1ab90bee17d8ec2918f231c826905f03fa394a463c8c71ce607cc86a48c7a6f207c473544a384fa128a421c36b10ad1aae42186ab03e207d40ee90a88d57248c0ef8d6c8877177c38043c586e21cba1e0c4cf0a710cb6111821b21f1076619b89948073076401c8de1087a32d20ecc16b072637341e08dc081bf05ac1c9843b03b2037c6ef432b8156108a12dc00126824d4a0b5c25b021a068419588f102d6096c0868461078a18541968d610a0e17bc015816912fa05343558989118e23dc6ae8791107a135447646ab87220e542838423012e053448f8791107a1aac4c788cd11fa4d2c26a89da8d57053439d88e1114e0dac42b84d512ed0f6e0f981dd03ea397a0b5c16b0657096c4da416b82d6096c08688f10656192c4988971033a2384692879f0f2626e48a3898918d22422195c16b12fa23844c7896d06560dac290870704b604340a6862b0f221e6c41e8885031a1cac4b883ef09ce134c25289768657096c086814d11e226e48a389891166137c07d88a682d7096c086814d02d625f41ed832b09aa26ec383873b11ee26a446389d50d56270a4ddc9af13b6233447e8a01138e1c143554963829a14fc069896292fb096c0ce810c92c7006c0179189064a0cdc00182388657096c086814d0a7614fc478801b002600843869147231202bc017416b91e2096c086852508da05340b5832b00561cc42f7894b8dd61a62494d0312082079c7244923a132078c869490992fa05321e6c47101f64af43ed425b91e20f34491825b0a2624a41ed8741098a1ce43678909137618b444986cd12c5242647883cd1246096c289892907b61d0497584c48c5b131c31644c58d9e13f44b6862d098e229c449894b098a333c04e890887b70f6c478492984b61ce43a083cd0aaa24a497589a89253096c39c83cd0e8215540cf89e11a7e24a24f0c19b25d623da494c25b030a067c39c892311e20e4c012801b072218b426b85df026a0f9449486cf25d626ea494c92901f60e4406d8ea5080e3e2a494c11725d6275212dc92311e218fc47886cf079a26bc2f7825b09fa184c49486cf133a271a4e5cc252695096e47886cf079a26bc4e588f10d9e0f344d7825b013a273c494425b879a004c010825b015e273e1aa927684b723c42f7802b0d0e248c1c9839119063b8478283e503fe07a47768ed5070a096a4e5c449138d26fe26784c4924711ac47843cd91e211941e688f10d9e158c1c9801307220cb427e85df0c5a13841f284c7137601f434c8615039200044918351000a0bbc48749238026158c0e48001124606ec002830512c526ee463873911990f361e691ef11e113f627e8a010e8e263a27ec74109f90f3647883cd088e0cb436789bb14021d040cd898893771b3c39c87470336263a1e6c8f10d0e111c3678537079a1ce447e8393072218b426b84e107ca276c466807d022e234c07d814e879b1b3c223832d140223dc1b5862d09ae13844ea88c710ae49141e648f19a86219426e88f093732424499896c936b069408649a38162025c071497d8a4a1c3c00d802f12f92656001823a92fb)))) (q (q (ReplayFast.packedGroup 6 0x15ce18389a88adb21c436d8cfb13a115962b9856d0aca15dc44d89dd12f127a6178932893bb27a439f89dc9333246446a899893c70274640893291e7148c26a88728fe3278c3f888f3131522b60d981b1125227bc4564c6f86ae02f2634c6970bca1a62616c5231859248e0e0892298cf0a2c9514c6580f220d2631c5a30cc1317e36a828d05cd164e2c985910e390ad615a8d2098b705d42bc833498af1d0439c8a5698a7425c2124005800a00024f0c3730416097c0ea870d06ba27842bc8175240527861ae870d06e6082c19a91dd13c1313e7e581391cdd312e1b9832f051a2a22196c32d1dc122fe17f88be92c713244b14233800608ca03dc4f100f5311e1368da4988b000c7604835800620d21cfc303073d19a617f86689887148497c433786520cda61fc0031a3d30ee2cb91d483b30c940ec4b0f8c122c3a158c0031a2505960b282b102110a661a68298852709b414947e386e61f8a45fc373117d30e60018d2a911f0bfc4474c37a71a3e125aac00316a9229e1818df68f330c043cc4337866e229a619c28d0d4927460db81b313a124761ae891c984b02ac65b4b5f8e1a4b8a4fbc9f709ed27f61bd833a93ef034c11c49ef836606c44bfc92903ba07cc72c491d8c264cea0dac1b3036a247244dc89b13161cf44bf494586ca0d844a243f9a43a0fe24ebc303236924761bd891c93a34bec18182e493630dd46c440199362068400c83f9184a0c740d981b70dc20b924e3d2870a8926c617f83f889fb10cc27e49a588e2124a4cfc62b082100660d083f90366006401181b705fe309418e82e3033a04d24c2c0fb26d10ab629282ac92e709ac1c1495f8f2224ca49cc523097d24862859268923b192c130424b8496092484f48f9836606d41bc88e691e71ce44c2489b8e921d044fb47f18e8e1d044fe464181f6226a111cf931d56088c7df43dd8d0e413a01fc36d007d0e163c8919c807f0c0401f8325070d00fe00881b5003206dc00f803f06ae0cec015802f0bde1c8c057403f87ba19040da8019036e0e1401f43dd8c821fc41ee88f3123a24841a983f90e862462479c5df036606c435543dd8c8223cc0d981b10d5617bc06d83d707ba177c21288f913de17d44d248f98bf217cc4cf47f1836a00640db803f807e0cea320c641036606d40db81b10fe20cea479c02b0c82463a473c0c904bd236681c81e9211123260d981b11f263e440f48f9e9187417c86a821b1de119061c28640916b24a4456ce6303c24262320c19f0336190244dc0ff113519060d98019004606dc1b68b5f0c81163e233858e8c8306cc0db86408f5f0d8c1b288f887f306840d283f901f61eba1fcc1a1033a06943d78023002204141fc48958db225f21fcc895128e0fe44af85810e76259244ac5650aee0fe4360919d0f2220f444a86ad130a23cc9a589d10b021b844fe873f12fa27ba44ac5650aee0fe4360919d0f2a207495f8581112a26144b9898b0e6e1b844be897e912b06cc7d881b11f4646743c987e106920bcc83e831103ba0e0a3d7c3f91186228c39d858111910fe626e83f88c47147c4a943f991b2004401181a1020a22541fc862309960d246ae8791107a11a428485450a92148c4eb89b10f8e3494058893906e64b4a311c3f90a12006407f856d034a4674451879106c620f444284690a8a15242868523119206340c788b5236e22b424e849f1fae10dc39543f987f203fc284856d003206948ce88a30f220d8c41e84690a8a3f6c2868523031e22b48db84331fb10fe6284801900f61c342b9801f034a239c29185450c46118c35383f90f5e124a473c0ff03663eb40d88f9d0692061400c8023026a3e3c08b897305e630da44ac0230022068408288d9033a30cc1a4889501f214244e38895036606c447384cb1f3a3eb461bc1e1121d30ce0ce889505e6069446e4c2f88b61512616c4670a8930ae284887308c218448bc421f843e3fa4839439f82520e7a4a9c3ef1e4123660ce88d90342226c6148953022e008c00c81350022042c26580fb1f1d30a628489c78a46271a311c5090ae6159438e916b08da118c3114c258022008c0db81b1020e0afa611c525254d2f7e28a85210a3e300a5afd2ed05c92d6e2ff8b5b238a13a427a91ab064217b25adc31d065246ac27685ec9633112c2214ae7867e09ec572c2f107052a2e2988a8b1e822982545c44d089e296a544c2650d92097a500c53f130616e41f040cb84ca37a4065425984b222ca4fdc7050fb127d69a589f38f3e27b63c98d64937726ec3c8421384264d7a4f3d2bf046a215a4edc20b13b5278610591bd13b7097c8c68161047127561b18db70319271e234854493870d6c39049bb907a34922a1c5250a121cc42a191c493734d74692449381fe124a256c117095908d640e87a0846708cc11a833a936b149432b49af8e4213a42788731231e1df24d5c6e1025234ca4d4c35b0d763b1a4cac56705fe0a142b4855d0fc5263e2a89323084926261ae884f08f646ac303853e8a8717048d585e50a85260e2f285c30a7d25f626e89778bbe1be24b8c6db23c125b62888acc92c711c428784aa921b145498e85388fdb243425387ec9263012461083a50b3e1c92009c0131855248e0098c9a91ff004c62248f780264b62478c0131b8d233600992e6817b004c05e48bf8026373a458c0131631) (ReplayFast.packedGroup 6 0x27243998e110c561b0c4db84458e0a0e3c1c5838d0a2e20b42578763022231e422244af8e0a0e3c1c5838d095d31f61c4838f01fe125263dc19f117131de0cd88ea98eb0c1c37e48d1871e0e3438388d098e7472422245798bbe1c042bc91ee985b133c61649fb8e8227ea637c4cf1149316e26788cb0cc630b626488b693670df437189b2985713244ba4a0187120e3c24849fb8e7a26024f7c51d136d278631589a712dd27764e98663130d14a636c852909b227941c5838d254e14ec70889c11286235c31588f50a2202e422291c9031d27161c5838d0a2210fa4d4c6470a75269e1c5838d089a10fa4ccc389071e0e3441749958d4e4c824c4c7470e8227fa4c1c44d12dd249649283bb077e0ef47454925924a39ec1e98e7c924b0f541eb91508ceb0bfc33a402187120e3c1c68020920f03fc2484901822248f2010c40f00421242478d28f1165239629184d50a89238e34a86b30445235e1b0836311ad234629087da905f20bc248489786860bcc9218934912b02e4480454386f6150a26cc897112a23c426c819d0e7e23ea44bc89508d223c426c819d131215244c14895833a234426c88ef09b223c41c4838f0342225c6b2895f01f61e54265881d11d2225424a48d189b223440ce88e491a3067446884d911f6241c47a48d189b20e3c1c6819d11de23ec8a387070a3a23444c5892511c5262e30891ee931313640d0889711e2131c4af49838e8a23d24bcc6a709252596284854492bf0e241c7817981f605e46b2492d850a33d2483c73b11e123de0cc88ca91e3069426c819d11bd22be8488d5c89b3136445788f709ba11a42a488f089b323dc26e84d908d21522480c38b071a147c8e5818e89b30d8c23488af11ee142426e81a11196240442b84d913b1240645781a113e6232a457c46909ba06840d288f70a12151429188af0a420dac383838f071a139c3d389070e0e0e3c1c6852109ce1e9c3ed879106d614242a28523120224b445e873f114924b642b8d6512e9241e4548857132d24066518c2b067a329a457c8f70a12137423485450a462404290870707160e34457862f089610fc45f88089203137447b84690a12151429185210e0e240410a8906920306844804925a51e24ca483c52106d61c1c1c7838d0fb6251c3c88117126a2552480c38f071a22f48a387db12be2262457c901034222ba480c925136523de234890111ee24b4382838f071a241c46987910fb6147c4d949078a360e3c1c684cb13f6241a48cc6cf0d2d23de26e85230a8a13ac496870512020e3c1c6891911ee1f6c3c888d29233148c4968705120213741c4838f0cc61b8c36c835f097e04444a3851f12de359407d8795103a1d1424a89191379251e1c7838d09ce25163d3818c925b240426e838f125a274c29184690a8a141c4d380fb034a261c8c1879b1382147c42a870710e227fa496c901034a27d44c349258a361c1c1b58857117e1e7a483c82311b124060d08901120e160439d88ca923b1b0c48cc6a712f9241e0d281a1114924060d088c491f3141c61748958d4e225247bc51f0a422712478c1a5131923661c7838b022e12aa29ec53d11b108c61188b54808f082c18f828b047646340238026919b13546164675850a19d2464c20b206922fe1c6838f0fb10cb6783832c916318548d048ad8c261a52451c6ed0e61226e24f849b2019223e10880948097012c488487f81563232432c0c904c51f8e8069015093640423bfc69d256100460088c6e8efb00444f0476b8022316a367c01113051b1e0088a008d1b00444c445438022150a320c01113290116008804482d300440b4462d802223da313c01111e115e600888cc817b004405e4577802222fa2b8c011116115b6008876a8acb0044447453f80221df21fcc01110fd0ad60088864846700443f1422380221dfa0dbc0110d9d06d600886c68367004431641b18022189a0b6c0110af105360088570820b004429f40278022009a01fc2330391006602782b48023004400c803f13160fe444d403f833e00440d0856d0ac9008e31e8780803f0bdc99440118022006448e803f029a241c00f808b0bbe06dc4518947037603e44644011803e0044011808b036e04120a6c1b30362251400f816d05de006448e83f9036a007c23581b70bbe1a642b68611029906d613a81b4829b247401f85770bbe11ac111814d03621d0429b8965124a03540dd800707a3135c824422387f224744cc41b78032004401181b703621aec1ad83d0829b06cc0d890f70002078c84f401f9202006448e803f07f227740a689791146088c00f8269125a23e40d34223807e00640db89a9115a0bd44a3414d803224741fc89dd036606c413a8918803f06c40d988530032247448083f913ba004400f86f30dee27bc29b825b08ca1a340a680af0fee0594320822293df06cc0d88e7093bb06cc0d881b5123124060d881b3120224662ef88529203006448e81a1036a09d400c891d007e06dc0d88573128e06ec48081e703d2177c7284901836606c472282010bbe40ea0dac03f120e24641378741120206d449249d183ea3eba00cc0191317273c01f47f183ca07c4722401980321fc24a2c5df0d551fc62b687f091bb04f40a38e3691371dd42b247af8a4646da2bbc5770f5e23e44a2457793160dac1b488dd11f224b22b6c3770ad9)) (q (ReplayFast.packedGroup 6 0x6d4010835704521e543c9879b103a20ec32f8309071226b428582150e4223ac4b34389888a113c1c5819f18b50c260da802104521e6c32f8795103a1c5426c84450aae0e241c7854d13f21d2c416888d10c60c244b386b1120a316c2474309888a22e463e8c5b0d4e0c2232fc445071e0e34383851309cd08a60da8021088a0e241c6919d0452259c3fb8305042a1aec2f7850b135a24cc493861308f6181c4fc844f081a20043ff881d10760e2c26384c90dfa1d8c4ec438b888a14e4500851501f60e0647b88fa845346740da844507120e3c1c687070a261cf43ed87fd0452256c3fb82150bde142c4d0840d0a6e26640cf80fb117908a6222838d071e144c38387db0ffa46740da838926ca08a429b891b099e0e0420685ef0fee067c44e4381915224144a64229a6ca11141c6838f0a261c1c3ed88190712266424780fb0d4e2124114819f115108a6499819f113106d601084d9088a263438385130e7227ec4c381b518560e341c787db10321e441c48999233a123c07a80fb12921a9c452835b0cbd06d61c6838f0fb61e440da8999233a03ec4a48905114906d62228c6f233a24144a4402189b208a401086630dc622fc1af837b11b224bc44a896e80431114114874309b2237c1b8838113ba0e2c4aa82150fee0c1435d8c4d09d2142c0da859d132e11ec162844f122a03d404e80208717136411484450716237a1c0c4d9045211143a188df07020e2e0cf8c2c870311141c0844f089a27044c9850b117208544a7438191be2024222838f07160e0429c86c310720f147f98807104218ac27984e9134e12ac4e08111116e4a3492b830105d31a2417448df9012111446c88df0a7220e4913880713c1237e615844491b3260c2224381888a0e3c1c58381262520264048444917f198c45588de9013143c28a85111366237c33188e88a5346dc1dc8073083908a626c8445071e0e3429487050e2a0d4436d8daf19f621c4913922909ea143431587db09ce22fc3c887a71012208c0c0809711b223d44c088ef137a34944e284491282111c4d084b1191a08a48cd48f59b5e143427986db244e0ddc3c486470c8623d246cc44506060c04452897511be133446c48f5871a0e3c38287db103223d44ab89430209255e3538389071e176438084c7091d250e62f8c71257524ae263870091eb1bec2ec8c33020914a61c5838d0db636bc67d92270a1a18ac29488f513e227043c489431a4a02e463948f58db648a44388445071e1f5446b89cd1302256c92b86a70992124a46bc6db1b5e13cc45b9229244e191c32181b324a2041245bc28d1aad14a646f92eb11e9136622287470e821d24294836309b2262467d88f489b30d8c26c88b719f623ba45bccfb0db61e2446b44d993f220b44fc84d9125514a622287490e82136445b852913f224ae46588a78bbe229a482c4db1a6e1fdc35d83070366236e36e86fc8a5322dc29484450e92136436c88db117a136c482895b0d7631d2482c8b7088a1d2429488db0dc60dec4a088ab11de22e429b88951379236e371837b063a22ac36c893d1946236c45c919d098e1e5440e85df25d231f246dc445129e236c495894d08922252294c4450e921d1c2948988916f11143a38749116e26244f889d3099222e406b8960916f11143a48741116e27344fc84c911721f544ad48b7888a1d0426c882d116e241448d8957122a467442487950d4e207463e4957920a13242224905927a22e44828947928e17f24aac8b912a922de49e88b71236255449e894712ae38443c488db1256253c4afc20904d632ec2084957888a0e241c7838b0d861b4436b93130366208c4ca871c928f13a46d7493d8e1a08543fb835b0d7613ac274860b0bfe26bc29f83270d4a1cb432381b292371114616844509922554478c3071e7922de47888b7233a1e5440e8c7d0d4e24846c0899705de4ca2478c445099222e68ce80ff0f2a2074500482d888a0e3c4ec84c911e2249c41689ad0a16184410a88b90e3923c61c78849199e22e6353849312cd20b61c4838d013a24cc3cb8795100620742098a010bde03fc3fb89668a5314a44f847638dba1b4c08244d9888a133c4af444591721364416897b088a27ac3838389071e0e3439d873f13ca277c3b1899b0fb61e443fe881911e2255c3fb8ccf0bde246c04e841291e31364833891b109223ae3538c7c8ec7136422289eb105a25ec39f89df0e76279445c8707071e0e342858611042a1c744ab86a70fb61d8a468c38f071a23c245cc4d9088a27bc4f5482d89b2067c45c882d0f22234c97589e4905b136422289eb11a231da3b1c81918f9111626c876312f621c44e48445099631ea222c4d9088a27943b1897b06ae0e3c3ea8cbf12f2255a3b1c4d919f623ac1b188711392146c22289e50faa255c4db919d0f221e4c41e87e10ec60632398c79b233912be3218b5a888b13644db84af06fa14b439891c50d861b643158445139112be26c88eb136e1364257897b06c61c141c7838d0a3e1f6c3ec89470fbe1e7c3b1cd25127a04441b184d90db619a43c4895715ce277a257c7150e0a13641c7838b071a198c4e484af11d6146c3ed882d0fb21e443b1879f136e247c6928097127a36bc36d8301244e48a4258878909ea18ac48d843f1266111c4cd84232432109a63cc63306ce4a0a257c4d90cc6) (q (ReplayFast.packedGroup 6 0x2ac2647c26b1449321e499893515dd024604887470e82321c4558c090a221d043a38a83099e1d1c3a08893191d32661378382991f24b45d84c87812222ac3a08c87147632645b34c8781221d044558c8714ca32645f04c87812222ac3a08c87191e326e1b08a6f164209ac4f188970bde1fdc5ce4c8f991e326628888ce991f0d84514899d041209ac04e85ef11aa1fdc525810901fe0a6418d80d919b5321e3a48741137e138c2888533180e212466786a709262e724dfc8cf137d264e49a8992937f32045404443937e2d42048c09108862f144558739178d110e048844316a222ac4dfc73916a5110e0488443137e22ac4e24b018e862ee24dfc4cf1156144429c883b0f2620e4403888507de14ac64388d28123110c0488bb30a2226fc2678539112620ec5be8793199e238457f49bf81222ee439e88ab1779024622188ab01222d242888b01099e26fc449809d166e333c5714b0196a61cf45a74091888602444558c81191e2f1c58085131925323e455852b099e323a64bc99d192b11ac2ef91d2991f0fbc2888539107220ec44288070f2624cc5858c8786d218f4968872b087e11bc36183a709ae12ea048c4431156321c2888091191e324e04e89be991f2c1c39e8b0a990f2f0c39e8bc68123110c26788ab190e144429c8893107220ec3c980911312322e39e8b84812334dc10a899909d60242643c6330c7a2f62048c80707de1444295843f074e135c048492f8eaa24ba221c4431156320e62b8a58888729345278a2d1156296439e863d14aa320450d89330f22201c221831a9903184c31fc46b0c7d31fe3098698888702c42214c7d97721cf45de4c7b966617c459a4c778c622f0a63acd370d7a0412639c349245526c66b08180808f082c0234071936204c4038831a98df0a3408244c185920b5416984c098cf056c0004c5b80860e92616c3b30bae1b742e644438a22110a615c5590471056e85e815a876316dc1d84b5b8b8621f2533cf2f1eaa078c7a1415ba13e078c87b412382ae056c0288122808f075402380670675011e14681d7008d280609f901e93ff13a491b49fd9a760b241f449fb85c212f230fc23f13b2187a096c12d18cd14f629e90492142078c8804975a3da08fa0f2c975266207f40f249f993de1c0a4f8cc050e72301a4f7c3e107d227ae021934c93cb4c6498a814b029238a24f0c55d255519de73381431c6d19ae90a866522c619ac8b446658cca19dc8b2487d8d2e31a432d454190fa15020f2c1e51cb5277e7ed8e810272407a0dac111036927763b1870093b308fc2ce823893a722fc30449cd94221d0c50949c9937646723b3c767070527165dd8739177927065c48739170d26f64d484af0209269e4d387490e821d1c60e49a7934e1ce439e8bd6934f2f643a18bda91a72f6c4698a588d371aec4d3869a936f0f844d9c04307d126b634b86950ba60ad24d3cf1323e9268635e85d90e05266e1078104933318643fb499781f629923f6c5b30fd9265631585ec93273574525498da33a2a8a4c4d19d1711261e8ce8bb08073136c01c8d32930705d46df4981863a08e24abc4cf142102964ab80a5004d25ee1f483e30b2a0e924bcc70f041627f24bace6d214e079c8674133826604b4013496f8e8e2fc2496c2ff1259259e2758eb28c13186c304810492af255c01349618386004a155c0030555256e2eb85dd0209255e2ac91f0824f11dc35240df8252037a091c127024525561b98b5e929f2aec39c8ab8881b0fbc956840c8247048c013494d942a1ce450949499282250e56f874315c1250639c873d15b924be3f983ae924f46ec39c873d14fd246e42485fd0dd24a1a06ec0dd117e088c130410b802e002c085491584461a520bdc2f301f205ea482c1b70df923f64168ab291f7257458148c986ba184c464884891ef192c5ad92a709d21e2436b86d111de06cc92848f588f614fa477c53f26c523ae6238bbe91d31cfc5f446198c32181c08248df91be1d243a08c1291bf2f2c39e8bce91b318cc58c48d186920602465c6a7092923166928bbe90130d9440447598eb2156a45fc71123b922f639f8ad480430d941b18ad480130084004475d80421d723a7c0210e9d156e010855a90830084420475980421d623aac0210ea91d4e010875291731cec5b748a9841a189a233c467055922963a2873b182522766928a6687171a642f783f90715226626e8d7c83b31ab470540cb88ce18fa056c37902e618541ac820b14623a9c61881d9015a088c06680ca912b141c22d82ac90c70f842e38c1e905b0e3c5df48198e8e2942404c36116dd20063a1874717951ffe34b8649183d1ff639c8a768d132ca439e8b248cbf1ce43a38bce8aaf2f343a08c148a5314a460a454d8a3e2fda294c7431825136639e87391821011e15a8046891f17bc4f144458dae23f21c7c51f07110e362fc89e28717483c38c43898c6602e469291c916310e06289844907de349405c863d20f50c261d192c485f7171c29442298d9e12ea0dac6e105f506662ed8698804308a4222838f071a008438385130e721f6c40c8199118a133c07d8a008333067c0da4021845206d40108445071e0e344ff87050332206440f87db0f36145446983808333008411489ff0e0a06d40cc88d101f6067c4654199888a145429988fb1402066407d88ca8453) (ReplayFast.packedGroup 6 0x5aa68ec2ff0d76070c78981b70c4e3b0a68bcbfb0e862fe2689c449177d34361c08bbe9a1722dc0d94d079862088a682c70105ce0b942e98c7092db18fc6768c690c1606cc3b186b30df10ce62b2833912d924061b28363158902460488c971201340e49a8b7c96032c045dd490192024a7a4cbc1bb04ee17cc826490199822404331899712874bac4a149979202330439c873d132d34069648ebe996b113c2248cb50e82301a66eccdd0e921cf452c4cdd95021d0452a4c9b99362c2c3a38b3499371d0439c8b08920302444808c9781920c6a49dc5f517ad144e2888513178d240604882671202325c49d892715021d249758a58927724ec52c8747150602444648a290c7e326c537493b812233e46808a29013a24cc3cb880305f2292c49d835725de337249dca29150617e449d8a6e9a030c042584c9792021d0439e8c97124e4bac52a4c978e8224040488d01192e286c31f8c9b149d325e39c8c9708924bac5364c97a5d61ce404882f91a06325c5364d03944e28641ab92ef021211ac2ef80ff1f7200040fa8fdc9a03273c4648c5699fb24cc512447788ee355a67cc44914dd33ce6798b0b0e922cca679c7410e7a2c1a678c373241533be65d853899db19242ea4ceb8c9223b2666c449199933a606280c7004d011e001804699cf0d0459a490192024a7a58fcb1f0e821d2456f4b1f956e1cf455d494f929e1d043a38ae093ab0bfc435496d85fe01124abc9331aca2c2a480c09106de275433187b5198224044ab8adf089e25b24abc5130e7a255c554889308922b22480d2eb0a2a0dbc3da8663120230745d8844f163d338613b937c92031ed439e8bad126a1e4441e89011d7d33760dd846b0001336e49a893315f525b6267896c9283250429c4cd78d9a2ec24eac09106de198c4ea87390e861ed45d7830109624a0459949d581221ce433189d5139e2a4c669c5f9133a2b324eac2f90cc6273c66887931076145417c866319a611244ea853899a72c849408b9c99a324d44998afc999b113c564478582da276216fc983004d0246048866301224bac16f87851997332c5bd874316f1332e39c873d16ed1e163c28090996317e460e49d5898e27524b6caad12da224a16fc2df25d60242613c83d1541250e5f9874317e90b7e4a182df0122198c5328bf5184e0d9c28a8cb099874d3c3cf4cb186da1b8418092770d9a0c7c6588b9292870b7c04886631986332c0cd8942999702443318cc305be273c665422b926602741154ccb999630744ae8b3499970d9c3a18b33041233243668bae99930d3c2fc8705126602743c887971a5a046c3dd9068998702443318785939e1e12660c4d713a932de65481ec99630b9c07c811126d12c56224936e9367112444941ed8a2a07b24a0c44918110b7e4a0873d0e72024416f8997a5d62fc216fc727136602440cd87391282298c0488ac305be3afc3cf8793139e238458a42df82220db437082de92830244975899701221cf439c8cb103362502658c38118092c7e2678892932f265c39389b389ae26ca3c2c46b0f09265e4cb80910e72273c58f8acb192e2a4258fc3690e0e0e0458f820912660d343c8883d02363afc13f811106da1b8418082e6993717bc4ce4af1926a2bc24eac6e113a9240618092770dc22402613c19b15892756180843a8f0b177c31f878510f9092e3078c26848f27541258f51048e3d1a4fdc5c518e112ee4fd84ba8bab175434b4c7f92662a4a632c933151d2f864998a1e9367177c235863f11da182c64286c70d9e26cc1d24b5d86d22812550ca6f1476349450a4a99953218bc55049d5a1f642fc1228f78932f066c048496f8e9225ba332c70510a900fe2ce803e857319f433242ab85720aaa48dc9a723d5232666788c8916f1b5445b4087810e3192320c3730c811b1e2f286c6808b0d6402248918a3622422fec26b112d14d61b0836506c62a82295c36106c62a72048c091196214ac3a0874710e22fd2295c09119621d04295887117c114ae65887410122135c29a85df196e14ac4388a6516ba2e4c692833f0f3e1e4c4c9452b812214ac4388ac48a6b1d243a0887117e502466588091089214d43a0874710e2302229ac091089e11242958cb109ae14d429b8741123621c45668b67180e177c65b8b9d05e603f44ea81110dc2259c2fe8c9a923721c4537452b8a5631fc65887410e8e22ac5fa452b98fe14ac65880911156135c66085370e821d245ae8a6517e6177c4cb8cb7230604245c9879505e6225c3c78fcb02a209ac088891b162d33061b0836516b931fe63f8091089232c43a087471156302263fc8ab0122113c2248cb1088e1d045b38c071936177c63f4cb1996202446608871138933062248871194d32f607c9368997711246534cb98eba1fea658d29f10e232e45de8513168e0da45268cb1176618f426b85df196e133c07d8b7d02123f8449a83490f221e5444287d10e561b0c38086f905de1a9c48781fb054932e60488871196211245278bc70e0e144c26b85df099e03ec65b8b7f126a1e443ca881d257a1f6c23792d6996f1aec69b87f70df21b740d94cb58892113c5e14cb1812232b66568bb908922f0a656c44d089e2eca654c62b11d93266179833f1931329e5e3873917890e764998b0a8123024494f439b873a0e6c3ac4ca5926a2a8a650c5110a2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x333c66844e3823a007c36689c4823b007c08e8aaf158a1ce49758ac2823b007c08e84e30a664bac5de453386d6210c9b3879f16fa1e4c4e788e115e1138e08b84cd09c62fd45c980f905ea0962271c36b0e724d9c5c8411d8122007c5f48bb50e724bac5f3401f8122047400f84e319f634d408e44e386fe237c287837f196a233a1e6c64711d90606179833f0705007e00f88d703010aae179833f0ecd007e40584e30892111c048811d0302007c1e684cd0e82334c3ca87930f1e1f846688b2105ee2e741ff82ab16ce04441bc80c90eda0652271c11d0e8202440c083cd099a143c29c883b0f26138c299476d8c7e33b42798d0a8a670dfc4ab44e3812204740c083cd0a1e1db21e6c74111521d041e68b2917fa144464943cd8e821d2442489bf199e1a9c271853309262e9200fc091023a1d0440084491016007c56683cd1641007e010801f1651202e6408180900302449a8811d0e82200441784cd112214e44058c7e905f4d446498b28900302449a88181023a1db63a48741137d113e8c283ff86820d844b94181823a02440c08cfb1a690f364999245269506063a3874103023052155c2f30ed906063a084cd0a1e1d1c6b287931076250208ec801012204740c0844f191231920c0c11d100206040488bcb160e143c26683cc823b336c400839d030202441ff844f023a0df499689b3135e0aaa08ec4cf258e047446f43ff99b620041ce818101222f2c28784cd07fe0df44d78b85195a224a1ffc4cd0a1e2f64383847101f6348441d853919de0e4c20383ff105d0f36499879310760f3266dc39d1002060466bc531199b33ec48d4cc7904233da65dc99d17f120060cd839c879b32b429c439d873a060429883cd1002069a632cb0312b22efa400c9cf06ae36bc65f922709d21ae4927928c8a53470455b43cd83020e741e6929e89b320045e643cd939e02441e684cd0a1e136429487931076333429c452998ca1d0c65d44d9879a0dc429487b509b127c6913857d13f619a226cc44f0892045c26684d9180a2c745cc834d0f2e4d9c3dd83131a7d14a6266850f06e214e441d87930a521d0c3da8cda8a530dc43da84cd0a1e14e441d8793112624cc57c44d9889e112449a8b98879b0f344e785291a521362294c5290e8624cc593452998224b7459244d98a2a1e4c3cd883b110614e436d8301098e345c37e86a709b21d0c4ac8b2689b330444898b24879b2b443a18ad2873b02440c084d9099e4d442948cd7073a113c4f88adf166624cc3c88795107a207442b8315079927c62278707198e33bc632439d93e214e441d879325d60e7266bd3510d1234a46494529830214a44e78b1e8a5302440c084cf19ae113c29489cf198e2f6266bd351023a14a24f8cd21248114a64e788de89b3024418c93511292045c2668531123614a44f884490a72243441d836b0f2624cc26c8b3293e327c439e8743181114a629889cf1235136639e874319ad0c6626c852885572efc28883188303060467d82aa994b0d342fc820904d208aa029c0530d31328670886d10e66191c15a863e991313344d9c50f023b14e441d881b0f26047441c42ab8302024429882ab0d9a069a44fc449113d0c665c089b3177d0aae6388ca10db6489c3c4862b0556133418c853908922ac45bf885916910c6641c883b107a1e4c652885706ce24d459b42ab95662efc0f68b4a83030aac0488c890336060466883189a2724cc677c7910f2a20741e6431999de02441558c8903364b1c18c4c879fde1a6218cc4cd190e1e4c41d85390f2a20743cb87bb0f2211c407d83cd09221c1c18c830f080a101c5858b89037608b2677c091055632240cd8b0312661e4c41d92c71a2614c4012853883034b1c64d8d3d013a0d3426681810f2620ec6774d3983760bd47ca4c898556322494f4cd186b61aec3fb82ff050a3662644d2eb1911331e4218d210f3d32260488c8926a2331c3668cd099a724cc5904cd199a22a4c6698ae099a3133493b833d1a721124590811719a21e443cb883d0f76215c1898b9d181234fe04e85f91a5a08b407c829b04b134e6266853910761e4c6684cc7982a2ca42fc8d1c99131ce49a88c89099a1ce469c8539088e331c2ef863f18d237ea663c4cd0e7234e429c844906022b2c1b588430f4a222c2ef8cc711d934e641c883b107a1e4c4218cbb92662a42644cb2715a624cc1b58791107a221475f8111060249dc1b6831f05ce1b0c654872a8557320415548d38d5a4b92155c2ab012234e40cd8d3d258e133465d853910761e4c46942ab812234e40cd8d3d258e13346778d211075043e1ac817306ea0bfc142917b1e260b0464481c3055606dc0874d3d8cbe2f3269cc531139e069a66bc4cd15c2302408b8449121a224c1b58cd6950b2a7413c8a849a6b0dfc94f4d29889234a2695cb090e862c1a638c7990db6489c42f85c50f1231c24d7c3590e1e1aec3fb847b0c0e26ba3a8c70f06f6033410583590ea244c4062876b02da242c47f4d29889e2fe208ec4711aba0e4c07d811c9a4f08446784d1d933a2ff25afc28506ea05cc5af820d06b2322468e48a988922ff2087c8a9021d2c3619f827503763f9c18b829e8bcf2c3417f85e7238e317233ac6bb0ce90476248830f0239348640d8793099a11c407d839325a2100e20184909a3f1334930416b84ee) (ReplayFast.packedGroup 6 0x104c8a381c30e7628e20e1d147081e0bbc0e1873b05e22922207c365228e1cec20741c18c72160431240ef888a1a5434c86430bb214fc0828c9d064e0c74194823b12ea070435a8c5901de13ac16186f723e518e631c8363030a160451d826f0c8e0bbc1788a4b03870d6414281c30cca180c31f4665836e0a1423a85d3020a1ad462c917b1e2603ba323c581068a0e0c61387de8c73451c2c08a828c6b1c141f7851f1a4a1e7c43d87d90e3211bc35386a488eb1374380440f868609bc1c1840f0fbd104e39d882e816b0e3405d88a9184602d45268a650c8e02d45268c23033a240490e8a3f143a0e6e1a0919d0f261f8413a8ae4816b067405a8a1b14120e6c52b85f9126602743cb879b1a5a200c2098a4e8737308c52c819d141214843838509119a24cc528879b18d6293a05acc23016a28a41cd873b144d0e6e05a8509243a233450c8a21184628a40ce8a030a421c1c238919d0f36215450f40b58cca1adc39d83650e0e06744608a131266027429087910f2e1e6c41e888510063afc3e3811100ba1afc27584e914da21541f780b508e211d42398a7509aa12fc361872b0c7218d421b839a8d7f067450985210e0e233453a8c6b14d91ade3328365033a142490e88cd0d6e27a450346b7a43a0d94383852112661e6c4f48a4118d6290a332c19d18462854499809d0f2e1e6c40188830d6e2a0c2fc891314de104e1f7851f0826120e24186648d6f308c4998791107a067450a836308da1424537851f031e02c435b89e914951ade1ad872123561afc35b822303661a5c2df82628c8f1cec53144458c8e1112454c38d115216044a18a4d12ab1cec5324943871a22a42c089550b0232944a14955945a1cec51d494394361cec51448a9871a06741c680bb1152295c5138a39142609ac2c08a83004629b2454c9691152293450e8a2f141629941358956915348744548a09140628545028a070a6a08241358954915348744a18a2d142e22a45154943a43a250c5258a3d143209ac0118a409287250c137833f06ce0bc41c187df0fc220f43c98d2517c125a6284846692af008c52d49558e0e24c24a1ca1b12661e4441e8d25149d103e41e8d2514d90e361c689cf071a250c4aa82f914890e6e1cd840e92ab297c4aa8a23250229ea4aad2eb0719250e5118a35071a297c4a186cd1489250e1a3820904d206ec4a0c09d1ae224ca1c6c38d14a6297c05d923914fa250491c8a7d1446250c522873b19a229ea4a1c275247229f41b282f111a92506464873b14f522a61b189e8871b294c52f80bb146a250453d88a9071a288c6508dc29153283c3828a53146a370c4388daf14e229a428683ef115234924a0ca5f0176294c64088d714fa1c1c1b08cd114462914104826b1263027414c88d4900326ec49940bb90024bac05d484f8bea0274499902d039502ee05d8a5314f2069c67d87358e7e29f20a6c53f0e6902ee0d28801017616040a68a2514aa2984540921d148e0d944f4454384d6008a0a6c14d149a286c2fa8933013a1e5c40181cb149d05360a6873f0a86160451445438b0217d439f8933013a1e5c40181cb14dd02ee40085430176295451b836104de487452386c785e20cfc8c54625833a285205dc0bb149a05362c0814c8a8720041ae8509235617bc01587210d4e082c2a18a55243a291c178907d04fe25522a1c80106ba150c05d8a4d029b1cfc53240bb90020534284835d23561c842cc819d12d618944f58931074a11a4006800b017518964b58509109e1a341ae91ab0c0e1c842cc846909ba256c4ab86c713de035406d85cb128625a43128941080e091a4b7c0ff147925ae284884f0d1a0d748d586070e4216641058d4708d2166426e895b12ae1b1c4f780d50b96098a4b4ca2d0e7e28ea4abc3eb0b7a0f8a4a1c27104f628b24a0d0dd0cda19fc87285b921c1233e86690cf080e3b6a0a6c14d1003233c53d8a5f14f217c440089cf1446027449987971006072c53448cf834a2002454c79f08e21f62400c8010b0247a2417c19d1425202e0ce8a0890031d9c52c8a810edb1d1454147678ece1cdc39f8a568ecf295439d8a7e8e53176408246af976a1d245f2453392de2c0208cc11919f6020208cd29f25d6066c04083710f6a024400f8081023231c435784cd0a66108617a84208d5f2e443a18b8e8a67044442f411986e22f9c55e87430a2a2f943da8b8b244e217c07c864b02224da41b38b568103007c040811917e614cc3a48bbc8a67007c08c808112850466040801f0232138e3a08c7c8233066c08c44538d76179c3fb41198102007c08c873d139e2b0458983f19086047692288e08233007c048873d17c90206040801f01221d043a38be917ea04642998b9282330bcc49a8795103a046458b81bb04ea421c18888968233212435392e4822b1e4c4b44081823a007c040819b0a662712049ccc70f21020627184cd0a1e047400f819b138a2ef45be889316fa340c3c88795103a1f443c780f906921c1c4b5865d01260d7457f82f5037605440aa82a5022a046404084710d5e1f6c24891fd0fce1fac3a7881307e2114a049cb7d1a060dd43ca881d0f1e03e4386817302124b9435388490e3e1c8457f860b0bfe49b427481b705ea06ec7d28151210e1ca4088827f1f42024c0ca44e3823a007c048819b1769047608e84e30a67)) (q (ReplayFast.packedGroup 6 0x23660dc8cfb141d06e61bf81250a1608540dc48cb8a42496a0dcc1b91af209e42a6c3630d8d114e285860522fe1c741cc88ca83731f541bf81250c9e06e2174c51b0a9906e61b1837f024a06e417481111b5e114c286878a85d30bbc1bb850b0db60ba20dcc37706c60dfc092850b04f20d0c1c187df107a1b6c6d781b90a1a0c0c0c6811105d348f4174464f86f6494c32780bd063e23642b882130209236635991e28c9f159c32788ee85d30ddc36d8cbf18be489c17491aa919b1cfc5ba472584f2060439f82151755114e59f8c47172d06e651a8c4714d1057e0dc8b2b06fe0fec092815f19f630641b2870d13d22e9c1ad845282bf2cac4998791107a2b5c1b18857181621c460c815f1d7e044437089d513d22e9a34dc02317fd06e61bf83fb024a06e42f38cfb107d191e26593868bcf1cfc59741b983720dd4323837f07f6049409b870d119a032446c835b050a1aec17f85e70e4a1a6c274819491b309e42fa83410e7e2eac1158313112d233639f895d16e906e63238279119a0d6c14286bb05fe0b040dc8d4e919b4c3c13c837f07f6049439f88971755191e1bf83fb024a33ec3ea864704f20d8c4278897172d22a639f8ada907f04dc4a8482fa4ce0bb2405c27304d62caa144c32f05122a223c2c68704c519960928665016a23dc668878517562bdc383809d267a1e445cb83ef072e229c5cf478591ee1e145978707233a1e4458d83ef072e229c591478591ee065c98789e88ccb049446b866516ea1e146688b3e8f0b0d944f48ae88d730fbc1cb4665816a199435c8cd115ed1ae635c8cd10e37065c55346b9900233445cb46658d7218b433246bf84de1b1a35cc36113d119960cb8a8c8c5b46743c8883d1b65113e2278d24824b04941038bb717d61d145f64207824a02d41038197157d081e0928bb717d6497409280b5040e027c5ac82c3171a27245ee4207824a2fac05a82070c722d62103cb11188e2f72092c1250e4e081c48d457381ea03fc33a8b82840f049405a81970ae62f4455a8665040e1df419c80b10c5a2e0a103c70d160a17d413b834d005608ac6a7820703762e0c1ad8cf08d6f213c5e04665816a15cc0cb8ab517a218965a6838f178115ce05a8197024a0d94312873f15ae15cc3be833901622e9c316c7870f8d15ce59589e9174e0a142b9462586ca057c39f8b7104de11ec3638ba70fee181c35d83030cea059c482415f86ca1c1c39f8b2b16e2082413589e3126217bc0af41838f36060a30cc44b22b1129605c88d882bf1fdc5d3410399f6489c4cf8ad6820304040818026824b02d40cb815f024a2ad45e88bd517820e3c5a68bd117a617c4015884f160a1c3c41f8635170504960af80b5032e12943128c1915ae2ffc28f862d16e2065c56b8363182e489c36d8303067204945d38619022203fc9b4462d97fe147c1f78c170e0a34943cf87d906ee1b8c2388c0a8c4b065c97e862d071e4b8448d83390c4a1d145d446258a3e0c0c36d812506c6489c30c81110f15186636d837b0416317c1738571063e0a2c3c244a58abe3144312861906f619945958ad7182e2ffc49983630e0a0fbc28f8791107a1f6c371818d1816129436d842a8ccb18b442792fe8c5b1d14600415f816a065c0af8ab517a22f545e0838f109e2d3404f8b0482bf02d40cb815f18322b6c9878bdf18060e3c4278b75165e1df419c80b11756063c41e87df15cd0b0e1ae87f7135e1aec1838607064e0b0c47a81670df9057e31680b5013e11ec1ae8daf0db6489c18184e90fd21a348d586c90b72057a316c0b5032e18b45958ad717fe24cc3c8883d1a4a18e45b8462d816a065c3168647951a213c563462d8c7218b44ae884f16c118b658d838f15d1027e105835d06f61df406980c7013e27648c688bf0ae218b48ef46399b5e1b6c913830309e613a4327864d116e041435c93010e3918d61a886ad233a464c6ce462598361d1460c46198c322cac4f18b708c331d14596895d16e5180e26d8d370d760c1c46d8998888b13ac30386190e3623d43524413813a2c12207c36b16b90e5e28b92b6871b0e346478a54871b09cc1368a1a81df419c2388396816b02d40d2838c817708241b38cc8816b0e3405d80b501de104c526914714ae308c52c819d141211b40e0836b0a421c141b98339147a293c1f7840f0c56191411181b7051a467407f879126d222143ed81110e5611bc2528c5f0d4a294437a8938881f0ce42078a3c8827308c8a3841312aa298a209c4130e76104c236819d184629bc50a851f06c60fbc1a2870503820dcc19c8a4b05e223b43228223036e0a34084919d0d5a03fc3c887950f364da43ed87d11106044423782a50e320bb407981b90bde07540b6823c8827308c8a38a8314da0fbc28e9147033a284c6118a8306ca1c1c23681c106e60ce452484130c8a088c0db828d233a1e443cd883d0fb63afc237847102221afc3528a7518be1bd44b3441386722924207c373041609940588787031d03be1c680bb016a03bc526914714c616044aa41c18bb2183c34c40ef871a02ec05a81c1101603bc52c914714ae0d445168521149e0fbc31e8d911a4a26e4361879f0f2621ec48f897d08124aca0e1c6ad092503be405914714ae0d442368a2d088a293c07785ef0c1e180c15a853f0c6a0c9c64e41c1871a02ec05a91470382) (q (ReplayFast.packedGroup 6 0x1f1c13f82830502044417386c30e5618ec31b8249016510a62358e12882711ac99f438988ca4c2a18bd26d1fde1a42171c8ef2082173c2a58f9b1a75093e9128428840b0c4484341ef83de3cb2090c3770db60c0c090926a83a3074412785a704090b7618f8782835b01bc8eb81ac855730f49a6429990a20f9211aca8d03762a9a081c089010a009a011c0230f92040a116d155220a45bc7bf886f22bd057e0af822d0292052c719422d9fca0514747415fa2563f3c0a38e7481d703ac90441038046057c5af810284574c5c46e8f87028238a20b3c4c305c5057e9758166821b17040824103a5d6057c0118103026e04343be420786861c5a0c8c35d0e1a0df42968e1111ea181c10782dd01a608fa0afc0231902057a0b3ccc50205057e0b3815f03222f445a68b83176e2ad408180f90c620da438393390f2222144038bc10a3a0fbc2258b19087e1cac3ed80b109420c6c5e4419182ce040c1b2873f174e2dc4137889682bf057c0b3810306d61cfc5d38b7117fe349441e87df1931059e0c8816717aa33ec55a41678206008c1ae816719f621c465f8ad7154e2a6c56786a704e60d8497282ab103d059e0818bab16ea30641b081668323040c011835d040e2f545a68b8310e232fc1b38bc905d22f04353811701724b9411a8190840f040c115887113ea081a115cb751832300c1c78bee82bf057c5e8420797ee0ba45b48c0b07122f8a0b3c273112d040e0118c8100461f2405a819f040d008e668802281fb0c1c6c0402381fa1a6c0cf8023160a040c35f816682071a6c0cf8023160a04dc3328b10804703f434d819f02062e0c11586bf095e2cfc5d58275172e008c38d422b8d36067c5c181370cca2e32081c69b032e08b428580fd0c221c743538ca3063a0c7c35f84650bee1c1c1a3869b033e1ddc1158ab5169a2f242b9836b0a4208240dd826908e20c5c14c8097084e2f041f687c502050c5e1528bc10f9e1ef4081422b8606119411582a385e2211a116c5f70e0e03f434d819f0eb22ad45db85730a42104c83387970f2a1e6c3dd88030fa206ec64a8347045a0c5c1518bc107de4b0442a4759901617da257c50b0c221c743598ca3063a494c257853f1ad204122fbc0fd0d36067c46b8bd5261e0e6a115c903261106f606292ce816f1e7c14a9234816708241a3822b12821f1c2fb81bd016e02cc3ac4769869a08aa392d2451d7d179e1a085e711c11b1e2ff860b03661d8c23b46b781c21a5a34dd2eb0d362c145c181bb14a60bd41a380fd0d6e1afc5db893308261e5c84387bb062e3254116469b81fa1adc47b869b165e1c1c57b8a2301f21afc58891830f22069c064831b16461ae458d46bf8a161844232925311c61c7234dc34101fa1adc47b86bf148a2eac13a82f706ca1a6c1c146bf81fa1adc47b86bf021203e413a81bb1f2649b431f46bf901629f235bc6b714a62e0c07c8b0503762d3413482f504120d1c07e8941176e142c308871d0d4e3fda35bc16701fa235c35b82f704ea03f446b86c70d361afa363c725167d1afe0c083ff0ed11ade51a8a7d06d20e6c522425184d61b1a0b3caf715d20d8435f41258bde49ca081c36904a103f609280fd02061b345e840fd824a040c5e8819f024a040c5e88ba706ae29e407e92f1260e4bbc1809302824b040c092816703362c120b3c1250336059a0dcc8a91a1e2dd20b3c1b90d52059a0dcc125032e04940cd810314a62e0c0dc86b7176e03e43278bd5178218bc13b810911b63f048ca81c68373040c5298b83024a2d3407c826d19f62f5432b88a903763f047f8904e82cf040c0dc412582062334092819f160904960b388cd026e067c354812482cf23340818901119a20fc0cf8103026e04944828167120649b4912891388be10920b3c373063e1ddc5e48303170606ec13b8573261a059c0ab931120923fac173849d0dbe46dc822490586060dcc3278bd50a420dac5c18385107a06343e3811101621c8c9298c5f189618141194901833e2ad241fc8cd033e20fa477d0d31fde410246dc0f92619233697581a6915318c4937483f82062d346238bc08fa70bd40dd82a50fa618963b288e082d717d4499809d0f2e1eec0b541b98d6e2eda0afc625176d040e0dc815f17d6142c10a81b9020630645958ba710170bc41b28341233a179e3c987e12701040e0dc815f17d6193c0dc8b2b16e2202c0af8beb0a16040c56b819714f20d842f3869b8fc21e4c470462d8bde2c32081c1b916562dc440581030d3630622f3c181042a2e9a081c1b916e2202c595820902062ffa0dcc1b90bce06e4316815f0c9e2c42316c1b915d2202c2f38ae90c5a288c41f87d515ed20fe1b081810fbe20f46d98cfb151918b63ea8197151a2ba43168af68e4b23bc1ff41b9907e057c454850b042a06e441f815f1152233446d850b1af20bcc4778725062206ec84348db819210741ba8caf1c220c84170825e919b06e446d883f02be22a428588cd06c21c94477c9ed0fc1236e67d883e91b30d6c65748a999f6497241fc83f037110a6481926d08511da61b28b748e6b1da437d41b991b206e445481970e6923661bf81250c9e21c41bf81250a16085446c81b906fe0494285827906ee065c54d8acf154e0d8410486db244e0c0c315919d08e21e443de824f039e0b9418f8cbf23561a9c3b4892b0925) (ReplayFast.packedGroup 6 0x315c52c87471505245632086bd0d6a15dc19b81b104463b12485c5f1039524166ff8c40858f3ce4163485b90a234ea41fc32f0642317442d8d990aa220fa480c4eb22e523d606d898e91df346c16248bba65e315242dcf131b510b1e02682c6907f27fc0ca401b86f205cc1058a3106b2341c00d482d88ba33b40d888a912291ff60208f328f9f407c25391488f9703241bc817304160d6400d80ab1862276a3e2c851252221923acd23303a51cb6105835912151c7e071804308451a3e42d8e3e8c7b177c37d463b8f8a20fa294c72d0e9214a231bc7fd14e918c6569873915a9021e36680868a7729cc3a18a74888b29bc39c8a6c877329fc6238a6c81af035c31e863315bd035e06b8acc82e31a5434b85d30361035e3188ac8810f0b041a2808701ae05c41dc84450a761d1c3a089f1182914ee1ad86bb199e24f438f85ef13c61d045944445868a0b0404380d702e20ee4222874717cd111649e874117d110b608c8a5c87732acc5da8cb7177d05c606b89d70121035e04382c1088a10b423286a901ae1d1c5fd8d250f3e1e4c8c180f51aca05c453a40d78d522f3406b865e82e30c1c2ef84e101164cfc38083b902e110b62228087058214ec21687590c6d14ee671853b194e1d646928d610f3e1e4c6ae863b0e72275c52c463b93ae295a31bc7410e8e34dc6718367085a326c604820904d602e469287810f4618ac3e0824d039e177c22e8c2d03621a3a29dcd37135214ec0d8864311520412222c087068a338c2228ab30e8e2b4a222cce3129e10b626b842c842b196c2dc8698810f0b041a2863b010e237c5e5874718221aa43fb86af0bde278c5928215060e04645394087888a024431b8087134e14cc29d862b0f961d1c0f68c048f9707b45e14087888a021c0484637860e2c7c31b872d8a521d1c56e463b8e9218ec26c8ab30d5220b4357463b8e861d2422280910c761cb4299838f17891cb604883070e7a1d2435d86030f962c2c4ae8c7c8c770c1c2948b1f0c6f1aec3e5444590e21a6a209cd25178509ce209827304d62a3a209cab704da2a1a1cecab7089a2ac2160c39d0582104c0cf8b3688270b043a387410e922d0c5a288d716810b06160819f07390b0616087470e7227c45a942158d7608544d787f708f613a41938607088a14fc37d85b90e590b061ce82c116a218dc06b87ce873f177c20942c1860e1aec6c082c10faa18ea160cb4f0e7a1f545a9408789b61aec1ad8307050a26ac370839f1e260b0404386fe8f97136c3e546378c6e2d4240fc73d16a50e7636c88bb073a2d0c3a18739168231c45a2439d873a1b6445d8a2b068a2a549b28b410e7a2d143318b3d062a2cea1cec8bb06fe1b645158345073a2ce218ac471022e133c28a844d0a72243441c883b062a20f441087d9103e24da45dc6d914562cdc3a487410e8e2d045a28b43095e046236cc6cd068a4a7a216c6d9135214ec2ef864318ea1be21a2c197068a10b445d88ef03362cda477c8f5033623ba47ac19b169e1aa43a18b5091df28b400f8b469177066c477842d068a22ec51648ef833610b41a28b37145a2d4c04086a90e722d42466ca47003e2e3a216ccfb033610b41a28b891916065c0cd842d068a28f404088cd085a0d1451e808117120da457789c119461844285833d16fe1c7431e86a71aba09a43c887950f7a20749108d4b01620c6c5c048e3970a1cf45c448dd975e1ce45d6454b8d56152c69d48db94961ce452448d989ae27722bcc4d70af123363e489c0885b33ec21645db8bb63182049c0931ab922ee2478118915311740cc484799fa298241fca570e862952411cbc30e862f12216c1970859207e21c89628e3718f463b469b934e142c40f4665a642208a254c633178d10b61a2842d033608543fb850b0bde02440408a4d0a5a4b1c5288a59199e11c43838a1b013a293c2248952885b066c64186650a22066c4d380810eb2358421683690e7218f42ef80fb1aba1e443ca8885103a1cac36184a9125a2f32254d2bf0d4e1c6a216c19b134e2f6c382869b0a6e177c07d8d5d0f221e5440e842d125a197a216c8210a2211c495f83970d4e10b425486c30e370bfc37d469b8a2222ea332c19b194d094e0e78252868b0d1438d869b032e1c6c1a28a2b0232123c38d83450cc91c6e0cb871a90171d249bf471b99f60d1438d80810e82292a38dc34306c20d143a0874714962ec43e4899315fa1e4c135871a868b0d14405819702321d0451d883f0e9228da41fc93d0e8e28e2405c345101620fc46c86378e9218da41fc48f1015207e10a89a690171aa43e7c7410e8e2dea1a2ccfb06891f163a4874714fd123e232856d0bb2183434c4345891e0d12296c11919b9123e0cb837f0e82123c2968cdc891f0d6c6518119091d0d161bf83450e821d1c4d38759032e1e0e08c8a828eb30d6430a846521064e1434c820f0ba6196a1a2c37f0e82326c1a281970e8e1d04541826b06c235943c9871b8fc20bdc1c1471789924dba34dc749168118ee3a4863a8d232c5449946658e822d1231dc74116f118de3a38b768bef1d043a38bb08b4f1d1c5d64573898e1bf21a2c34519cd123e49e8ccf0d521fdc51d8a29091e2992296c6a90101130e23280ab0c2a314c61244a1a602466a124c363139502ce290870706ce08241a389330f2220f4442811b1d7e)))) (q (q (ReplayFast.packedGroup 6 0x67c24c83010176111446d80b303760e2405b40bb94521ce451340b78bbe18fc476854b04ba2144003870d07c902ce46d8299089202cc39c8a270376267400085ef190d02ce3c185fb145100b60778665060200b433a836d24ee0c7c26680b3022e0cf421082c106ce215c2ba879e8167046435d842102220b9c1fc863e805b03bc0cf866506da0c0433a894d11b602cc93b831f0a1e12641c480b70a6e00b205bc94d11b602cc05d87070e72103c51c8a27037609a417190490e5204440078629031a02dc7c940bb950628a451d81bb04d20b8c82480bb02221ca6173872387f2252a05dc3670e0a063405b936881670a6405d8739147223040598a2681771e0c51480bb14751aee5568739155519d60cd80ee8ccb31c407745f78bbe152a07ec1b101f90a66532873914c503f634a86990c861ca2077c29901de1aec07e80ac81df19943a0829901de27b423585f713161324287811914ca292c51490670f2620ec67c85388ccb199414c80ef093214c4012846b0bee19d42858ca30c220cf438e86a70e1605fc3ca881d134a352c51e470b81f625ba33ac4990a6200942878119149a296451e896f135e1c1c23886748ccb0a64332850b0c221c743538499099211c4249893a8ceb1e443ca87930fb6207441d92bd0a71199614c80ef093211ac2ef808b0bee384c1cc86750f2a20742648471120e24ea309c1bb253225aa2fbc8c90c2510a62fb89c0853303bc214892b023202b42618c9b18e61194266849901f611c46ae8795103a12441cc829905ee243c03e83890bbe0f9413a885110a50a660778429125603ec2668471015a04642618c731aba1e5440e849107321e4441e81091936119424c89c111a62f6c4218389129e0bd40dd8375270e243c8438f9d1f2a044403e827f0dde1bdc14c82ec88531c8c332874101de1d1c5d88987099211c407f8795103a12441cc84288ccb1d2c183870b08ca11c426485df011613846c0933f0e02384c35383a70d860e6433293128e9703bc4e084c908e2124c35383031b011c2e07789c50e161c8e18384c90bbe022c27093328e1703bc4e0850f099211c48ce80ff09261e443ca87930d5a207441d8bdb092214e43838f3e8e1311941c4936085f706c434a40ef93d64a9446b89eb10d21b644ee80ef0e8e143c24c932b05f6130c38482f3126a1e4c3f0848f153e0ffc548470990d21b6426189dd0e8e28e4513836104a10bee08c8a63233a2c5453640ef93d6250c38a87270cba143c24c893d11ee251c257874b0232293408489cb111a2284504872314360bec2b680ff01de15ec2ec87090e16339466a85ab1081250e4f58a0310d321a43c481191285280e4f586d91406277449a8795103a33ec4698ab893bb0d144ee4a03893214c40128a570e46070e23881c285f70bec7084973907220ec41e87931a4a25ca424c78908ca21224ffc46b0bbe022c270839f11da0fac0e09289252127b6264896a93d7177c4f1c4e112e1277655187471555276e508801f1581275636b8d689397293c00f8bb2937f2e1c3a18b8493731a6c47149b38e9229aa4d7d06714351c8e36c8345140d035e06b8723153926ae2648bca93370bc45d748ad96ee11345b24849811602ac30a85df073e038c34980732522126404384c28c270d746678613115a212423d8699190a40d42e9899a8fbb022c64f44a98e3612a223fc47f0fb9267e27086db12e248a42eb868c91a321e4440883d0eca063c4d188d08a6b065c29a421588ca185410a938493331854612838901563a9a01cc5d7007125061b992b491970d344a044e38e4e138a454c63b23d1183630688a88713130c1c4472d951602d2369c0a70e59145628a88ca85d3145417444778da611da4c9c2c1167d236609b80ac8db30a4436c40878522021a040c1370101007e1fd801e823304dc08c40dd86e60372391c0d7153100461ab801124a61c8c30285d711b11e2e28a878a8853022c2ef842892d7022c4b5493b81162e04264896a8dbb17e449d40398dba136c1d9803907cd263e2f98bf492f306ec55549758c561f0a4accab912b22f5a4b9d19d058125ae2ef84e106064cca4b4caf9089a2bca3c4c4650c961e24368817092bb09940eb833692b32f146238b5092af104c5a7495593d22fca462c8c51695254e5438ab7155e257454b470d883e038a139c273150919d633a919d15dd19d6499934301fe2df2255d00521ea12748744439a04a458424e914e86b731ec58b42bb89922b42080c30706b61c340808674830f11345e34177830e10e425540df8dc2037a080c2851aa604040bb8d2684830aec120495186f626ba063c70f06f603341ac80ab018e0cd44bc40c786b2082c05582890e5a08fc4ec80c7004d206640c8a749287284c3a38a08927329dc3a08a509263088c14282ff0c8208cc0d883371d8920fe17b87ee815b0a4436c80ad05f24a7a3e5c1190e92293450d8959149d0a2610880c507ea028c04a40c7818e0a2238fd17f0ca1066636783e4815b0a4436c819905f21c7c43480ad11920204495471f83320a4436c87cb0e3d066614886d90336066438f886902323344495471f8336046467d8cdc83330a4436c893108ca032417f8198815313d427480a90e3d066649c8379107e0994322863d07f206640db49398d7a1ad4111817092631aa40cd8cd69257) (ReplayFast.packedGroup 6 0x4d9c161836b0d5a3072080c159017600b44d382730e921cf40c389b91712040429642bb909e2f1a0c3c15904e61d2439e8291030e0e2a139c02d02b209cc05682bb19ba24d43ca87d10f2e1eec4d3852d0f9233cc07c84cd0a160b8c17989a50d4e18b438e42e3805a09cc056810902b20aec66e89350f2220f44d3852d0f9233cc28784cd112603e428580bb17b21c1c4218471156e1f6c06483ed1786093c21781bb1e2909ce0ac802d134e02ec13981010577202c5c24297933a301a139c02d02b20d2414889a70176143c0cb8b1f04e61d041b1919d0f221e4c41e87e1031e02c43be899b270233ca139c9a717b20dac18182e282b30aec05d837b0f6a067c0cd8159052e00b4139864f013e046451f8a19109e2902139c74304e62aac18a8b9a857705643a48297017600b415d840f0c7623644df42bb82b20a5c05d802d0c721d241bd89bf189a0c1c91386db0c9a15c44ad8c4082b302ec14b837b005a143c0ac819b033e1ed45cc8a47119a2aa4266864f175a05de1a88705022e11c407d8d5d26d21e4441e8821072e05dc49b4159852e02ec0168159015a0aec32788cc82b302ec31c829701760dec01692270db60c0c32682bb0afa21ac62685770aaa1bec37e81591bfd0aee2d38b84852f02ec15d8301244e36bc36d829685770aec05d802d07720fc4207c64f013e1f2a1f8c7490a1e18ec2f1882287730aec05d802d0a1e0ee4327809f02321cb438b884687730aec016863b126a03e43ca878f19f614a417a8d1e873b2ac44278a86857702ec9138daf0db60c0c14bc64d09e613244d286a71866256c37d40ef948e2ebc55483f115f102ee05d92eb052e03bc36c802d05760e3646e87430e7a2ec215dc02d052e03bc4938ccb017621640cd8948852f02ec077802d19f6273c18092271b5e1b6c27484f505764bac16086d90a1e09cc14b84a1099a046408b8367031a24343cf844712d21e4c2b58426857702ec97580bb01de33ec4e7802d0a1e0aec3a1838d099a224c22688ad10b22b2a1c6c9cd144e0ee451c42bb805a02ec0778cfb139e0aec26680b7126a1e5440e88d315b90aee913862b19f6273451b8a2514d608241b38d2501721e8c3cc87c104a50a5e5558743155109ce5238743149108561b38125822e32f2077c19f0177143c07786d9024a1d2439e80bb14b22e242668187112502ee05d80ef024a1d2436c802d042a489c315829704e61f2408c8a4d13960e3c50442978a1e28b416085e3169109ce1398a1b071a293c3c08a0884e709cc5518b7f188e2bba139c4cd0a1e224c42c839c842b02ec0778125005a12640c881ed9c221b5c39987490db214c43e5924b0a160094084870b0e3a1b9c3728fe30ce63f82092c0ef0db202ec01681250e8207b42968b7919ba202c3e483610bfa33ca0f6c6d919f6489c31581ed148e23341608aa9173222443e487c312d107b629581ed146e4d9c54e41ed83da1f2410a8859071a28943c08a6a842b14ac5088273112d07b608c89db136607b4530412581de1b6405d802d0a1e29545c28b4f099a046449a8893069221643e487910f2e1e543cd8447156e2c1c3dd881d041233ec5ec870706d2046c285834901f211c46a5849109ce1a9c14b839907da1c74092842281df03bc01682150e821d246038b790a1e13240cb8b1f1a4a227c3cf8bf30f261a6c8ce880a81df08543a480bb005a065c91383031b5e1b6c3ea862b09d203bc35382bb133e103c16182c0881f0b0c5cc87c315f10b0e26489a48577126415d89a51551085610a873d058600b405d8b53032e2c7c1fecbc7071e311c63e87c919e50e2e287871713110b0e10a80bb005a143c0cb9227060636bc36d87d509d203bc16186a709920e2c29c844d134a2dfa1c5c83b12e61e4c8ce8b7e8587143c1ce84c90a7220ec3c9898d0d520b0c4a942e397b21c1c2878499135611c48ce878b134a03fc3c887950f26044435387db103a20ec2488539088e0ff4271850b24a6114c39081b705330c7c9aa4215805a2d3c05d850f0932065c55b8413107a20e43cf8793042a32b44d58538842b1aa48ce8b8481df1cd438e40bb805a14c405d86d90c76085414c874916ee03bc5d64299842a14c45a880ef137d085629887430e8e2d3c5c280ef90b2333429440bb899208540168531199a14a4077891b0e9230145bb8d250176489c31581ed0a6602ac41e88390fd236bc27a84e90606143c29c8447084632344f8808b09c20e8484b86c91cd10856077802d0a623334294850f09322f5c5a888231a4a113441e8839268e14e2077c02d0a62333429483030e861d1c5a78bc31a4a1e7c3d0883d0ec220e42648793116603d4287853901de04443ee40ef805a1d1c3a187050a1e2f0c238893f12c502ee01685311236065c29480bb244e18ac077852912b21d245bb87c3180903be298891b244e18ac3a1874701de09a45a740ef8e861d1c5a78781178502ee69587490e8e2cc2059c35508ca420c05586150fca083c6468699070e228c10a402d81de067c05680ef25d603bc4e7846b005a0464077819b0cca067c1c4927706020cf405980bb0e722aac1f88afa81772ec457e85df0716189444040b3823224d407c8791107a02cc39c8843152225e417a9302816724d426680b3016f045c21040b38f36220c57085df071500b6077802d0cca)) (q (ReplayFast.packedGroup 6 0x24975809b010e002400f8663005a14ec056803901f2027c03f819b060236bc42f84e909ea003c314824f1a71027e4e7800880732e843a18ba2803f0024331802d010e026c00f819b023210b45068a73015a290c8ce8791107a05ac510809f113a28ca00fc039003e14ea04dcc710011021e0cf800880ff2c943a18b2680732f943a18be68013002403f808700721d243a080bb0136202c34d87f7015a180c5f985ef052e33ca04dc039001202ec05e8cdd05e601fc04d87c919e60cfc3a08749010e24d43c987e107fe2de464b8b1f04ea487a05ec07f013602ec01c80870012065c58f83630f16044405e856702b1026e01c87490e82002405d807f0a5a065c58f8c070a2227245bc8363233a1e4441e818f016225543be8cf28073002405d807f0072238c04389b90a5a180c6798c7d0a26040201cc0390a62069c03f80870176002401c852d19ba24d43c9883b01de1e443e48cf3192e026a077c5130e7a2f1c22683c081371ef44428513068e2f645a7870706d21c6c104872b02361b0c13f831b02620dd4058825305d900e600480bb00fe00e428580870a26065c58f80ef013603fc8ce873d0f221e545e38807103a1134094808b08be02f4109860508a618ac38e84e5087e0e9c69986e5267d026e00480bb032e2c7c5ec836b178601fc01c80ef0a26021c04d80ff233a04443c88795107a2214403881d031e061c22f80bd0426114c31584e508e61cac3f6843e817b494c3b18d33076602f4082831f08ed061e8ce8791110a044428984370e561b0c69983b302b302f418f831d0eed03be077878712ad03be39e83fd103d00e605d800900fe056423d835d18fa021c26d8cb50a26061c1058d47233a1e443cb87930f36201c401883b0a7200e434684eb09d213b4077873d178e0fbc0948967097a1d8c1d38607132a10fa077c51317b22f0c0778707012e464420641878176144c0048c7d032e2c7c8ce8791100e061c39e881f094a2f1a0c3cbd9169e0e045e14159801202ec63e8cf3032e4b0c080c9330f2620ec3cb88030f36027465a853901de1cf42fa81cb178d03be5ec8bc30e0e056205dc871010d026e3c58ab6810f01fc004802d11be02ec04d87491742021c3fb86a912a217bc3578cbb164902ee016800911be01fc04d874901761abc5fc864f16d646743c8883d1a4a33ec56840bb8176007c53940bb817618e45b540bb81762c940c88ad113922fe205dc19715a220045fc409b805a002446f807f1796026c32787c916962efc581863304da02ec0f68781156502ee3278b4b179609b45df86330f02065c559409b801200b45e588df00fe1abc04d8b4b013e2efc4278b02813723ec0c888fc80ff14c4004891b005a21c426c87490e8e3042004c00901361afc08080ef0176002404d86bf119201fc3a0802d174a2fa459487f70bde3472077c00901361afc0778101835e0242077c0bb0012026c35f88c900fe1d040168be9165209d44f481bb0626232a04dc0bb005a040404d809100fe02b42618c9b08521c241c48275037614dc1e8409b817600b4453810080ff002401680ef01361afc03f81af11e22e0204dc0ef017610a404d80ac81df002401680ef0d7e01fc00480ef030e06be26d846b0bbe25b20c3c00901de02ec0168bcf258e1afc5da88c91606027438390670f2e1e6c4018bbf0d22056623f885481df02ec04d892b126a1e543e8802d1a7a024414884c3193603e41a482f503760a9435386e109ae25da04dc0bb005a229c69e407f812203ba004c0bb005a021c0ac81870122130c03f87410e8e00241608aed16f628ec49082f30d4e41f4188839a813326ec6ae407f82b2061c04880bb0a62002403f8442801305640c380910a62002403fcca31242069c18f86e1026233d416e86f5098100260168087017610a41a48187017624ac0168087085224d43ca87d10f1e1e5c3dd87b70f221ef40ac80910986326c10480f90dc20e2438482f504d206ec29b829f044a055418881af05020a0c04d809900fe0744004883109ae1b2c846425181f234e20c3c9d702b300b404380bb0202056465184c312420cf43538187127203ec128874110122dbc5d285fd165109465c087d31605061e016808702b2119405d83890986061c3a0853516de2e941288b28830f00b45c086131605056601680bb010e020449c81590e8214d45d28be913d227fc5944159817600b45e78b4b176a05646868ab282b300b405d8081032e24e2080c65f0aad02ee91c88d7017503be528801f176902ee0168087020221c405d802d010e206400f80ef0e8e0bcc5b68be709862c9c1ff85870fc103be00f8bb5126a1e4441e88c5091e2aca05dc02d010e02ec160834502b2251c25780ef15ea2e2c5ca8801154905660168087017604064388b810e8e2e8a05dc8d7017503be4d486e3064e0c7423b86c725ee26f205dc87101761d1c0cb802d15a62db40778be710922c9c4af8bfa81df1d1c0168cb717f502ee0cb802d10e22acc3c388c4805b056405d802d02020dbc3da80ef25d60e32077c0ef017604040cd819f06de056401687b525d60d2439e84c90e86143c4938949130e224c9b3848d05861e5c33c868506260a6c4e787bb044e2cd2077c0bb0202066c1b787b5033e05640168187119a0e343e480ee830f00b4080819b033e056497589271292) (q (ReplayFast.packedGroup 6 0x129631a838c89270c7c68c448f853e349415641718daa05c2240c56101f90cae055861508ca10920e5c32b03960674554422d8a36045c4c241cb83962e141b1832b0342291c1168ba113e6215a116c32b09aa0cac0d08a4703962e146b287910f3620f49a58ba10a4608b45d787070a423afc08886e1097e259c237854509ce118c83c8b8e845b072c5c2832b0342291c6b28791107a4d2c4388ba08013002411641b9801206e2011c009004502d600480b48837002420d447f801213f223bc009260d11ce00487aa88bb002497844598012314222bc00910dd1156004845488a7002450744518012288a226c009146911260048b72888f002422844458012305a221c00917d910be00484d0885b002422c44298012115a209c0090e99103e0048b22881b00245fb43ff80122f221fec00918150fc60048c0c87db002460743d180122a9a1e0c00915690ee60048ad687370024529439780122f4a1c6c009176d0e2e0048bd0870b002457b438180122e321a3c00914890d160048b9e866b00245c1432b80122e9a193c00917510c6e0048baa8633002453e4315801229e2185c00914f50bb60048b2c85c7002454642dd80122c42161c00916090b060048b2a856b002460042ad80122ffa151c00917810a7e0048b70853700245a6429780122faa141c00914d10a060048b9684e7002456c426d80122f52129c009183108ee0048bee845f002460d422980122dd2112c009165d072e00481a5174d060e7d78ffd027a430a0a8c4cb121d04b62f7860f0056011a080c00917a6054426984690a464a84004822514ae03ec5e9822917ae11a45dd8101178a112c66c819d109e2ae4584838f16a2082c096811100122f4c2c0856517b634045c3412d80122f4c0a884d308d23f6c1128a571f1a050471686e1025a035406d822f012a040a080cbc500122f4c5dd819d15720894084815109a608a45eb846902020e3c19c8b5082a300245e984dd00122f4c11d800917a62f3411281510a4a08a4234854500122f3452b84cb022e2f5c5e985071776060c80f844b1789060e07d84cb0a360614007887505d61b0c7ed8cdf095a33bc185817e82a32f145ed822917ae18bc1398ab906d6089452b81170a32215c3cf87a10f4a206c3c7888b0e561b0c2658d4b01f612cc0a8410197762f5c2258b091ac204042af809d1bb6072c8ae8623100a12040c1422980122f4c11481a114ad08a60048bd3045208ea125c223046b0cdc1324229801208d45ed822917a611a412588e51799092e00480fb06d6094a11ac00904522f4c23482ac845300245e28bd30a0e2eec1398ab904522f3411a8bdb044a308c52b8b5101f60d9c136422980122f141398ab917a6092c5ed8c2316a234943cf87930451092e0048bd304e62ae426984e909d608a43c8883d1d7e04448be42298012177c5e9822514ae134c27484eb08d20e4c8ce8d5d012e2e1c6b08d37049626b431f8c690ec608a2139c009033a2f4a136c00904a72f4c256891d13cd093e2c89036846b00245e982350477067455c4235801211c41fd85190e0e2f4c1b588550f4e068442b80b4844b00240d08bd284272ae439b8ab683db2f3439b8bca83a31c443898104835f0d0c12441918a121a320c3c8c3043a088475e4159805a065c0048b4d156a2e0c4e48bc0805b00240d08023005a065c0438ad90012008c5d4827b0a99021e3a2802d80120684011802d010e2ea460b819715b23004004923913922dca043c009005a06840cb815918162b5c004802300121b6c181851b06c62e9c07f86ad08e2124c9b484c7022225c437e80870bba1b020acc1a1032e00b40ac8009154e00245cb818715ee130c4ff4187a472489c4ba899282b3065c01681a1001205645678bf7247246744dd8b6882b31ab4238801f098e124a016c0090342008c0ac802d182e061c5f6402d80120684011891b001205640d080230e762fbc181802c82b300240d0802302b2306c0048023175200240118c0d08e21c1c28c8c010e6221520acc1a100121c1439d8bab181e300c1f78158830f0c0c0b5c00900462ea4261838905462cb20acc39707090556283832a8263002458281bb17050466004823482032f5c58485f5177500b627085df005a1502077c7450e762b7a05ec5f30be22bfa05dd18726f9024638d8090815b02ac458409b8d4e352a023c20b06e622fc111820b06e622fc8cc81d7008e0ad411d4091969e18bc5a4408786ee317a040c20b06aa468419a89d280ff06c422e842680d301a409a40398e021c0c2d0853e805b157422e84e10bb5007e9138643079a0c0c36d8377247225c468285d918dd004606a8006801300e4016801f001201fc0438091010202b4008838c81030c04004407f80fe4bac004407f807200b400f8009010e249c370836d060249dc18f82e70222133c210403980123304016c01f001200b401c831906ae021c056809b00fe020428580fb0e4224d435387950fa21f24344809f868e06ec17a82a481372e8439e8ba480ff29dc39e8a7280730024975802d003e00240cf8637010202b4261809f00fe00e49a8863124ee0c7c180836d08ca0e2404d409f96521ce4593409b85ea24d43ca878f0f2220f407c81bb26fa421c00083110a6e06340aa905b0222080417386eb20b901fe5d28739174500e60cd8008803f) (ReplayFast.packedGroup 6 0x2ec18d41c584a60ee40e584cf07f9061e36d8028825b0be40cf819b01020bbc03380290d861b5436f86db0dc214540968347068a0c6c08b884306d61e94445872b0e6e18ac2588477070a0bec191412d8a2a0dbc177819f05ea0c641c3836b0696067c382835508a20364444879310f6247c459829d052a086438c40d986d602d439587370c560bec18a408187a20bd4229406780460be41938029033e0c2c07c82f501b2019c04082ed06020102040c02906de0d5410584f72332034c06285c123422764040812d206d019e00181d505aa019c02082ed06aa082c16d4041842e49b47f78ff1244a07140208ead04423eca06cc2f900460c9c0cf830b05ea03e401480d905aa061c17681bb2605061e01482d503aa0d5410582390ed60b6c06d84a31abd036601180d905da0d5410589f681b30be40118327033e0c2c07c8217030e111418080d8830f0be401183270376067c18582f506021aac494904101aa036c3c2818683f314240114029860200a2024c20526cd00a601482f9034a008c02481f9064e072c39b83c5063507e602481a50046067c0cd802905f212c40fc8315078a11ba0fcc37303f211741dc8477126a421c3c8827f062220f4173885702220ff475f839104a507e607c837301b2150439b872f19c2089206cc2ed05ea09dc982937c80930694011819f033600a44a081d703aa0dcc17c84b10e5e0e1c18b831f067a0c84173906d0222036406a80d30d2a17bc0fc82fb024e1a9c024832707a20c6c3ce8ebe8093008c024830b08a60c645ef836b11a2382a024c04901f224d48cf809e83f302d4024832305ea06ec75e9061013a08ea014c37305f2067c25883870336069418f835705ca0b9c12e811103f202d416e864b0a820124014862904a20c8e1e8838106361c94499425184a202d2014c2f906e612c40cd81a5070e0d5c18f82e7033e047c172825d03f20b742a080290ade4c045444029805202244634029822202d4325804900520bd419385f9070100a608880b50c96012432e83230d1600a2024c2ed05c60e1411291cf06d632f2014c029065a012422c821d20aa11cc0004459a19e11cc866432d830e3762191c46b0d310b760cf80b5034a066c16e81c5038e003c438919485bb157c22c853b118e0f5c1e580e101b60cb417a853909520b720fcc373070e0c7c17282f90962075c12e848d07121194325865d07f60c9419181a5033618f431f882d0af2177c35088510a5e001420a842d07ca204400891a90076155486681f921c115560f881f522250a3e219840d0c8e0a0a093c127051e04d2246c387063e0b941ab81a50336067c24685419ff23fbc37d448d8212155c4388851065a12342508554891b0bd412882e3081e03e42468fd109363f1a196c38503960a042a082770942231c8268f5721de038406d84330659155e8e185550a7e094419381cb0e6e0c6a2aac347061611444cb83148a9711bc18a4541864e17cc0e5453f85da0b0439b82248a730bd429c453b8a7614fc82681ff211d14fe0fc81f1221114ee86a912f03ea417a12bc3732129010686a912f03ea080482f80411ce5047e12b811e8a73061c9be453786e620ba186c39705ee111413d82b50a6e09cc48d8539089235d4692830d107a1f7c90f453984ce06bc1f8453786a6111229ac407110e4994216453381f2072a298c5310a663fb40a08e488a67050c0a58e348a633fd482d813f1c9d0d861b0829b06d209b21b0c36506c208a2296c7070e0a08ba295c2f1068d0d4e67d83528a53148c26a89648a430bdc10345138e7e2b82288c7371779143e048815e89fb403c7368141223d07ee0e5873f149507be30d84fc83c307bc7108f4903c23cea0f7c1ef1c3e078c70e41ef83f607ba285c5e9084d13f61d0922289cf10cc95784bc89cb00049a292f31cb50836295820682ab118c0aa4091841a02445ec44e3913644720a6c3770299136e24d849d205512a688a9123080e3bc21fbc0ef15b9083604884a916a5025610680a1012a0fdc30f4297852e136c0d28bb889b7136c2738ac109ca02d414b84d513ea2f9226dc29708d213f45f984e5016a0a5c26d85230a4e2f9456085ad09c6072a26dc4fd17e60a5c4b284da89fb160414b44e7833a0a5a272c1a1052d05ee1a1817a89c7487426dc73b17e11366265883e89af008c22244d18a12270a24ac02304f60e5a237c30b0e6e0c62200c2250e760b0a1a9c19b0046197448d430589ba116c4b241a380460bb205bc0b708022a3a05bcb25016e2c1c0d189f51449068e0d082c0816f0b0405b81a3144902de16080b703960d4c182846f06be0e1a237c2c1016e072c90e8b31045a2c92200c19d058102de20084c709aa02dc5924401a33a1e4441e8401164a210c2684401a33a1e6c4418795103a1e4407c852309ae04442c086e1166612fc4b387070a4211bc3ed8c2916621ab40ec8495080230bc58944d7907a3afc268c5811665133e1b5936682a714841b58153031913362ae862089931324347814b02923892264ce392022051c7c444c1a3861c7a1adc35b098217d44c744c199622fca199c4610d310afe1998003057d0e7e045839f0bbe216a17dc46505f512f62198446892716542cd869886770d6419d88ff1246029c24944b387fa1d141f842b9857219ac338868322e912be81d81e71ca1))))) (q (q (q (ReplayFast.packedGroup 6 0xdec27089e312b6177436886fd0d460b94045843503aa04840b680e3047a117c81b408180a60d4c0d382430cba008c029891b010221c40ac408180a61974121802313e2246a033c65d0046014c48d8067010202544f840818152068c1a98023010209ca054c65d00a6008c48d80a900ce0dec62692270db619a42b88157120902a632e802300a60c3445440678cba008c029891b10e2014c32e835300ce008c193810111520bcc19f82730966125412440678cba008c029891b00ce0402029c053014300a4913879913f6217a040c2b5188e1122029c65d06a6008c0cf846f005249dc366830106aa14fc32b81b904ee435c17a808113261e04140404786e6068400282ff050a24540238c5f0daa049c03a82e4808f19040d889310bb20cca00dc27d0479001664b819d06a601242358379019204ac0ca84f3083a065c0cd819d06a6012402380e300a6006c0548649000a028408a828701e603d42ef863f05fe01f437d870307f2131c05a918305ee1e3208ac0c906f204ac0ca84f5008e223c08180e281431af435a824a813f0bfc2bb82c4800b13cc054850d09ea13a41cd82c300460ffc296864505fe34c41428c5f046617644d084930d32131c2118161071a344c0024053833a065c0cd802300a604041ff839b066a045449a4053819206740cd81970256107408c804701c601f4029873b06320fb4102815080a701f4011832706160fc41798150808f0de4064812b032a1434279841d032e066c0ce83530092008c0b9809700a608e404f813102d60c9c117836502f609d40d1820b0382029c050804704be095c0b2856282d704c4064819d0336065c095841d00a6008c04b8251047104c6064819d0336065c095841d00a6008c04b823902020ffc19a891f022b08ec3ca409f8046025c0248211047205ac080826d05460cd448f8791110a317c08a9225080204c404f80011e62421c361843706221caa0b5c0490422008c129822f02d6110c62f8365265204540d14253812e094648f873b0f2a0fb418d823b903a234a11cc30b07361cec18c4211840a14ac1cd405381b60de4064812b032a13cc0ce83530092006c054864505fe34c44358851036e176402940a984ca1a5c19783210ba6176412586b518b21bb445d4027851202a4013412b825e1f1411d819d06a601240cb812b0bbe04440cd80c906f20f9408180890512084417580b504be08e410282d3023203fc7e38f19051e3f2211dc19d06a6012411d80c907aa038c610863e847706741a980490bbe08ec0eb8c3d033a0d4c02485df04760b4c17086ff03ae189c14481d8847706741a9804906f221944738649042230f4313423986f203241a98049050a08e4190890904be191417f8577058a1ff4170812f02e620d437d423986f205cc6e582ff0aee45ea113c4a91dd210147764225a35a0422110c8d506261da210cc6150665053e26580fb029e35720e2c4eb24f506d629189c68367071430585ff036e008c2848215034208640da85d30de21bdc0d98721051a0c7417282e700ea049a0dac02308da06d434b4219838a008c2368509036a151427988b70baa06ca10ac19d004506d60da8022840b0bdc17a833481ff03ec07f834683b30aac60f41b5836a13742ef81c50c1618440ec86b30d9e27ba0ecc1b509ba076406a85df0a92142439086f90e060c7419085c105aa097c43e41d9838a177c0da84dd0a520fa41f5929100164c9a0e2c5df0d3206d62368022830f4a6c011412d9e4640348098457201d04a633582b90cfe19e488440f98e8a012204fc1bb01f224d4843879504fe1f44173809f02221a9c2b98420824b46748c981d8810f1e4c04388b3123e17bc07a809718da1092063c81b0f26357407d84cb08e20c3c20187d880e701cc94840958da61c3c1bd80cd19d2082c4a880c706b21d4404a82570ed60cea08cc34906860cd208ac1c1044626b207ecc4d01f90366235887c817709bc103408790f61ee41a787191956089a024c023009233ec0cd891a8093012401181cb0772021c48d8029033e123c9648314810f0ee402484d7039621c41fe851b010e00a40cf829f042a0c52043c871077201241c5836307fa135c0e5808726ce0c52024c049050a008c26b80bb0716246c67d92271b5e1c3c1bb86690afa1b6c15683b90c56171427c850d0caa31340888363058206343e1879f053e1e4c2b88c411bfe03d445940bb9096135c129819f03360c541dc8cc310863afc0da83fc80930c0402480231235012602483010715012667d83b90092044405d831505fe072c43884d706c60ff428d8cbc81770dfc09482fd005901261bf866900920c54033c8710059012633481cb19f60ee41b184d710e20ff4174812480830a8c28b851d07fe22ac1364029834a00a436182f9030e02ec0cd86d50dbe1b840cf89cf00820f4418d8347068a0e1428a836b022e210c19187a51b2a0bea020c0bb00521b8436f92770642095c8db8301139e067c0cd8187025a019c17c804905c6046422980f900824c0a024c6e10a2a0364112831907da06ec02440d98dc21b7c36a86c3038a02d422880d907120fe40dd88892082045482f41c586d603e449a93670f22103c206883d110a01040dd87c70e5610f482b40bb939e061c0968067004600a417c86e1060214fc0cf819b0a96071439b82770be6) (ReplayFast.packedGroup 6 0x10bc41392630b110166021805902ba0164035925f20a101ae0218e4701a2412482580511fd6050440b842f104e496482985a90efd016602a904501a241241de805880ab010c72380511fd6015c06890490282127420d842f20a6209c8fd83af0b561bb482540518086391c068904900aa010c7238051208a016c06880e107c6117c05a4059a552410a028c0431c8e0344824805100ab052c82080e120860304954904a80a3034482480431c8e038482180c120960f0c03b803100a204dc04140518562010c72380551e5e03048258059205e344403b8e0704aa03840689049208601ac0b780c510a2048c0998051090e4144120810882df034482480e104ce410a09bc76f105210bc24c92c481c3030482580431c8e0ef48228137205e07ac82092850086391c02d80d12092038420d41378182412c1de90450086391c0689049026e0b8412e41378086391c0689049026e03860a382808183010c72385cf10a6080c1699040808705bc1df904507ae412c2d5804301c20004068904901823e4c13e87f51026122c828934d07f619fc21640c18182099409b810881830a3c0b783bf208a0f5c82585ab01c200040689049056e41442bf82931fd603043fc884d0cfe1742149c265026e03ac0b7428f84ca04dc0b780d1209241040a181491fd60a060758f9284cb05bc1df904507ae412c2d5826501a24124217882723f609f613280e100020ea421980d51e5d099e244923f1f2505be821826501c2000406a80db1e5e3aec203826704da41141e5816e84db018421982530755099e07080010fae14d482283cb2095099624c801082bb0b54429405b81a24124133805b093a3fac170902f03d60574820424f838a140202dc2652086016c09b80d1209209b41e7842f049e0002136c0d12092412c2d5842f253a0eba127c82723f60ebc1d5824f08663cba133c13701a209748244265826e0344824825d01a20e9c03e839907ce4124372848720a1097620d905281a30344128c46908d6055a108c251075905be33f904a81a3137406890450792391c108904b10a6080c1649041005200140b781a681a3097410883a707ca004412e8211074e0f9424c90430002412c0688f2f00c248ec83840d18932084482585ab01a23aec443923b0fce01948fd902f075210d4218904e84bb084482583d51c8e0974101904084bb0f5472383bb208a016c108904b0b56000437786f520a641442bf867f0ba221148fd83af094e3fac1698852842308441ef8e46842308441ec800084a74804223421189ba0842128c7f5102610a2108c157078e41141e982112085093e2d885b7209e10d481742118cba0844127904d0b620f72127c65d04224134343904f086210a4900899083db1f8c0f6911b094e44b20f6c49d09c505b612781ed0e7e05b2127cc15114a2f3a125c40708163a12086c551251608dc8d740cb8b1e137444c80cb0bca043421d423f89ba23e211dc73b0a420c6208dc8850f7a48c408d410d8d3e043211ccefb1e06127475b423386b208fa0a8d0ed2172077483a413ba16243840ee906a8167054409d4039a3a200e2056c0ad016508460188472823f0dfc016401181c2004204ac095023d0816343824e83830c9415f41b989a2008a0cad21d004505ee005830880270744009416d914a30420b5c8b31821059645c8b6c82c716040ab406780ce13f20b0c0fb1a11055e012804881d303a424e849b2015054626d9027094e45c209fd00301d2127c879413ba03a454424f9156826312d425b8414824304c409040798b9601e43d74131812a1322095c0011cda07cc867406f80de1562006c00d08d2008a093c16d18550486264811f989e04f40a08e2a822b19dc0a5813f200d019e033814b140102a64ef80a9027a051c71e40d781ae045c1ca40f583f20d7439040a99fb63e340a08e2c801b07e4011835d08f645ac3e491ab033a02a49a68c2118b600346a340a980460d740fc80a902c645ac37983eb004614a48a3921d22d61f240d0810906ba07e405481630de627bc42885452356483406a80110efa26d407a8115023307744e841159f723ef47d38f1710c23f0207ac02303421f24064c0fb016902a601187c90322175c054400d801a002c8bb80e2815302a42e38474815313744fc409f813e1a0433f90ce813f448434290d2812b04ec0a1813f1c5d022e2048c90810319f4202829680cf3a040a18e3c80a7037c4eb4025804a1974011805306a60c0c66288a880732144840825e804b019c0298745004a0b0c2f9865d06a60f04011891b04ee00e436d82a30942020414d89f106ce31e486a833505261efa040c65d0046014c01c802512361b6c25080670e8a21c41ff8daf058609dc2f9835307821934040811f08560ffc86a900904ae245c877849b220613841cd800f2436081404f85771a361bea040c6db0856045c24f839b09c2440a01cc0530cba008c913891a804b197401180531236489c033874500a61974011891b01020a6c13383ff012a0cd401c839b040a022c01284850cf64342045c65d00a6019c3a280810536008c48d8267012a0e6c10283ff066a121435686730cf6436437890d28073197401180531236019c3a280810536025405490970c9a0cd4133808b09c200e4488800b258a117c25240a980ce1d14029865d01020a6c011891b0c9a)) (q (ReplayFast.packedGroup 6 0x7160e2800a836b06d400542038a52002a0fdc305001507be0f7800a83ef259400541918322002a0aac155001507ae44c800a83bf119c00541c7912a002a0e1d1f30015070664e800a834f25f400541a58b02002a0d1c9b5001506862a4800a80f701ec005419fa6d6002a0ced36d0015066e439800a8333484c0054197a366002a0c9c52300150606269800a82f3068400541738a4a002a0b3c5270015056622d800a82af1514005414b8a0e002a061c0c5010d015602a80c2818b002c0d2865d018a042a08ac0db0016171428386c90a160412085c767008d03f626e800a81df069400540af8016141c2dc84c08143154c0054099833a002a036c06d2521014e07780fc80930984039825e8053035469d4023822a3ffa005c00b02ad007e0118031003e22d2011c97f03fa1fc200fc1df03ee395a005c00b003e008c183839e803f007c4eb400b80160262011c00b003e0562005c8ed033e028400f89cf06021b3400585f6802b3e547ce814b1c4d002e1b692770602008c36f86cd139e067c235883726ea345417080150016042c07181210e4602ba011c31f053227ec172401f8c7e008c1b9801f02ce00a437080530eee3124146922c8053059c1cf801f85fe48e401485ef003e01220b3c0290131047e0db849310c501260118101024a0cd2012ce5303ce40f200fc01f034e00943a280490606229c1cf40df8dc20cc2012c01f034e008c080822f004a047c39f88a7009100960118101045e007c13982b5004a068c2a1873f0892012404c82fd01be0e7a04cc01f034d009601182b5004a0c2c01181010686007c139833901321122012c2fd004a012419c89d7073d04be91686f88253066434b411b84a60eb2087c59b18b5036679c823d0b3640da04dc471099605e2038cbbb0e7e2fd2020d06f0e3100b622d850707ae0f7c2a280db09ea46ca00fc01f06a6012200fc19b008200b400f8335192a049200fc005032e00b400f810e80830bfc1ba801f005a065c0cd800500e2026c097819301b21314361811106a20104087c3610e7608a4137823a808301041cd809307fd03661648e07106e1adc23580e307ca3084094409b832e0014142837502e634c4761816718be17240058f290382258404d86e511dd01c61ba80708137007c06c402d832e08540cd839702360c2c6b28795103a00b4496810f01360fc2016c2150616007c117819b072e35943c987e1000a11241b48327005a060208dc1a303360d3410a80050892082400f822f06d214b41ba839704d6065c1858d65112e081c3c8832705de24b41f885191952046a063c4cb01f611c428c836b10864d9c25689e70f3e1b143c9881b07261244063858b006e47f43ad86b0831f0dac116401f831e007c63881a6803f067c00f41bb87b649fa0c7c19b003d061616383a4827f0b2425d40e981d204fa094c693025201220b8cbc301722ada0b7c0650761057634b807307c904de3a2873716160aec5de413395662c0c5e588eb1695048e19f824881ff13741f140ef81de144c1fb40fd84262aea07cc8bd15a1034658181bb1701022e254808b044d02f608080bd160e17cc36e8296815b13a427584d522f900b61378448803f008c016839710e20ffc3ba81572472007c4f884c703860cd2016c8710eea055c91c89f100590286056830b01420a0c06886cd0336114c228834f1a4a1e7c3c980ff02fd0346014844c815b02d49b281568143055c05680b4810f011c04380c50ecd021e0d28048808f011c04388950169021e04380470142114406880f918e2055a07cc39b089a114c4af828281a302d43c481568143011c05a87c90616028418e832906e20e6c84180f8814302d406887c9014222a2068c32b184a275423280fd212d021e023819d016a0df41a980490ada27542328480808f011c50a819d0631011e05a804714520c6428384630156021c5408615270a086421385b907e6266432d408781a229640238a29016a1f243b64047816a0c640918a8101a2031452c8363008e28ec1a08461041209d45418705042e06145378aa10822113c05c879f0f4618ac17782f10eae1f04525827f049a021c0e7831d02e20b92091c047024628ea023c0d114b209d40628a8306820d8c18c80b50e8a2a04099838305e2011c5254133816a0c640688a59018a2a0c1b187451502118c4798a6f0a3e085c3ef87e1107a1e4c0c789b10162025c02380e314964c2c0dd80108247311c53740d1834a0c62062c023016a06540d987c924a6071c0d280c50b0207ec05a87c90366034451280e1837609d401840d181061eb2062ca55143628f4041c27701050306302929a810706ec01840778b6210c4338821080d7148c26a935a8037006c212405b88721f3c24f849b2035016602c805b093e129c7b7405b8f9a3c9a02ccf731f02127479540579c721bdc71f4055801a2782028c59126ed00c60218e4700aa41040188203209500c60218e4700a23fac02b80d12092050402c9053102e106c822842f077a20ac82187710062020a02cc5bb01a241240218e4700a23fac0a085df0dca41442438157208616041e783bd00020714822850100b61274539866d0cf2413c8e1904c80ab01647c98055208a0344824806b077a1224821406b808601447f580d100d6057440b406b8086391c02c8f9300a23fac06890490282) (q (ReplayFast.packedGroup 6 0x41458781c881ef139442983db0d0612ba017c17502d200ba07ac0db07d503460bc80b5034a03445da84cf17790346020829702f202d407a80d101ba1cfc13c800d162d03d602088e9052d038679b86850d023a0a06ec0ef01b301040d2823a81a30bcc09140bd84560b4c4f24017829607448db8105002e0fcc23e40a78ad246da039d0db093a4002032c0650cda19fc8854065a1ee199c87d401393c2004c2af404582ce0822012c2510cf61a140128fde80732f1c5858bd9109e2ef2002c2510b7203f42ee85df01de00149238179016a026402281f9032a066c10180f50d6646ac11292f503461bcc3728337063a0cf401c806505ee0a64088800f12f601f4008814f01a10196032825100e619ec9c140738a6602dc7ca821d1f6501160bc80b5000a03bc2ef81a5047601141ad80bd0e761cfc17b80dc808b03f40d285df01de08ec128809900a605e405a8005248e011406c810100e644a437680a701f60962039c0fd034a177c12880ef013207140bc80b501f601cc0888139014e050410b86ed079639ca06cc36301b2037439f827b04422cd206ec253183903663a2873b26522cca039c1a50bbe03bc03985df034a02ee077809900a60d8c8c192451d7e063428f824f180d01ce04c805300e60402022c0fd0bbe0694077809900a605e405a8005248e0bdc08080450292050c039c8b30f2220f475f813717b1011688181f103fa422c7cb8e8c800b177c0d2865701fa16e40c885df01b202ec1d3820501de0694128862b000a082c0bc80b5008a1bb40e280dd021247e418e833d0072064c25f81e10222097c058805301f601cc0bf8791107a310c0c5851f178d01ce1b1818900e61e7c0e587932671037617f8044814f04440da813880970fbc28f804b087d01ce0bc80b504a2093c03883ef0896147c054843f0222012e4a2880c808b05e405a80fd0b7206442ef80d9017608142ee81d10096029c0228015922204244f280fb002a07cc0f88e2a8097082c2dc819101fa177c0d285dd047a01cc753804b232e048436084b90df903662dc8191040a177c0d2808901b616e411e820f187607dc32940cba0b6418c24d905680af04e407785df034a03f40b680e9043e07cc7218e3b0936015a039c25101c608f41198073212e03fa05dc0fd04a203fc4bd80a701b1011e0ae80e2808311ac02081df079a21c42ef80fd0c7e30f46918c1e8083032c31f85ef005623b404c81eb08d603f40e285df036605e417782ff023e1a9c2cc86e9008e0854035826b036a02d490b84ef1e6a0a0408882d30416037419e80bb008203ec0bf87910f2a20f43e880e105420a941888119112d03865558ebf1761010639d80410e322e7455688790a3e0d8c82c40bb82021c2c07b8718808f047c35382ff0c7e17bc0f581b3008e02ec070810117120d4402040e18176011c08f863f0d4e0bfc2f78099068603845568ba5024a1e749a540e1868618fc2f780990366038402085ad15c103860208c148177011c31f811f0d4e0bfc17785ef08d6177c04c81eb036603f4070873b06ca049413e8ad30176059467581d90986153413a8b2684fb026417782ff0c7e047c02381b303d617bc35380e10e7604941b2936704fa02ec54f427d8506069e1cc809a824b06cc13e8ba281c304041a8871910f2220441e8765126a2e044218aa2808f0bfc31f85ef03d606cc0bc80b5008e130c1c480e10202049451e40e18e7629240708a26823f11ac2ef8c6901fa069c370811e83d70c04065c63f03d616640654285a6963052141c5df01fa11ac3ff42818bbe11ac5ad88ec841f08f4753891083ef083c119419b81fa07da0c3d15b2296127481040f581ea491c0c34139821605b208dc11b0cfe19e409c411b8336046a085c10b022e014a13fcfdd0d023ee213ecaab018e2ec2139cc1d018e2b72135c1930302055a125c433011a1eca0f3c00d0201066e12886730cf643da09cc6852211046e12890f90d02458a032c0fb1f99009609c819b004a231c1e98e771d0a394c73586850452092c70d80d31c46018421982110b661bbc215402580ca04e47468e6b02f202d409e81491c8239cc169802480cb04e4729826b03ce04e4746827307f63a140cd81491ce60b4c73085b700ca046c2198e2301a60972135c3fb1ca639ac1358e8484e70fec09c8e6b1d0a39040f3813d1d1a09ae1e98e770d0a08a20f3c17903cd04e60bc813903cf177c061413981fa051c09c8145225240a488182d303ce43120cdce7f01fa454c0a3819b02f202d20cdce7f07c6066c20b80ab21de04340f99076833705e405a819b0185099e21b843d229244640a1901a84cb2dac13d8b4a84c3064c104419b991a066a12ec14b191a055a0f0c2d30dda06d2089c1e102261d620f0c1ab047d057e0af866f13c9020e5c08083160505c698f817103c109565a7827515d5094e1b2873b26522cc2127c24f0e8a1cfc604424f82021cdc5e3424da2b643d40f490ba8483052c21184f502ad08fe3aa87b103a508ee0388296845f21342e8407180e21d142884229885a499401d4025804a07cc0ee8e60805b16740ed400b805a002a056c0ad001503fe07f800a844f08fc0054219849e002a086c10d0015032e065800a842f140400540c18182002a035c06b001501e603c800a842b23cc0054213a35e002a104c8f90015) (ReplayFast.packedGroup 6 0x10e29a801500c900f616a81b510a100be2e191b710e21062015c179018602d400d86968047029c001401f80c2139a00dc01107d601b41f040158d0614d2009c0410026006c06181a501de05b404c813905de03bc07e809900a60bdc080801f06a21b0c37e86a70029007e28d810106a2024a00dc00d03f21c54061801301de094407e81c3032a071404c92f5116e0bdc17a8003039600e417a8083018e2a8a009c2510406004a00bc11d1d7d004e1288193008221c417780ef01fa071410480c305ee0bd400980170dc201ac37e82bd01be1b8407e800512820f2c2874017803e1aac1e5806a8027094407e819302ae13c427681c50412030c09f80df0dc202b403581d70bba001437e82d90796004c084815f0395004e1b98d370aee0cdc00985ec802b22bc6a54003805e000c07e801702b20f8c1f485950bae00ac2a8895b008205e40618099038e0e8c077814b04d600f400a8195027205b4021802305c247d405e81fd03e2392c00d8e4e8047008c0f885308087052c0ac826b008203bc0e38015032a05b407e809902f204e400b800307d20f8c2ca895b0bae00ac2a8802f007a030c1d1812b00860bac2659010808706540b683e9017a0b1434286a70dca02dc13980cb043a086c6964015802e05e400180ef008203f40ac83e907c616540e3809912b6175c0158551005e052c135803d01860e8c00a403d85de1bcc37682d30182015a017c00301fa005c0ac83e307d216542eb802b0aa2256c02081790186071c077814b003e397437980c104d6132c0b6402b815603d2004c1730411000e04c804102f2000c00880c3001203bc015827b04ee09c45a48265152e2b8c2658517001a05dc080402b84a2002c004806504a2000c07e814b0346055a004c1790022005c128800b01fa0f841d08003010e02140178009005601a40d680f101de00f40e38656807b052c00e803d0e1e05cc28283f3029900f604882f7041900ae00b8003002203f40bc825100160f840438009005600f425583fb085a203c8fd84cb220243ac06a88671ea500f61fd8bf915a22dac07d8d2500861e7c2a88793001a05aa015c1cf19fe03a45fc8ad116d603ec692836701721e7c3d187930f8232cc0bf400981aa000c008817901fa005c128800b07c2021c01e8085074226dc01580ef0996002429e81c70aa2195c58780ff036e1732004c83705a6002402282f7038e0242022cf5f224e446c23f911e807b2fe45688b6b01f63494137879f17961e4c975816a8057021401783e1074226dc03e802b007a33fc05981f503fe001c0f685510cc20b3c16580ab014a03cc01f8900807b071c32b84cb218e002401e8b6305de099a01ec657218e002454e8b7901ae054a015c3e10742071c077802b016e09a412a402b8cae016458781b6803b43ec88590f108fe3d62008c0fd04c1000e020802b01aa0e84001826306e62572001c25100560e840a58571008a00f4015828902060dcc001814b002e0f541d08251010a00bc023801d022a0fec29e8c6701aa00440fa81dd02a23d24864849b04d9011e0c9847925aa1d8c050404580560e84128811500560a24081817906e6000c1ea80c3002e007412883fb0a7a132c02140038006425c0668550808703540218c6714ce09b40a881e3213900f62e0810523860fcc43b402b84a2005c00e80fd07c100a6023813a803b09441eb8051003a035413185bf06e608d200ec2230ae202ba00dc49b1ca9005e0bc80a3074200a400b803d0036007408283f3077605641d081d10746048c0a584270bde00ac1df90a310a6038c06183db2102064c09889830376041c09e81411c4d00760518029002e00f41df801b0b96056427283b307f6007438a80450c3a214c07b842d102a20cc20980cf84ea02da022c159191a07ea00ec0a3077600a40ac825d002e1334014803d01460efc2e583b70746171c2e183bb0036011400e812706b204ba022c159008a038c067820b13024662051c029032e13d4113407f8a66021a023c1e3213500f61de819707e6256a00bc02902b2005c1de83c70481005e014803d0742011c1d985cb002d011e0a5810507e601fa00bc03d077e006c3af83a1005205640238c8d002e170c3494047807a0e840ac8918807b00a40ac891303620ecc023819709ea0f24104402981b600a40868159007a0fac20f8698807b00a40868159077618340948698805303f400d80ab021a03bc06d815902960fac01e83a1082e0264051802910a2214c07b80d302e2095413185c325220cdc12b410d81de0f1c1de85bd003605640a5810d020a45fc30286010242048e03c82088243071c1e383cb02b2052c72e826b02da04660bc84cb018504361e383bd02b216440cf40298326380c1da81d105bd006e0148551015600a42a883a102b203d41d983b7003503d60a581050c12209200dc029021a006c1dd91b900321be2014c10d00360564014855d0cc203d42f782370056065c27d83f501fa0fac7488103241a0a1c07982d1187103d60ac80f480530564014810d020a167407ac91301fa03d2014c14b005104360ac814b0b7a0ef42cb810500530fcc8bf82370425006e0ac81190052006c4fe810d09ea082208fc535219900a62a888f507d5006e0ac80ab003607bc30486cf0b9600a413141198792060442d410d82b204341df815481ff)))) (q (q (ReplayFast.packedGroup 6 0x16ac030808d04a20264044808502f247d409a80e505ae011487f909f1f72126c0d58033125d01162d58061011a1a040f48fab218200cc24d83af0ea61fcc2e8854f0ea900ee0bc801304a2433c0f490a6800f001400382d305c21c02003c061003a02340058251000a0f8406a808500f603bc0bc8013000e433c096849d008a10f489281f50b8a30dc00040078b56002c128800507c203540448085038a05e416a805b075e1fec3fc884d003e001c0d4803503ea160c3ae90050ba20394073810704fd007e63190970aa20a9c79c80f3014900760058251000a0f84042807b01b60224077817900263bb477d8ee103d23b5416a82d3036a08e402281f5087a000478485a30b8a076a005c00501aa036c005801d1dfa3c3400f8e9e803b094406d80d5000a002c00e83e1010a01ec04c80ef02f2004c01d8e991d42015410c8f3905a63a4c0f18e9480ab3a7474b8179016a0214128806908623a8c02a81e91d2901562e28c3703ea001a01dc17904a2036c06a80050016007405a83e1002600ec77f8edf1dd607a476982d505a63ad409e8eaf0a061be201dc1790112094406d80d5000a002c00e80b5013203bc00980610866007c7728eef0d0a01a410882190b6e03ec8fa82d31d51007e33f847e803b094407783fb002208240b98c8d003e10b440791fb003a015474b8ee508fe3b7a00ecefd1e1a219c74f400b84a200141f080d501b60264077807d00160fec008820902e6323400f801d0076015402081790186015c21984df124a470c0f485c5216d01560208119179605b413a800d164900ee00e825101aa001400583fb041205cc06d8c8d003e0044042807b013203bc020825107c20e84044808502f2030c02b80030ad2465c02a803a80af301c5fc8bc315921cec063405588623e0c0fa800703d2076c2c2403b9ee207d400381e903b63d1200ec00b07f6094406a8005041205cc06d8c8d003e004404c80ef02f2004c00180410186465c01d806b1a5e007201dc17904a2030c8cb806b086e007200fc2510cba19fc342806521da3d548e185a5003d002e00280d5001600ec33f868521da10cc7aa403b8076015c006804100aa0a5a02bc03b04a200141f0804101ba036c02a8f39021e08f202ac09d016d014613a8248807705e405a8251000a0f8406d8089002601f4135821903f2066479c810f02220374249811b047a02740b08b308017094400283e101b60104005826b03f23ce408780dd023608f404e8b1c801709440208179016a00141f0839901de002c342804501362f0a005c04102f202d4128809901de004c035811b00ca166c2f28055206e0684328400584a2035404480ef0016015c02e8051080e03640fc8593001a001413581c9000e08a401d866d0d0a1fac8788f59102612f2028c05702f2002c05a825101aa036c04c808901de004c03b8073043201448fa80fb1d5901de03b8e9d086200147514077886610dc0028f0080e705e405a801300d201ac33680051dcd01ae0208bc3159206bc5fc406980821a140228bc315924d5c9a5405d80ae002c1eb80d501b601a4035805d1de63a6c76e806100ee001477c406b82f2004c8878f5b219a018403b8005222d01a686f91351ece018403b800522810176028805700160f5c12880d5011202140bc80691d9647d4003810701ca3cd415b805d03723d8c7a68f2501ba018c20480771ed608147b6405d80ba0a4415b806a80bb018402e901680d7023401a81a90e9e1d743fd806b21b601cc7cc406b901e1ea401a8685043610a40df84330b1a44da034c05102f202d404c80ef00d201ac07d8fb51f163f4c24e8433008901ae78d813d1e4901a60bc80b5026a0b4c16b80e500d203ec78d4069811a01a486d8fb52136439c0308433006606ac24d8cb902dd01a6046806921563f4c89c81ab00be09142da8033047d01a612580fb1f51015e0bc800b016a0f5c12880d501b60264042801300d244ec8998f6521ba3bd48888061011a01440418fd5006604f480c813505a60b5c07290ad00d606ac122875500ad020e1eb825102f2437406a8f652276002c04480ef23ea406424e8045087a001489f406984a2036c0bc801300d23c0c7768489090e3ac492f8f0a80d305e400580b504a20354034808301f63c72041c1790026094406a80691eba3dd42438f35056e3dea034c089006e021c0bc800b016a094406a8099010a004c046808300d2452488c8091203604f47eb84871e6a0adc8a6409182f2094409a82d305ae039485a914f0356017c2da823e810f09440bc8013043201441758091223d01a6128800b02f20224077801300d2447c04391f5012312247e4408784a2433c807849d008a10f4002912480d3021412880d50016020c046803700f603bc0348087187e381c16a82cf000e016c0d4800500c209440de810301ca1d543bd87f3017e0ebc21e85b322d9021e046803702f202d41288005010e42ec84f8ffb0b0a1274022408780c209442db8113200a408c21e87b2810709441218e07000a091a034c06104a2035404c8089010a05e48fa813505a60b4416b80e5038201a403580570486091c020865680d716dc2d990c080d31d540d590bb00b312247d540578f621fcc0e983af2176126c8604045808201145fc405184a2071437680a0808f0f8c027855110fe25ea022c27b177d) (ReplayFast.packedGroup 6 0x97400580fb002a03bc04c8097015605f43c8883d0012007c00e8a871616210c0088b02803f010400a800b01f6002404b817d0f2220f40778099156e2f64421801117950076020819d002a002c07d80090156036c0a580ef003a04040bc811b0fee08941de89030002009433c8fbe803b0d34077809902f2094438a80130e6e09ac00dcbcf003304e43234015833a0104005814b04a2055c64680ab07320944135815702e6003c1b1850d000a05e400980ef0136359407d820702da1e443ca87f70e3a089441e881d12061a9c0c68497012a05043798e271c62038410e8b24801f026404d80f8800702642658279093205e4001800f23ea03ec7dd400384f2000c002822a800700140bc8f29093209440d392c48003006c000817904a2001400c400181fa0944000800507d10006002800b01fa006c00a817904a20f8c2ca8003015238f40268ecb00c600040d480ed038a007472d86f30b7e1bb47438e890d4a16342d982a90d3a04143fc85e10ab5007612881dd1cc9000e12880fd00060f8a00cc0131cd9000e16b82d104a20b4c2ca825b212e013c00c8551000613fc078802916aa01bc071400398b2000c1d2401b8016007c00e807d02f2094407e83e907c607142ca809900360b4c16882d7059a0284007819902ae096c27c8251007e011a00dc07d04a240140548ecb003500a61188c34803f007c005402382f2004a00fc01d00fa05e4128801f07ca0f8c0118013201d008e0c081790132003c8fa807d04a2079401180751b1a20d4095401f803a01f40bc825103ca007c07580231b1a433c0958201009e3114890402384a207f40a28fb8803f094480281fd201d007603e82510222007400580fd00cd00760bc801d000e044403e825101fa21b200ec0fd04a207cc000811100fa05e41f48ecb0152001a00dc1f30001005607e800b04a2001473c817922920f8c0a08147203603ac7eb400b82f2001e02080c2800b03f40bc801304a2022406d80d5000a0f2c1df80070016027c777912122263d842038037045210b482e881123521dcc8fe85eb011d002e0038005077e0f2c042825101b603bc00a800b00361a5c03282970022008a00dc3bf079600a200ac25101b60354002802d000e0efc1e580151e0a3bdc76c8ea10d0a091400f801b003a1a640408f0e803f3a841288f050d2e3c44131885c803b02140178004802b094404280d5000a00b400383bf0796007c342801d1ed242c4046805f048a00ac00a8409086e450c01791448057001c00283cb077e094406a8f6901de115421b91450053006c036820301b1007600f868504a20354002802d000e0f2c1df802b080e00dc114842d1022203c8d4865923fa151c2c58033006a00740148030803b007479a82b7212500d60c1801d207500ce01b91a923fa151c0038251000a0f2c1df802b01aa02240bc91f5006200a407d8fae80633df42448f1e8053017c94a401f84a20224002802d000e0f2c1df802b02f244f48ad801f204247d42448fdc803f094409e801f1fb90056342840708523da4858880f011a017c1228779017d002e12890f71dca101c870400784a2021406d80d5000a002c0168015077e001c33f83cb005600a401885350066006c86f8fb5027a400448b815703f20374204802f21c500ce1288697006900c676e8ee309123aaa014c25101b60354002800b005a005400383bf0796007401880290d2e00d40218032806b098c84d8f4d10c24392014c25101b60014005802d002a0efc00e8031000e0f2c00d806d04d607e406e80290067078c7664029880e00a2016c2d30079005606d8005077e0054016800b03d23b5c0fa8eb9003a1224754402f808200ba016c1e91da1005600283bf000e00540f490af001607d481991e5003a42cc2458fa88017001c33f8005077e036c0bc8013001600cc016801503d24292019c11f1db500b60f48ece8017001c00283bf010a01ec12880d501b602240bc801300f20b24104815706e613b40fc888f01ba040c04588cf051600fc0fa9055002a3af2003c005077e021403d825101b602240bc8013000e433c776803b00f2172c104815703f207d406e8001005a3242003c00504a2002c01e800b04a200141e583bf0056001c85d8ffb027a007c7d5401d85663cd2003c00b04a200141e583bf00560074003401f9e6a0acc633401d83d2094486e90f5090e3cd415b90fc800f0944003900521ea04f47dc400b800a0efc1e58251011205e48fa82d3000e437487a84891f71001e128824d03d20164856400584a203540bc8013000a0f8400580071ea23ddc7ae81f5003d001e0058251000a0f840bc8013000e448400e801f80020bfc84b401d800a002c128800702f2004c890801d05a6056a00ec0050016094406d80071e0a05e40099121229643dc1f08089030e007437c82d502b5007610d803500c2167c37491670b660ebc3f98773207e023a003c00b04a200141f080d5011202140e281790026001c88f90f503ea07a400090bb0b46318c84b855123ca0a9c16980f3055e02940c240078016094400283e101aa022404281c502f2004c00390e9223207a485a82d303ea007c000400784a200141f0808900c216ac003849904d60ebc0cc8d230ff215ec08d822e800f00740058251000a0f8406a81c5000e00ec0198089010a094400f8c668067)) (q (ReplayFast.packedGroup 5 0x2c004800701de09445da818103420372002c00b001203bc007884f000a21c45814005889600041d383ef0006147c0778251001a0404002801111661e443cb8807100611044d1890a802305e400380c8801f002c00480ef10e22efa005c009000605e400380b501de09440078bc317962f6428f826b06d607e408080fb00164da2007c00701de0944007826b03f2040406e8179000e02d41a88d5d0f36220c3cb8803000603bc39b85f11b3a2f1c30c851f0905003e00380ef176a2efc5e7884f0e6e079c5814009801209ec0bc8007016a008c0018363040d0026004887104a209ac0fc800702f2003c05a400982f2004c00480070686000c05a81a51826045c32340098e4e001c0bc80b504a20024101826b001f03ec05d800b822202b2004c727000e000c0bc80b501f613640bc8007016a000c1b180ef002605b4103800d019d000e0bc8007016a03bc04c8251000600246b2879100820a5c0d28adf00a61c1c1018ad10d722b22004c003013203bc0208ab6800719740778099001e001c04c80ef001203f432e809902f2001c05a82510016004400681a101f2000c39f8a928023026432e80ef001f0694029400b81321974077825110e2080c0294009955e00341ce4007800e0044077809900162acc0bc8a09001204041a8814b04a2004c32380fd0082070c085400b8022001c07780090202002c020800f0e4e063c0b6400f8082002c008800701de00240808351013205e400981c70035002600881790012184406186050c2e003400380ef0132094407e81a1002a2acc5818bcf001e23840888791107a1f1c0588195033606dc099810909e614dc93a81d5004d005607e817900121844061800701de02641288015156e03ec265819502123eec3428fda802b03f40bc80090c22030c08b82510342003438a800701de031c2658b0b069a004c9c3400f82f2002430880c3001a001c077809915662c0c00b8bce800f0054004809902f20944003800d0c22030c0e38203032a02dc0e582f3001e00842f3400f800e0654006800904a2080c00a861102f201fc08480b7001e09d47dc400f800e0054004861101fa05e406182510406071c0ca810900fe072c179800d0c2e00140bd81cd016e0d0c00c8051001d006607e83fb045204647ce400782f2001c0e3814b04a209ac0bc8013068603bc04c8041003205b200ac1c7002a05e4062865d029603bc04c82511aca1e4441e87450e7e014c1358284802b052c006801502f2031404c825100261cfc13580fd038600845948279040d00560bc814b00261cfc0bc80c50996003404c825101fa070c00180fb0fde2a4a004c0fd04a2) (q (ReplayFast.packedGroup 2 0x40688b7d032a01c2000c009000a058c0058179000e02d40018117093203bc1c783ef089600041d388510b5e02c4007803916a6082c13180490c560d7c025400f889600041d3800306d618bc025400b800605e400380b501de2f1c1b5873726ce04040ca8b7e800b0024077800b001e00144388bca801f) (ReplayFast.packedGroup 1 0x82000c0bc8007016a03bc004800502c6000414b8bd906d6210c3cf879312662c1c006822d020100060b180070006001424c800901de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35629 : (runProg 6 (evenMask 217) (s35629,get4 s35629 0) p35629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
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
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h27 h42 h64 h72 h80 h88 h91 h100 h103 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u106 := (R u42 Z2136 42)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35629 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3674,(R Z7333 u88 88),(R u1 Z5 1)⟩,⟨(R u20 Z1008 20),Z4732,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1930,(R Z5830 u103 103),Z1930,Z1930⟩,⟨Z2763,Z6664,Z2763,Z2763⟩⟩,⟨⟨(R u20 Z155 20),Z3878,Z7541,(R u20 Z155 20)⟩,⟨(R u29 Z1260 29),Z5053,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u42 Z2140 42),Z6070,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u64 Z2858 64),Z6856,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z488,Z4314,(R Z7667 u88 88),Z488⟩,⟨(R u124 (R u91 Z1446 91) 124),(R Z5456 u103 103),(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u109 Z2325 109),Z6264,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7005,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4539,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u64 Z1624 64),Z5602,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2525 49),(R Z6486 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3388,Z7156,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,Z7371,(R u65 Z30 65)⟩,⟨Z1111,Z4960,Z1111,Z1111⟩,⟨Z1971,Z5954,Z1971,Z1971⟩,⟨Z2782,Z6742,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z276 72),Z4077,(R Z7571 u88 88),(R u72 Z276 72)⟩,⟨Z1330,Z5234,Z1330,Z1330⟩,⟨Z2203,Z6120,Z2203,Z2203⟩,⟨(R u113 Z2927 113),Z6895,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u91 Z541 91),Z4362,Z7706,(R u91 Z541 91)⟩,⟨(R u93 Z1486 93),(R Z5487 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z6368,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3207 u128 128),Z7054,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4607,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u100 Z1750 100),Z5639,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2557 113),Z6524,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,Z7211,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R Z7501 u88 88),(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),(R Z4983 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1999,Z5994,Z1999,Z1999⟩,⟨Z2810,Z6774,Z2810,Z2810⟩⟩,⟨⟨(R Z324 u8 8),Z4113,Z7610,(R Z324 u8 8)⟩,⟨Z1355,Z5281,Z1355,Z1355⟩,⟨Z2239,Z6156,Z2239,Z2239⟩,⟨(R Z2997 u106 106),Z6950,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z574,Z4407,Z7750,Z574⟩,⟨(R u29 Z1502 29),Z5517,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2476 80),Z6416,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3274 64),Z7093,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z926,(R Z4643 u103 103),Z926,Z926⟩,⟨(R u100 Z1849 100),(R Z5727 u103 103),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2612 113),Z6572,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3540,(R Z7234 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,Z7518,(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),Z5025,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2070,Z6030,Z2070,Z2070⟩,⟨(R u64 Z2842 64),Z6813,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4212,(R Z7646 u88 88),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1406 91),Z5312,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6208,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨(R u124 (R u91 Z3035 91) 124),(R Z6974 u88 88),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z599,Z4463,Z7801,Z599⟩,⟨(R u29 Z1555 29),(R Z5561 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),(R Z6454 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3333,Z7122,Z3333,Z3333⟩⟩,⟨⟨(R u20 Z992 20),Z4696,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u100 Z1865 100),(R Z5795 u103 103),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2681,Z6616,Z2681,Z2681⟩,⟨Z3615,Z7272,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R Z7338 u88 88),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z4926,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,(R Z5837 u103 103),Z1940,Z1940⟩,⟨Z2770,Z6676,Z2770,Z2770⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3882,Z7546,(R u100 (R u72 Z180 72) 100)⟩,⟨(R u93 Z1287 93),Z5213,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u42 Z2151 42),Z6078,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2869,Z6861,Z2869,Z2869⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4328,(R Z7673 u88 88),(R (R Z508 u78 78) u106 106)⟩,⟨(R u124 Z1458 124),Z5462,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2358 109),Z6274,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7012,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4548,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5607,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z6498,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3427,Z7177,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3729,Z7378,Z35⟩,⟨Z1118,Z4965,Z1118,Z1118⟩,⟨Z1975,Z5964,Z1975,Z1975⟩,⟨Z2786,(R Z6752 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z286 72),Z4087,Z7582,(R u72 Z286 72)⟩,⟨Z1336,Z5243,Z1336,Z1336⟩,⟨Z2210,Z6128,Z2210,Z2210⟩,⟨(R u42 Z2952 42),Z6904,(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R u91 Z548 91),Z4368,Z7713,(R u91 Z548 91)⟩,⟨(R u93 Z1490 93),Z5498,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),Z6378,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3216 64),Z7061,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4616,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1786 u36 36),Z5645,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2577 49),Z6538,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3488,Z7217,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R Z7505 u88 88),(R u65 Z68 65)⟩,⟨Z1158,Z4989,Z1158,Z1158⟩,⟨Z2032,Z6002,Z2032,Z2032⟩,⟨Z2820,Z6795,Z2820,Z2820⟩⟩,⟨⟨(R u72 Z334 72),Z4118,Z7621,(R u72 Z334 72)⟩,⟨Z1359,(R Z5288 u103 103),Z1359,Z1359⟩,⟨(R u42 Z2243 42),Z6184,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R Z3022 u27 27) u60 60),Z6956,(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩,⟨⟨Z581,Z4427,Z7769,Z581⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5534 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2491 49),Z6424,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3284 64),Z7101,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4675,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1853 100),Z5738,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2616 113),Z6584,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3547,Z7240,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3852,Z7524,(R u65 Z116 65)⟩,⟨(R u20 Z1202 20),(R Z5031 u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u100 (R u72 Z2074 72) 100),Z6038,(R u100 (R u72 Z2074 72) 100),(R u100 (R u72 Z2074 72) 100)⟩,⟨Z2846,(R Z6823 u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z415 1),Z4231,(R Z7652 u88 88),(R u1 Z415 1)⟩,⟨(R u91 Z1410 91),Z5426,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2313 109),Z6214,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3082 124),Z6982,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z605,Z4468,Z7808,Z605⟩,⟨(R u29 Z1568 29),Z5572,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),(R Z6462 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3351,Z7131,Z3351,Z3351⟩⟩,⟨⟨(R u20 Z996 20),Z4706,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u100 Z1869 100),Z5806,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2719 113),Z6630,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3633,Z7307,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,Z7346,(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),Z4933,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1948 u46 46),Z5858,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2774,Z6684,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z221 65),(R Z3942 u103 103),Z7553,(R u65 Z221 65)⟩,⟨Z1307,Z5220,Z1307,Z1307⟩,⟨(R (R u42 Z2158 42) u46 46),Z6086,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6876,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z512,(R Z4338 u103 103),Z7689,Z512⟩,⟨(R u29 Z1473 29),Z5476,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2384 45),(R Z6354 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7023,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4590 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5623,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z6506,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3451,Z7202,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,Z7490,(R u1 Z39 1)⟩,⟨Z1127,(R Z4971 u103 103),Z1127,Z1127⟩,⟨Z1983,Z5978,Z1983,Z1983⟩,⟨Z2796,Z6759,Z2796,Z2796⟩⟩,⟨⟨Z300,(R Z4092 u103 103),Z7591,Z300⟩,⟨Z1345,(R Z5260 u103 103),Z1345,Z1345⟩,⟨Z2223,Z6136,Z2223,Z2223⟩,⟨(R Z2968 u60 60),Z6909,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u91 Z557 91),Z4380,Z7725,(R u91 Z557 91)⟩,⟨(R u93 Z1494 93),Z5504,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z6394,Z2435,Z2435⟩,⟨(R Z3260 u128 128),Z7084,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4626 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1791,Z5652,Z1791,Z1791⟩,⟨(R u49 Z2587 49),Z6548,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3500,Z7224,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z87,Z3811,(R Z7509 u88 88),Z87⟩,⟨Z1172,Z5006,Z1172,Z1172⟩,⟨(R (R Z2052 u8 8) u36 36),Z6010,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R Z2834 u103 103),Z6800,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u72 Z380 72),Z4195,(R Z7636 u88 88),(R u72 Z380 72)⟩,⟨(R u91 Z1392 91),Z5299,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2267 u36 36) u60 60),Z6194,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R u124 Z3026 124),Z6961,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4440 u103 103),Z7776,(R Z588 u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5540,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2496 49),Z6432,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3318,(R Z7110 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u20 Z943 20),Z4686,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u100 Z1857 100),Z5743,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6592,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,⟨Z3566,Z7246,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3857,Z7531,(R u65 Z126 65)⟩,⟨(R u20 Z1208 20),Z5042,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z6054 u88 88),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2850,Z6833,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z447 65),Z4240,(R Z7656 u88 88),(R u65 Z447 65)⟩,⟨(R u20 Z1424 20),Z5434,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2317 109),Z6224,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3092 124),Z6987,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z615,(R Z4524 u103 103),Z7821,Z615⟩,⟨(R u93 Z1583 93),Z5577,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),(R Z6470 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3359,Z7139,Z3359,Z3359⟩⟩,⟨⟨(R u20 Z1000 20),Z4715,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u45 Z1886 45),Z5812,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2748,Z6640,Z2748,Z2748⟩,⟨Z3642,Z7311,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,Z7354,(R u65 Z26 65)⟩,⟨Z1105,Z4953,Z1105,Z1105⟩,⟨Z1962,Z5865,Z1962,Z1962⟩,⟨Z2778,Z6704,Z2778,Z2778⟩⟩,⟨⟨(R u14 Z255 14),Z4063,(R Z7567 u88 88),(R u14 Z255 14)⟩,⟨Z1321,(R Z5227 u103 103),Z1321,Z1321⟩,⟨Z2189,Z6102,Z2189,Z2189⟩,⟨(R (R Z2892 u88 88) u128 128),Z6890,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z521,Z4350,Z7697,Z521⟩,⟨(R u29 Z1481 29),(R Z5482 u103 103),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2394 45),Z6362,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3183 u46 46),Z7042,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u80 Z809 80),Z4602,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1712,(R Z5628 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6514,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3456,Z7206,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z7494,(R u1 Z44 1)⟩,⟨(R Z1142 u88 88),Z4977,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1990,Z5986,Z1990,Z1990⟩,⟨Z2804,Z6768,Z2804,Z2804⟩⟩,⟨⟨Z320,Z4103,Z7599,Z320⟩,⟨Z1350,Z5266,Z1350,Z1350⟩,⟨Z2235,Z6148,Z2235,Z2235⟩,⟨(R u124 Z2983 124),Z6946,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z567,Z4398,Z7739,Z567⟩,⟨(R u93 Z1498 93),Z5512,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6408,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R u64 Z3267 64),Z7088,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z883,(R Z4632 u103 103),Z883,Z883⟩,⟨(R Z1817 u103 103),Z5721,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z6556,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3528,(R Z7230 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,Z7514,(R u1 Z91 1)⟩,⟨Z1190,Z5011,Z1190,Z1190⟩,⟨(R (R Z2056 u8 8) u36 36),Z6018,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R Z2838 u103 103),Z6807,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4202,(R Z7640 u88 88),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1400 91),Z5305,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u100 Z2277 100),Z6202,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u124 Z3031 124),Z6965,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z595,Z4452,Z7789,Z595⟩,⟨(R u93 Z1531 93),Z5554,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2503 49),Z6440,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3325,(R Z7114 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z981,Z4691,Z981,Z981⟩,⟨(R u100 Z1861 100),Z5749,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u124 Z2665 124),Z6610,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3591,Z7258,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,Z7535,(R u65 Z130 65)⟩,⟨Z1216,Z5047,Z1216,Z1216⟩,⟨(R u109 Z2122 109),Z6062,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2854 64),Z6848,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u14 Z471 14),Z4250,(R Z7662 u88 88),(R u14 Z471 14)⟩,⟨(R (R Z1436 u27 27) u60 60),Z5439,(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨(R u109 Z2321 109),Z6250,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6997,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u14 Z688 14),Z4534,Z7844,(R u14 Z688 14)⟩,⟨(R u93 Z1593 93),Z5583,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R Z6478 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3382,Z7148,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z1004 20),Z4719,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1920 u103 103),(R Z5824 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,Z6656,Z2754,Z2754⟩,⟨Z3649,Z7318,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,(R Z7334 u88 88),(R u1 Z6 1)⟩,⟨(R u20 Z1009 20),Z4922,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1931,(R Z5831 u103 103),Z1931,Z1931⟩,⟨Z2764,Z6666,Z2764,Z2764⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3879,Z7542,(R (R Z163 u8 8) u36 36)⟩,⟨(R u29 Z1261 29),Z5056,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u42 Z2144 42),Z6072,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2859,Z6857,Z2859,Z2859⟩⟩,⟨⟨Z499,Z4316,(R Z7668 u88 88),Z499⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5458,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u109 Z2326 109),Z6268,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7009,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4540,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R Z1627 u16 16),Z5603,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2526 49),(R Z6488 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3390,Z7159,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,Z7373,(R u65 Z31 65)⟩,⟨Z1114,Z4961,Z1114,Z1114⟩,⟨Z1972,Z5956,Z1972,Z1972⟩,⟨Z2783,Z6743,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z277 72),Z4078,(R Z7572 u88 88),(R u72 Z277 72)⟩,⟨Z1332,Z5236,Z1332,Z1332⟩,⟨Z2204,(R Z6122 u88 88),Z2204,Z2204⟩,⟨(R u113 Z2928 113),Z6897,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z542,Z4364,Z7707,Z542⟩,⟨(R u93 Z1487 93),Z5494,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),Z6370,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3208 u128 128),Z7057,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z822 80),Z4608,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u100 Z1751 100),Z5641,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2558 113),Z6528,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3464,Z7212,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R Z7502 u88 88),(R u65 Z65 65)⟩,⟨Z1148,Z4985,Z1148,Z1148⟩,⟨Z2001,Z5996,Z2001,Z2001⟩,⟨Z2815,Z6777,Z2815,Z2815⟩⟩,⟨⟨(R Z325 u8 8),Z4114,Z7612,(R Z325 u8 8)⟩,⟨Z1356,Z5283,Z1356,Z1356⟩,⟨Z2240,Z6160,Z2240,Z2240⟩,⟨Z2999,Z6951,Z2999,Z2999⟩⟩,⟨⟨Z575,Z4415,Z7754,Z575⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5519,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u80 Z2479 80),Z6418,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u64 Z3278 64),(R Z7095 u88 88),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z927,(R Z4644 u103 103),Z927,Z927⟩,⟨(R u100 Z1850 100),(R Z5728 u103 103),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2613 113),Z6578,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3542,(R Z7235 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3843,Z7520,(R u1 Z103 1)⟩,⟨(R Z1197 u88 88),Z5027,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u72 Z2071 72),Z6032,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2843,(R Z6818 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4219,(R Z7647 u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u91 Z1407 91),Z5420,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u45 Z2302 45),Z6210,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u91 Z3044 91),(R Z6975 u88 88),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨(R u80 Z602 80),Z4464,Z7803,(R u80 Z602 80)⟩,⟨(R u29 Z1556 29),(R Z5562 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),(R Z6456 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3335,Z7128,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z993 20),Z4702,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u100 Z1866 100),Z5802,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u49 Z2682 49),Z6618,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3619,Z7273,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R Z7341 u88 88),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z4928,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,Z5853,Z1943,Z1943⟩,⟨Z2771,Z6678,Z2771,Z2771⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z3885,Z7547,(R u100 (R u72 Z185 72) 100)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5216,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u42 Z2152 42),Z6080,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z2872,Z6863,Z2872,Z2872⟩⟩,⟨⟨(R Z509 u106 106),Z4333,(R Z7674 u88 88),(R Z509 u106 106)⟩,⟨(R u29 Z1468 29),Z5463,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),Z6280,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7013,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4550,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5619,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z6500,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3430,Z7178,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,Z7386,(R u1 Z36 1)⟩,⟨Z1119,Z4966,Z1119,Z1119⟩,⟨Z1976,Z5966,Z1976,Z1976⟩,⟨Z2787,Z6753,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z289 72),Z4088,Z7588,(R u72 Z289 72)⟩,⟨Z1341,Z5245,Z1341,Z1341⟩,⟨Z2211,Z6130,Z2211,Z2211⟩,⟨(R u42 Z2963 42),(R Z6905 u88 88),(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨(R u91 Z550 91),Z4371,Z7714,(R u91 Z550 91)⟩,⟨(R u93 Z1491 93),Z5499,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z6382,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3237,Z7066,Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4618,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1787 u36 36),Z5646,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2578 49),Z6540,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3495,Z7219,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3797,(R Z7506 u88 88),(R u65 Z69 65)⟩,⟨Z1167,Z4990,Z1167,Z1167⟩,⟨Z2033,Z6004,Z2033,Z2033⟩,⟨Z2822,Z6797,Z2822,Z2822⟩⟩,⟨⟨Z340,Z4119,Z7625,Z340⟩,⟨(R u91 Z1388 91),(R Z5290 u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u42 Z2246 42),(R Z6186 u88 88),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R Z3023 u27 27) u60 60),Z6957,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z585,Z4428,Z7770,Z585⟩,⟨(R u29 Z1507 29),Z5536,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2492 49),Z6426,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 (R Z3286 u60 60) 64),Z7103,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨(R Z933 u84 84),Z4676,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1854 100),Z5739,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2617 113),Z6586,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3550,Z7241,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,Z7525,(R u65 Z117 65)⟩,⟨Z1203,(R Z5032 u103 103),Z1203,Z1203⟩,⟨(R u100 (R u72 Z2075 72) 100),Z6046,(R u100 (R u72 Z2075 72) 100),(R u100 (R u72 Z2075 72) 100)⟩,⟨Z2847,(R Z6824 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z434 65),Z4235,(R Z7653 u88 88),(R u65 Z434 65)⟩,⟨(R u91 Z1411 91),Z5427,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2314 109),Z6216,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3086 124),Z6983,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z607,Z4517,Z7810,Z607⟩,⟨(R u29 Z1569 29),Z5573,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),(R Z6464 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3352,Z7132,Z3352,Z3352⟩⟩,⟨⟨(R u20 Z997 20),Z4707,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u100 Z1870 100),Z5807,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2720 113),Z6632,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3635,(R Z7308 u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,Z7347,(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),Z4935,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1949 u46 46),Z5859,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2775,Z6690,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z232 65),Z3958,Z7554,(R u65 Z232 65)⟩,⟨Z1309,Z5221,Z1309,Z1309⟩,⟨(R (R u42 Z2159 42) u46 46),Z6088,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R Z2889 u88 88),Z6887,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z513,(R Z4340 u103 103),Z7691,Z513⟩,⟨(R u29 Z1474 29),Z5477,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),(R Z6356 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7029,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4591 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5624,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z6508,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,(R Z7203 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,Z7491,(R u1 Z40 1)⟩,⟨Z1128,Z4973,Z1128,Z1128⟩,⟨Z1984,Z5980,Z1984,Z1984⟩,⟨Z2797,Z6760,Z2797,Z2797⟩⟩,⟨⟨Z314,Z4097,Z7594,Z314⟩,⟨Z1347,Z5262,Z1347,Z1347⟩,⟨Z2224,Z6138,Z2224,Z2224⟩,⟨(R u124 Z2973 124),Z6918,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u91 Z558 91),Z4386,Z7733,(R u91 Z558 91)⟩,⟨(R u93 Z1495 93),Z5505,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u64 Z2441 64),(R Z6402 u88 88),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R Z3261 u128 128),Z7085,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4627 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1799 100),(R Z5717 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2589 49),Z6550,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3501,(R Z7227 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3813,(R Z7510 u88 88),Z88⟩,⟨Z1174,Z5007,Z1174,Z1174⟩,⟨(R (R Z2053 u8 8) u36 36),Z6012,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2835,Z6801,Z2835,Z2835⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4196,(R Z7637 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1394 91),Z5301,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u100 Z2273 100),Z6198,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u124 Z3028 124),Z6962,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4446,Z7777,(R Z590 u16 16)⟩,⟨(R u93 Z1527 93),Z5541,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2498 49),Z6434,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3319,(R Z7111 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z962 u27 27),Z4687,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u100 Z1858 100),Z5745,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u124 Z2659 124),Z6604,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3569,Z7248,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,Z7532,(R u65 Z127 65)⟩,⟨Z1210,Z5043,Z1210,Z1210⟩,⟨(R u45 (R u42 Z2089 42) 45),(R Z6056 u88 88),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨(R u64 Z2851 64),Z6834,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z455,Z4246,(R Z7658 u88 88),Z455⟩,⟨Z1425,(R Z5435 u103 103),Z1425,Z1425⟩,⟨(R u109 Z2318 109),Z6228,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3093 124),Z6992,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4530,Z7825,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5579,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2517 113),(R Z6472 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3373,Z7143,Z3373,Z3373⟩⟩,⟨⟨(R u20 Z1001 20),Z4716,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u109 Z1905 109),Z5813,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,Z6644,Z2749,Z2749⟩,⟨Z3644,Z7312,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,Z7362,(R u65 Z27 65)⟩,⟨Z1107,Z4955,Z1107,Z1107⟩,⟨Z1963,Z5868,Z1963,Z1963⟩,⟨Z2779,Z6726,Z2779,Z2779⟩⟩,⟨⟨(R u14 Z264 14),Z4070,(R Z7568 u88 88),(R u14 Z264 14)⟩,⟨Z1322,Z5230,Z1322,Z1322⟩,⟨Z2197,Z6114,Z2197,Z2197⟩,⟨Z2893,Z6891,Z2893,Z2893⟩⟩,⟨⟨Z534,Z4351,Z7698,Z534⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5483 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2395 45),Z6364,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3201,Z7043,Z3201,Z3201⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4603,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u42 Z1729 42),(R Z5630 u103 103),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2554 113),Z6516,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3458,Z7207,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z7495,(R u1 Z45 1)⟩,⟨(R Z1143 u88 88),Z4978,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1995,Z5988,Z1995,Z1995⟩,⟨Z2805,Z6770,Z2805,Z2805⟩⟩,⟨⟨(R Z321 u8 8),Z4104,Z7605,(R Z321 u8 8)⟩,⟨Z1352,Z5267,Z1352,Z1352⟩,⟨Z2236,Z6150,Z2236,Z2236⟩,⟨(R u124 Z2985 124),(R Z6947 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z568,Z4401,Z7741,Z568⟩,⟨(R u93 Z1499 93),(R Z5513 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2468 80),Z6410,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 Z3268 64),Z7089,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u20 Z894 20),(R Z4633 u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u100 Z1846 100),Z5723,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2603 113),Z6560,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3531,(R Z7231 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3821,Z7515,(R u1 Z92 1)⟩,⟨Z1192,(R Z5021 u103 103),Z1192,Z1192⟩,⟨(R u100 Z2067 100),Z6020,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2839 u103 103),Z6810,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4203,(R Z7643 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1401 91),Z5306,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u124 Z2278 124),Z6203,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u91 Z3032 91) 124),(R Z6971 u88 88),(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨(R u80 Z596 80),Z4455,Z7797,(R u80 Z596 80)⟩,⟨(R u93 Z1533 93),Z5555,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),Z6444,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3326,Z7118,Z3326,Z3326⟩⟩,⟨⟨(R Z985 u84 84),Z4692,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1862 100),Z5752,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u100 Z2666 100),Z6611,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3594,Z7265,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z139,Z3874,Z7537,Z139⟩,⟨(R u20 Z1219 20),Z5049,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z2128 109),Z6064,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2855 64),Z6849,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),Z4251,(R Z7663 u88 88),(R u42 (R u14 Z472 14) 42)⟩,⟨(R u91 Z1440 91),Z5441,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2322 109),Z6254,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7001,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4535,Z7846,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1594 93),Z5586,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,(R Z6480 u88 88),Z2522,Z2522⟩,⟨Z3384,Z7149,Z3384,Z3384⟩⟩,⟨⟨(R u20 Z1005 20),Z4720,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1924,(R Z5826 u103 103),Z1924,Z1924⟩,⟨Z2755,Z6658,Z2755,Z2755⟩,⟨Z3651,Z7324,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3679,(R Z7335 u88 88),(R u1 Z8 1)⟩,⟨(R u20 Z1011 20),Z4923,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1936,(R Z5833 u103 103),Z1936,Z1936⟩,⟨Z2768,Z6668,Z2768,Z2768⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3880,Z7543,(R u100 (R u72 Z174 72) 100)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5208,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u42 Z2145 42),Z6074,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u64 Z2860 64),Z6858,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4319,(R Z7669 u88 88),(R Z506 u78 78)⟩,⟨(R u124 Z1452 124),Z5459,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2328 109),Z6270,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7010,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z724,Z4546,Z724,Z724⟩,⟨(R u80 Z1644 80),Z5604,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2527 49),Z6494,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3422,Z7165,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7375,(R u65 Z32 65)⟩,⟨Z1116,Z4962,Z1116,Z1116⟩,⟨Z1973,Z5958,Z1973,Z1973⟩,⟨Z2784,Z6748,Z2784,Z2784⟩⟩,⟨⟨Z283,Z4079,Z7578,Z283⟩,⟨Z1333,Z5241,Z1333,Z1333⟩,⟨Z2205,(R Z6124 u88 88),Z2205,Z2205⟩,⟨Z2942,Z6901,Z2942,Z2942⟩⟩,⟨⟨(R u91 Z546 91),Z4366,Z7708,(R u91 Z546 91)⟩,⟨(R u93 Z1488 93),Z5495,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),Z6372,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3209,Z7058,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4614,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1763 u106 106),Z5642,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2575,Z6534,Z2575,Z2575⟩,⟨Z3465,Z7213,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R Z7503 u88 88),(R u65 Z66 65)⟩,⟨Z1154,Z4986,Z1154,Z1154⟩,⟨Z2003,Z5998,Z2003,Z2003⟩,⟨Z2817,Z6793,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z329 72),Z4115,Z7613,(R u72 Z329 72)⟩,⟨Z1357,Z5284,Z1357,Z1357⟩,⟨Z2241,Z6178,Z2241,Z2241⟩,⟨Z3011,Z6952,Z3011,Z3011⟩⟩,⟨⟨Z579,Z4418,Z7755,Z579⟩,⟨(R u29 Z1504 29),Z5520,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2482 u128 128),Z6420,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u64 Z3279 64),Z7098,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4647 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1851 100),(R Z5730 u103 103),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2614 113),Z6580,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3543,(R Z7236 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,Z7522,(R u1 Z104 1)⟩,⟨(R Z1198 u88 88),Z5028,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u72 Z2072 72),Z6034,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2844,(R Z6821 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z406,(R Z4223 u103 103),(R Z7648 u88 88),Z406⟩,⟨(R u91 Z1408 91),Z5422,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 Z2306 45),Z6211,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3080 124),(R Z6976 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 Z603 80),Z4466,Z7804,(R u80 Z603 80)⟩,⟨(R u29 Z1557 29),(R Z5564 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2510 113),(R Z6458 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3337,Z7129,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z994 20),Z4703,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u100 Z1867 100),Z5803,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2708 113),Z6620,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3620,Z7274,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,Z7344,(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z4931,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1945 u46 46),Z5855,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2772,Z6680,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z195 1),Z3888,Z7550,(R u1 Z195 1)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5217,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u42 Z2156 42),Z6082,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2878,Z6864,Z2878,Z2878⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4334,(R Z7680 u88 88),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1470 29),(R Z5473 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,Z6284,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7016,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4551,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5620,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z6502,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3433,Z7180,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,Z7390,(R u1 Z37 1)⟩,⟨Z1120,Z4968,Z1120,Z1120⟩,⟨Z1978,Z5974,Z1978,Z1978⟩,⟨Z2789,Z6756,Z2789,Z2789⟩⟩,⟨⟨Z292,(R Z4090 u103 103),Z7589,Z292⟩,⟨Z1343,Z5246,Z1343,Z1343⟩,⟨Z2212,Z6132,Z2212,Z2212⟩,⟨(R u42 Z2965 42),Z6906,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u91 Z554 91),Z4378,Z7716,(R u91 Z554 91)⟩,⟨(R u93 Z1492 93),Z5501,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2424 109),Z6386,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3258 u128 128),Z7082,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4619,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1788 u36 36),Z5648,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2579 49),Z6544,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3496,Z7220,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R Z7507 u88 88),(R u65 Z70 65)⟩,⟨Z1169,Z5003,Z1169,Z1169⟩,⟨Z2038,Z6006,Z2038,Z2038⟩,⟨Z2828,Z6798,Z2828,Z2828⟩⟩,⟨⟨Z343,Z4120,(R Z7633 u88 88),Z343⟩,⟨(R u91 Z1389 91),(R Z5291 u103 103),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2249,(R Z6188 u88 88),Z2249,Z2249⟩,⟨(R (R Z3024 u27 27) u60 60),(R Z6959 u88 88),(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4435,Z7773,(R Z586 u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5537,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2493 49),Z6428,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 (R Z3290 u60 60) 64),(R Z7108 u88 88),(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨Z934,Z4679,Z934,Z934⟩,⟨(R u100 Z1855 100),Z5741,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2626,Z6588,Z2626,Z2626⟩,⟨Z3551,Z7243,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3855,Z7527,(R u65 Z118 65)⟩,⟨Z1205,(R Z5034 u103 103),Z1205,Z1205⟩,⟨(R u72 Z2076 72),Z6050,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u64 Z2848 64),Z6831,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4236,(R Z7654 u88 88),(R u65 Z440 65)⟩,⟨(R u91 Z1412 91),Z5430,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2315 109),Z6218,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3087 124),Z6984,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 Z608 80),Z4520,Z7813,(R u80 Z608 80)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5575,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2514 113),(R Z6466 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3353,Z7133,Z3353,Z3353⟩⟩,⟨⟨(R u20 Z998 20),Z4708,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1871,Z5809,Z1871,Z1871⟩,⟨Z2731,Z6634,Z2731,Z2731⟩,⟨Z3639,Z7309,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3692,Z7351,(R u65 Z24 65)⟩,⟨Z1091,Z4936,Z1091,Z1091⟩,⟨Z1956,Z5862,Z1956,Z1956⟩,⟨Z2776,Z6692,Z2776,Z2776⟩⟩,⟨⟨Z244,Z4054,Z7555,Z244⟩,⟨Z1310,Z5222,Z1310,Z1310⟩,⟨(R (R u42 Z2161 42) u46 46),Z6090,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6888,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z516,Z4347,Z7692,Z516⟩,⟨(R u29 Z1476 29),Z5479,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),Z6358,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3158,Z7039,Z3158,Z3158⟩⟩,⟨⟨Z776,(R Z4592 u103 103),Z776,Z776⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5626 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6510,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3454,Z7204,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,Z7492,(R u1 Z41 1)⟩,⟨Z1139,Z4974,Z1139,Z1139⟩,⟨Z1986,(R Z5982 u88 88),Z1986,Z1986⟩,⟨Z2801,Z6765,Z2801,Z2801⟩⟩,⟨⟨Z315,Z4098,Z7597,Z315⟩,⟨Z1348,Z5263,Z1348,Z1348⟩,⟨Z2230,Z6140,Z2230,Z2230⟩,⟨(R u124 Z2976 124),Z6923,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z560,Z4388,Z7734,Z560⟩,⟨(R u93 Z1496 93),Z5508,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u64 Z2443 64),(R Z6404 u88 88),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3263,Z7086,Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4628 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1800 100),Z5719,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2590 49),Z6552,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3506,(R Z7228 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3816,Z7512,(R u1 Z89 1)⟩,⟨Z1186,Z5008,Z1186,Z1186⟩,⟨(R Z2054 u8 8),Z6014,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R Z2836 u103 103),Z6804,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4197,(R Z7638 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1395 91),Z5302,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u124 Z2274 124),Z6199,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R u91 Z3029 91) 124),Z6963,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4447,Z7778,(R Z591 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5551 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2499 49),Z6436,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3320,(R Z7112 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u91 Z979 91),Z4688,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u100 Z1859 100),Z5746,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u100 Z2660 100),Z6606,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3585,Z7249,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,Z7533,(R u65 Z128 65)⟩,⟨(R u20 Z1212 20),Z5045,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 (R u42 Z2090 42) 45),Z6058,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z2852,Z6835,Z2852,Z2852⟩⟩,⟨⟨Z459,Z4247,(R Z7660 u88 88),Z459⟩,⟨(R u20 Z1427 20),Z5437,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2319 109),Z6238,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3094 124),Z6993,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4531,Z7833,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5580,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2518 113),(R Z6474 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3375,Z7145,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z1002 20),Z4717,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u109 Z1906 109),Z5816,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,Z6648,Z2750,Z2750⟩,⟨Z3645,Z7313,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,Z7364,(R u65 Z28 65)⟩,⟨Z1108,Z4957,Z1108,Z1108⟩,⟨Z1967,Z5871,Z1967,Z1967⟩,⟨Z2780,Z6734,Z2780,Z2780⟩⟩,⟨⟨(R u14 Z267 14),Z4071,(R Z7569 u88 88),(R u14 Z267 14)⟩,⟨Z1323,Z5231,Z1323,Z1323⟩,⟨Z2198,Z6116,Z2198,Z2198⟩,⟨(R u49 Z2895 49),Z6892,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z536 u27 27),Z4354,Z7703,(R Z536 u27 27)⟩,⟨(R u93 Z1484 93),(R Z5484 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),Z6366,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3205 u128 128),Z7045,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4604,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u42 Z1730 42),(R Z5631 u103 103),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2555 113),Z6518,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3460,Z7208,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z7496,(R u65 Z62 65)⟩,⟨(R Z1144 u88 88),Z4980,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1996,Z5990,Z1996,Z1996⟩,⟨Z2807,Z6771,Z2807,Z2807⟩⟩,⟨⟨(R Z322 u8 8),Z4107,Z7606,(R Z322 u8 8)⟩,⟨Z1353,Z5279,Z1353,Z1353⟩,⟨Z2237,Z6152,Z2237,Z2237⟩,⟨(R u124 Z2987 124),Z6948,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z569,Z4403,Z7742,Z569⟩,⟨Z1500,Z5515,Z1500,Z1500⟩,⟨(R u80 Z2470 80),Z6412,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3272 64),Z7091,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z900,(R Z4635 u103 103),Z900,Z900⟩,⟨(R u100 Z1847 100),Z5724,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2604 113),Z6564,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3536,(R Z7232 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,Z7516,(R u1 Z99 1)⟩,⟨Z1193,Z5023,Z1193,Z1193⟩,⟨(R u100 Z2068 100),Z6022,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2840,Z6811,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z392 72),Z4210,(R Z7644 u88 88),(R u72 Z392 72)⟩,⟨(R u91 Z1402 91),Z5308,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6204,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u124 Z3033 124),(R Z6972 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 Z597 80),Z4456,Z7798,(R u80 Z597 80)⟩,⟨(R u93 Z1535 93),Z5558,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),(R Z6450 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3327,Z7120,Z3327,Z3327⟩⟩,⟨⟨(R u20 Z990 20),Z4694,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u100 Z1863 100),(R Z5791 u103 103),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6612,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩,⟨Z3613,Z7266,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z7539,Z141⟩,⟨(R Z1225 u8 8),Z5050,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2133 u106 106),Z6066,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2856,Z6850,Z2856,Z2856⟩⟩,⟨⟨(R u42 Z475 42),Z4252,(R Z7664 u88 88),(R u42 Z475 42)⟩,⟨(R u91 Z1442 91),Z5442,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2323 109),Z6256,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7002,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4536,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1595 93),Z5599,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2523 49),(R Z6482 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3385,Z7152,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z1006 20),Z4730,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1925,(R Z5827 u103 103),Z1925,Z1925⟩,⟨Z2757,Z6660,Z2757,Z2757⟩,⟨Z3671,Z7326,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R Z7336 u88 88),(R u1 Z12 1)⟩,⟨Z1042,Z4924,Z1042,Z1042⟩,⟨Z1937,(R Z5834 u103 103),Z1937,Z1937⟩,⟨Z2769,Z6674,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z178 72),Z3881,Z7544,(R u72 Z178 72)⟩,⟨(R u93 Z1286 93),Z5211,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u42 Z2150 42),Z6076,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2867,Z6860,Z2867,Z2867⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4326,(R Z7671 u88 88),(R (R Z507 u78 78) u106 106)⟩,⟨(R u124 Z1455 124),Z5460,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2357 109),Z6272,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7011,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z741,Z4547,Z741,Z741⟩,⟨(R (R Z1654 u88 88) u128 128),Z5606,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2528 49),Z6496,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3425,(R Z7176 u88 88),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,Z7377,(R u65 Z34 65)⟩,⟨Z1117,Z4964,Z1117,Z1117⟩,⟨Z1974,Z5962,Z1974,Z1974⟩,⟨Z2785,Z6750,Z2785,Z2785⟩⟩,⟨⟨(R u72 Z285 72),Z4080,Z7580,(R u72 Z285 72)⟩,⟨Z1335,Z5242,Z1335,Z1335⟩,⟨Z2209,Z6126,Z2209,Z2209⟩,⟨Z2946,Z6903,Z2946,Z2946⟩⟩,⟨⟨Z547,Z4367,Z7712,Z547⟩,⟨(R u93 Z1489 93),Z5497,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z6374,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3211,Z7059,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4615,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1765,Z5643,Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6536,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3467,(R Z7215 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R Z7504 u88 88),(R u65 Z67 65)⟩,⟨Z1155,Z4987,Z1155,Z1155⟩,⟨Z2030,Z6000,Z2030,Z2030⟩,⟨Z2818,(R Z6794 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z332 72),Z4116,Z7614,(R u72 Z332 72)⟩,⟨Z1358,(R Z5287 u103 103),Z1358,Z1358⟩,⟨Z2242,Z6182,Z2242,Z2242⟩,⟨(R Z3020 u60 60),Z6953,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z580,Z4426,Z7761,Z580⟩,⟨(R u29 Z1505 29),Z5533,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),Z6422,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3280 64),Z7099,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4648 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1852 100),(R Z5731 u103 103),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2615 113),Z6582,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3546,Z7239,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3850,Z7523,(R u65 Z115 65)⟩,⟨(R Z1199 u88 88),(R Z5030 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u100 Z2073 100),Z6036,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u64 Z2845 64),(R Z6822 u88 88),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4230,(R Z7650 u88 88),(R u1 Z408 1)⟩,⟨(R u91 Z1409 91),(R Z5423 u103 103),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6212,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R u124 Z3081 124),(R Z6978 u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u80 Z604 80),Z4467,Z7806,(R u80 Z604 80)⟩,⟨(R u29 Z1567 29),(R Z5565 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R Z6460 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,Z7130,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z995 20),Z4704,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u100 Z1868 100),Z5805,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2714 113),Z6624,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3632,Z7285,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,Z7345,(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),Z4932,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1946 u46 46),Z5856,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2773,Z6682,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z201 1),Z3890,Z7552,(R u1 Z201 1)⟩,⟨(R u93 Z1299 93),Z5218,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u42 Z2157 42) u46 46),Z6084,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R Z2887 u128 128),Z6865,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4336,Z7688,(R (R Z511 u78 78) u106 106)⟩,⟨(R u29 Z1472 29),Z5475,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2383 45),Z6350,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7022,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4552,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5621,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z6504,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3434,Z7181,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R Z7489 u88 88),(R u1 Z38 1)⟩,⟨Z1121,Z4970,Z1121,Z1121⟩,⟨Z1981,Z5976,Z1981,Z1981⟩,⟨Z2795,Z6757,Z2795,Z2795⟩⟩,⟨⟨(R Z298 u78 78),(R Z4091 u103 103),Z7590,(R Z298 u78 78)⟩,⟨Z1344,Z5259,Z1344,Z1344⟩,⟨Z2215,Z6134,Z2215,Z2215⟩,⟨(R u42 Z2966 42),Z6908,(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨(R u91 Z555 91),Z4379,Z7718,(R u91 Z555 91)⟩,⟨(R u93 Z1493 93),Z5502,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2433 u103 103),Z6390,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3259 u128 128),(R Z7083 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4620,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1789 u36 36),Z5649,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2586 49),Z6546,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3498,Z7221,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,(R Z7508 u88 88),(R u65 Z71 65)⟩,⟨Z1170,(R Z5004 u103 103),Z1170,Z1170⟩,⟨Z2044,Z6008,Z2044,Z2044⟩,⟨Z2831,Z6799,Z2831,Z2831⟩⟩,⟨⟨(R Z352 u103 103),Z4194,(R Z7635 u88 88),(R Z352 u103 103)⟩,⟨(R u91 Z1391 91),Z5298,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u42 Z2255 42),Z6190,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3025 u27 27),Z6960,(R Z3025 u27 27),(R Z3025 u27 27)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4439 u103 103),Z7774,(R Z587 u16 16)⟩,⟨(R u29 Z1509 29),Z5538,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2494 49),Z6430,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3317,(R Z7109 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z936,Z4680,Z936,Z936⟩,⟨(R u100 Z1856 100),Z5742,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2628,Z6590,Z2628,Z2628⟩,⟨Z3563,Z7244,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3856,Z7529,(R u65 Z125 65)⟩,⟨(R u20 Z1206 20),(R Z5035 u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2083,Z6052,Z2083,Z2083⟩,⟨(R u64 Z2849 64),Z6832,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4239,(R Z7655 u88 88),(R u65 Z441 65)⟩,⟨Z1413,Z5432,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z6220,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3088 124),Z6986,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u80 Z610 80),(R Z4523 u103 103),Z7819,(R u80 Z610 80)⟩,⟨(R u93 Z1581 93),Z5576,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R Z6468 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3355,Z7138,Z3355,Z3355⟩⟩,⟨⟨(R u20 Z999 20),Z4714,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u45 Z1873 45),Z5810,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,Z6636,Z2734,Z2734⟩,⟨Z3641,Z7310,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,Z7353,(R u65 Z25 65)⟩,⟨Z1095,Z4952,Z1095,Z1095⟩,⟨Z1957,Z5864,Z1957,Z1957⟩,⟨Z2777,Z6696,Z2777,Z2777⟩⟩,⟨⟨Z247,Z4055,Z7559,Z247⟩,⟨Z1316,Z5224,Z1316,Z1316⟩,⟨(R (R u42 Z2162 42) u46 46),Z6092,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z6889 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z519,Z4348,Z7693,Z519⟩,⟨(R u29 Z1477 29),Z5480,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2393 45),Z6360,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3169 64),(R Z7041 u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4599,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5627 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6512,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3455,Z7205,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7493,(R u1 Z42 1)⟩,⟨Z1140,Z4975,Z1140,Z1140⟩,⟨Z1987,(R Z5984 u88 88),Z1987,Z1987⟩,⟨Z2802,(R Z6767 u88 88),Z2802,Z2802⟩⟩,⟨⟨Z317,Z4099,Z7598,Z317⟩,⟨Z1349,Z5264,Z1349,Z1349⟩,⟨Z2233,Z6146,Z2233,Z2233⟩,⟨Z2979,Z6924,Z2979,Z2979⟩⟩,⟨⟨Z565,(R Z4392 u103 103),Z7738,Z565⟩,⟨(R u93 Z1497 93),Z5510,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u64 Z2452 64),Z6406,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3266 64),Z7087,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4631 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1801 100),Z5720,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2591 49),Z6554,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3512,(R Z7229 u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3817,Z7513,(R u1 Z90 1)⟩,⟨Z1187,Z5010,Z1187,Z1187⟩,⟨(R (R Z2055 u8 8) u36 36),Z6016,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R Z2837 u103 103),(R Z6806 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u72 Z386 72),Z4199,(R Z7639 u88 88),(R u72 Z386 72)⟩,⟨(R u91 Z1396 91),Z5303,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6200,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u124 Z3030 124),Z6964,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 Z592 80),Z4451,Z7785,(R u80 Z592 80)⟩,⟨(R u93 Z1530 93),Z5553,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2502 49),Z6438,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3323,(R Z7113 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u91 Z980 91),Z4690,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u100 Z1860 100),Z5748,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6608,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩,⟨Z3589,Z7257,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,Z7534,(R u65 Z129 65)⟩,⟨(R u20 Z1214 20),Z5046,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2121 109),Z6060,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2853,Z6843,Z2853,Z2853⟩⟩,⟨⟨(R u14 Z460 14),Z4248,(R Z7661 u88 88),(R u14 Z460 14)⟩,⟨(R u20 Z1430 20),Z5438,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2320 109),(R Z6246 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3098 124),Z6995,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4532,Z7835,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5582,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u113 Z2519 113),(R Z6476 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3378,Z7146,Z3378,Z3378⟩⟩,⟨⟨(R u20 Z1003 20),Z4718,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u109 Z1917 109),(R Z5823 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2753,Z6654,Z2753,Z2753⟩,⟨Z3647,Z7314,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3715,Z7370,(R u65 Z29 65)⟩,⟨Z1109,(R Z4958 u103 103),Z1109,Z1109⟩,⟨Z1969,Z5875,Z1969,Z1969⟩,⟨Z2781,Z6735,Z2781,Z2781⟩⟩,⟨⟨(R Z270 u8 8),Z4072,(R Z7570 u88 88),(R Z270 u8 8)⟩,⟨Z1328,Z5233,Z1328,Z1328⟩,⟨Z2199,Z6118,Z2199,Z2199⟩,⟨(R u113 Z2921 113),Z6894,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z538 u27 27),Z4356,Z7705,(R Z538 u27 27)⟩,⟨(R u93 Z1485 93),(R Z5486 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),Z6367,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3206 u128 128),Z7047,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4606,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R Z1735 u36 36),Z5638,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2556 113),Z6520,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3462,Z7209,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,Z7497,(R u65 Z63 65)⟩,⟨(R Z1145 u88 88),Z4982,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1998,Z5992,Z1998,Z1998⟩,⟨Z2809,Z6772,Z2809,Z2809⟩⟩,⟨⟨(R Z323 u8 8),Z4108,Z7608,(R Z323 u8 8)⟩,⟨Z1354,Z5280,Z1354,Z1354⟩,⟨Z2238,Z6154,Z2238,Z2238⟩,⟨Z2990,Z6949,Z2990,Z2990⟩⟩,⟨⟨Z573,Z4404,Z7744,Z573⟩,⟨(R u29 Z1501 29),Z5516,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2474 80),Z6414,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 Z3273 64),Z7092,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z908,(R Z4636 u103 103),Z908,Z908⟩,⟨(R u100 Z1848 100),(R Z5726 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2605 113),Z6570,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3538,(R Z7233 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3824,Z7517,(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),Z5024,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u100 (R u72 Z2069 72) 100),Z6024,(R u100 (R u72 Z2069 72) 100),(R u100 (R u72 Z2069 72) 100)⟩,⟨Z2841,Z6812,Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4211,(R Z7645 u88 88),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1404 91),Z5309,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u124 Z2287 124),Z6207,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u91 Z3034 91) 124),(R Z6973 u88 88),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨(R u80 Z598 80),Z4462,Z7799,(R u80 Z598 80)⟩,⟨Z1553,(R Z5560 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R Z6452 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,Z7121,Z3328,Z3328⟩⟩,⟨⟨(R u20 Z991 20),Z4695,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u100 Z1864 100),(R Z5792 u103 103),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6614,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩,⟨Z3614,Z7267,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3876,Z7540,(R u20 Z149 20)⟩,⟨Z1254,Z5052,Z1254,Z1254⟩,⟨(R u42 Z2138 42),Z6068,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u64 Z2857 64),Z6851,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z4313,(R Z7665 u88 88),(R u42 (R u14 Z478 14) 42)⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5455,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u109 Z2324 109),Z6258,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3102 124),Z7003,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4538,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1606,(R Z5600 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R Z6484 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3386,Z7154,Z3386,Z3386⟩⟩,⟨⟨(R u20 Z1007 20),Z4731,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1928,(R Z5828 u103 103),Z1928,Z1928⟩,⟨Z2762,Z6662,Z2762,Z2762⟩,⟨Z3672,(R Z7332 u88 88),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35629 ok35629)
