import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s29275 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 131948912164931) (lf 125905692565637) (lf 125905692565637)) (node (lf 96716463925156082222497824) (lf 7527136373262611120182) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852564549) (lf 6789149494732342476814) (lf 7852564549) (lf 7852564549))) (node (node (lf 145136138895364) (lf 3490139) (lf 145136138895364) (lf 145136138895364)) (node (lf 95119232770189) (lf 1080959578282000430) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 1062934733338279944) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 91264834125856) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 138548666662979) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 8264952078723155656732) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834291348) (lf 90170355744804) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134706483601589) (lf 9002839860469435924516) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7896026205551422750854) (lf 864786790463569966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1007677) (lf 7084360466799689891884) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 1099009159217447022) (lf 8389369941) (lf 8389369941)) (node (lf 794689) (lf 9076861042636729712710) (lf 794689) (lf 794689)))) (node (node (node (lf 1204363) (lf 3547567) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 1080987063388209219) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55531042086981) (lf 9298239977124063477814) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 9002758786880050085908) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3391859) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 1080963976328511542) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197523471) (lf 85221681004558) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503521126143398363182) (lf 1044936275599491104) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117108257235091) (lf 107212853329948) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 8855355975473992138780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 1044926383417786406) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 1071946878650286116) (lf 16577880247) (lf 16577880247))) (node (node (lf 237595) (lf 98961281540148) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 8265096202707324796972) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 747672308155727880) (lf 1826911) (lf 1826911)) (lf 3391755))) (node (node (node (lf 10000343173) (lf 3490125) (lf 10000343173) (lf 10000343173)) (node (lf 3825508361) (lf 954848893110747164) (lf 3825508361) (lf 3825508361)) (node (lf 12027736546106338197510) (lf 8265105220901695832128) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145189) (lf 1098960780235374614) (lf 16175145189) (lf 16175145189))) (node (node (lf 95118293049477) (lf 123158389325859) (lf 95118293049477) (lf 95118293049477)) (node (lf 855780147877691534) (lf 117657945423950) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704933395) (lf 85222217744406) (lf 5704933395) (lf 5704933395)) (node (lf 7584194641) (lf 1108004263508508704) (lf 7584194641) (lf 7584194641))) (node (node (lf 7822230220957885309074) (lf 918821190502998046) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802102669463) (lf 7084333437505344225310) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509721) (lf 101165472284728) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852597337) (lf 1044926379994775590) (lf 7852597337) (lf 7852597337))) (node (node (lf 990878240020267148) (lf 918839882200670272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 8265006131814288850990) (lf 12953559197) (lf 12953559197)) (node (lf 6510288977) (lf 1098953083654373384) (lf 6510288977) (lf 6510288977)) (lf 3473693))) (node (node (node (lf 4764852231) (lf 3473749) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 1134993977717522462) (lf 15772016811) (lf 15772016811)) (node (lf 127556637982856) (lf 1008923970718318670) (lf 127556637982856) (lf 127556637982856)) (node (lf 59930162339885) (lf 9076861016248450646038) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 11745222791) (lf 112160387203139) (lf 11745222791) (lf 11745222791)) (node (lf 3691421747) (lf 6641539521041959993372) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 10402267168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 882795691481890852) (lf 16443662547) (lf 16443662547))) (node (node (lf 87421443301511) (lf 864785697394393132) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543159) (lf 8855301933377975222302) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 1044943975603830854) (lf 1810643) (lf 1810643)) (node (lf 139104597278908) (lf 134148203872304) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 53330676293661) (lf 1135014321366990912) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575607) (lf 8855256909476329340980) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 6051207674188580175886) (lf 1876163) (lf 1876163)) (lf 3391789)))) (node (node (node (node (lf 90119) (lf 3473719) (lf 90119) (lf 90119)) (node (lf 1026919682161262724) (lf 138551552344142) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953567416) (lf 8265006136212335362102) (lf 12953567416) (lf 12953567416)) (node (lf 15638241477) (lf 9076861011850404134926) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778629) (lf 3408225) (lf 10268778629) (lf 10268778629)) (node (lf 130304812884133) (lf 918833290231250996) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 747682759690207244) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167116) (lf 1107976775717404704) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 29139004465171) (lf 774708756574732316) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573477) (lf 8264961085922410414108) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 891802896575283236) (lf 65426915254295) (lf 65426915254295)) (node (lf 134705544077493) (lf 7969876235535350530084) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101715094462601) (lf 107214061289518) (lf 101715094462601) (lf 101715094462601)) (node (lf 417819) (lf 7527136367765052981292) (lf 417819) (lf 417819)) (node (lf 8389369885) (lf 675614713043927048) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 9076861052532334362712) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3260741) (lf 1597587) (lf 1597587)) (node (lf 3825524773) (lf 1135030264486920288) (lf 3825524773) (lf 3825524773)) (node (lf 11953940561512599404548) (lf 8265060184905422045248) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 9002839851673342902292) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (node (lf 91276186993368266130636814) (lf 954868684320047168) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644899552838074382) (lf 1062934733740933134) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058031) (lf 1107986671322202144) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86321931657349) (lf 1008892084880695324) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 1134992876326469660) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 101165472088112) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1112522164304265398) (lf 8707836070477622345764) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1286299) (lf 1008905279020490804) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 9298167914032467279916) (lf 4362575925) (lf 4362575925)) (node (lf 6376054863) (lf 8560036922513145774088) (lf 6376054863) (lf 6376054863)) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3440975) (lf 11074117765) (lf 11074117765)) (node (lf 7046897713) (lf 1134992878205894684) (lf 7046897713) (lf 7046897713)) (node (lf 14564253893) (lf 9298167925027583557696) (lf 14564253893) (lf 14564253893)) (node (lf 15906726091) (lf 6789140491931134230550) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 86871619690526) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 963886878691082324) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 882790749182656534) (lf 16309215443) (lf 16309215443)) (node (lf 7583965233) (lf 1108019656671526944) (lf 7583965233) (lf 7583965233))) (node (node (lf 1237015) (lf 954849988058832926) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 7084360459103108497438) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 891820488761327684) (lf 14564368537) (lf 14564368537)) (node (lf 729145) (lf 8560118003799113007142) (lf 729145) (lf 729145))) (node (node (lf 1302559) (lf 954868685058244672) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 9298077843139431333934) (lf 16980091061) (lf 16980091061)) (node (lf 106389051217826615441096736) (lf 738667310071709708) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3408159))) (node (node (node (lf 9597689991) (lf 3408215) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 954857689203769388) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663051) (lf 8265105231896812109908) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 828752495148040224) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9530605704) (lf 116559172534356) (lf 9530605704) (lf 9530605704)) (node (lf 12148170899) (lf 7895918118056491204636) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771155) (lf 107762541953056) (lf 134704738771155) (lf 134704738771155)) (node (lf 1108019665060905138) (lf 1044925280483147812) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118207768879239) (lf 918841537910636588) (lf 118207768879239) (lf 118207768879239)) (node (lf 466997) (lf 9298077834343338311710) (lf 466997) (lf 466997)) (node (lf 1827019) (lf 1098987168984891462) (lf 1827019) (lf 1827019)) (node (lf 16577847487) (lf 9076680890955053170744) (lf 16577847487) (lf 16577847487))) (node (node (lf 303139) (lf 963882476215304259) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 7896071253637961613364) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 6125057700878335901710) (lf 1892547) (lf 1892547)) (lf 3522861)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 30239724199943) (lf 1080980466318344259) (lf 30239724199943) (lf 30239724199943)) (node (lf 581699) (lf 8855355989767643299894) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1098959680723746836) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3342691) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 1008905282778824756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062962225558880396) (lf 85221547048972) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298226494919463764140) (lf 127550328537120) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46731190509573) (lf 878300893853155356) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025317) (lf 864776895597117468) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 1071946881670430756) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1103514964915290292) (lf 7969885242734605287460) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 119307280490633) (lf 1008913530592428078) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564861) (lf 8265006130714777223212) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 1098953083653980168) (lf 15101304989) (lf 15101304989)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (node (lf 3288653833) (lf 711654513232298012) (lf 3288653833) (lf 3288653833)) (node (lf 125908377247941) (lf 963875879145553984) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 9002983966861419020308) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758472331) (lf 3375485) (lf 13758472331) (lf 13758472331)) (node (lf 91277957943850287122137102) (lf 1135012669415194688) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192781) (lf 747682760227078164) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 972886377069330464) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108257235077) (lf 1080971123422527516) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104703966975552176150) (lf 8855446047466539712540) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348821) (lf 118757658394672) (lf 53332287348821) (lf 53332287348821)) (node (lf 974953) (lf 8781695104366632828964) (lf 974953) (lf 974953))) (node (node (lf 1286173) (lf 1135006073083625524) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 9297969756748374245422) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 882780298319101960) (lf 1843423) (lf 1843423)) (lf 3358995))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786848202760) (lf 819742003801014302) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 14564253833) (lf 8855392030659290234956) (lf 14564253833) (lf 14564253833)) (node (lf 1071986469458493610) (lf 7969732112650693017622) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 43433863667727) (lf 107214061895726) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362477615) (lf 1008923974476496982) (lf 4362477615) (lf 4362477615)) (node (lf 46734814781461) (lf 82471627128854) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507124990184) (lf 7305658340891777351716) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 47832447049751) (lf 1008913529518686238) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 7084369466302363254814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 972885282054144068) (lf 761939) (lf 761939)) (node (lf 1007731) (lf 9076626837863919976486) (lf 1007731) (lf 1007731))) (node (node (lf 86441664369572064459407374) (lf 1008911880586788928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9298023808193998979228) (lf 8265096203806836424750) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101313240) (lf 1044912086343614476) (lf 15101313240) (lf 15101313240)) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3539287) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 1135001674298916908) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 8855446079352376918102) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 972867685371379744) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1163400) (lf 117660831645782) (lf 1163400) (lf 1163400)) (node (lf 8929043885775664726162) (lf 7084324429206577840156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 108859906113568) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329415253) (lf 1107975676205858852) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100615985488007) (lf 1008900885470511148) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719513) (lf 8265096195010743402526) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663131) (lf 134148203872283) (lf 1663131) (lf 1663131)) (node (lf 15973728446) (lf 9076861034940148318264) (lf 15973728446) (lf 15973728446))) (node (node (lf 1400995) (lf 1080976068271767619) (lf 1400995) (lf 1400995)) (node (lf 1564847) (lf 8265060178308352278580) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 7305649321597894688782) (lf 1925283) (lf 1925283)) (lf 3457327)))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 1008923977362178134) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 8855392018564662329398) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 7305649324896429572116) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3244399) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 918834389742878774) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 1071941932861472780) (lf 44535523139655) (lf 44535523139655)) (node (lf 61030076637231) (lf 882806686598234144) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10182981059645083369476) (lf 918820090991370268) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702322458773) (lf 8855301932278463594524) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 882796796832153638) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986798679) (lf 9076689887159191650340) (lf 7986798679) (lf 7986798679))) (node (node (lf 972861642219094152) (lf 864790088998453300) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564851) (lf 8855355984270085161004) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 738665111048454152) (lf 16980353229) (lf 16980353229)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3375437) (lf 2483200005) (lf 2483200005)) (node (lf 7046750217) (lf 819740904289386524) (lf 7046750217) (lf 7046750217)) (node (lf 56630687948871) (lf 7896161332227578953792) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 747680004065984534) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758472325) (lf 3473789) (lf 13758472325) (lf 13758472325)) (node (lf 131403384971407) (lf 1008918476918358092) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513271053890756686) (lf 882786899080019988) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856913489) (lf 129749620490272) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136348821) (lf 774706001822973982) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 7084324430306089467934) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549291054346977364) (lf 134150821412912) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 7986815033) (lf 9076870031144286797860) (lf 7986815033) (lf 7986815033))) (node (node (lf 85837127663781805736280076) (lf 1008906378532118582) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107757) (lf 9297978763947629002798) (lf 8389107757) (lf 8389107757)) (node (lf 1826975) (lf 7231952413996934955016) (lf 1826975) (lf 1826975)) (lf 3277079))) (node (node (node (lf 2617319431) (lf 3342673) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 954849992622374942) (lf 11745468587) (lf 11745468587)) (node (lf 15637979273) (lf 8855446073854818779212) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930637) (lf 9076536757075279380502) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961593105864873598982) (lf 105563317338147) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 7583703085) (lf 1135030261601239136) (lf 7583703085) (lf 7583703085)) (node (lf 51132995510293) (lf 1071941933532561430) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175169768) (lf 8707610890496253411364) (lf 16175169768) (lf 16175169768))) (node (node (lf 10256777044238822162438) (lf 783720904101576748) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35737953558581) (lf 864777995108745246) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007699) (lf 1062957274601717828) (lf 1007699) (lf 1007699)) (node (lf 114852565098911132447113276) (lf 882806686598234160) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999903581552459918) (lf 1080969471201927232) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592287) (lf 9298167915131978907694) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 1098955282677628940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326247))) (node (node (node (lf 13355901063) (lf 3359067) (lf 13355901063) (lf 13355901063)) (node (lf 90673421184014633310388236) (lf 95667712802862) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928820162629) (lf 738675560167014408) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 1098968476816801824) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3422740499) (lf 131952335323248) (lf 3422740499) (lf 3422740499)) (node (lf 93089501971846011145191444) (lf 8264925057125391384604) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 129752774836256) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852433461) (lf 7969822192339821985828) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 1135001675037114412) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717040857240) (lf 9298167906335885885470) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510321741) (lf 1071984265065775208) (lf 6510321741) (lf 6510321741)) (node (lf 1024065) (lf 9002902928456405270596) (lf 1024065) (lf 1024065))) (node (node (lf 29140078338053) (lf 1135019269370642508) (lf 29140078338053) (lf 29140078338053)) (node (lf 35737953509409) (lf 9298122882434240004148) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876069) (lf 8707601871202370748430) (lf 1876069) (lf 1876069)) (lf 3391797))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 90117) (lf 90117)) (node (lf 810742502000967812) (lf 131954482479182) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115624304824) (lf 864791189248278582) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 828740400520232974) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268778631) (lf 3539291) (lf 10268778631) (lf 10268778631)) (node (lf 130303739125925) (lf 1135002773810544686) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 698136016963354636) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 972868784883023904) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 138551552573564) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 8855247889082935050268) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 828752501791981604) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 9076626836764408348708) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 84122774184073) (lf 878307492130979886) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 8264952087519248678956) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 6051171642093026263048) (lf 6241820701) (lf 6241820701)) (node (lf 7584096321) (lf 1098997064119550032) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1335435) (lf 3178821) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 1080987068958376032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412128261) (lf 918839882334961728) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798663) (lf 1044916484390125588) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740957888523) (lf 3506547) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026184060967) (lf 1135007171857055798) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465414) (lf 882790748645785614) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194347) (lf 1062950674377408544) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339626131) (lf 954848888547205148) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 9298077833243826683932) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 1062940781927301158) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 1098968476817162276) (lf 16577781975) (lf 16577781975))) (node (node (lf 253979) (lf 954862087988478004) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 8265105209906579554348) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 6789149491433807593480) (lf 6510338135) (lf 6510338135)) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3539277) (lf 11074084997) (lf 11074084997)) (node (lf 7046897701) (lf 963856092365504540) (lf 7046897701) (lf 7046897701)) (node (lf 12027736550504384708614) (lf 8855401031261475225664) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957033582820) (lf 1107967979624333334) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112710479093893) (lf 85772108062748) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071961176664260774) (lf 123155503644750) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 738675561106538518) (lf 14430150867) (lf 14430150867)) (node (lf 62129722499121) (lf 1108013059601661984) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822230218758660702340) (lf 918841536971112478) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 8264925058224903012382) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384921) (lf 1044936279022436408) (lf 14564384921) (lf 14564384921)) (node (lf 7852466233) (lf 1071947978161651750) (lf 7852466233) (lf 7852466233))) (node (node (lf 990895282651873428) (lf 918841539252813888) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980123837) (lf 8855301942174068244526) (lf 16980123837) (lf 16980123837)) (node (lf 53332287299617) (lf 9076861008551869251592) (lf 53332287299617) (lf 53332287299617)) (lf 3490077))) (node (node (node (lf 2617434119) (lf 3490133) (lf 2617434119) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 864785696656195628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874094915720) (lf 1135024762163740750) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 68726792233005) (lf 9003083047152732979222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745353871) (lf 112163273506892) (lf 11745353871) (lf 11745353871)) (node (lf 3557187603) (lf 6715326497336932417564) (lf 3557187603) (lf 3557187603)) (node (lf 102762974708232082422267924) (lf 101158828113947) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662515) (lf 891802890870849572) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985504407) (lf 864785690951942188) (lf 100615985504407) (lf 100615985504407)) (node (lf 466999) (lf 9298023791147809767454) (lf 466999) (lf 466999)) (node (lf 1810635) (lf 1044943973456347206) (lf 1810635) (lf 1810635)) (node (lf 139104060407996) (lf 1099005860212703280) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1297071879269629980) (lf 112161125417036) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12953575599) (lf 7527136372163099492404) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 738668406630514702) (lf 1876131) (lf 1876131)) (lf 3440941)))) (node (node (node (node (lf 155659) (lf 3506487) (lf 155659) (lf 155659)) (node (lf 8412526040113556504708) (lf 963886874261880899) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953551032) (lf 8855301946572114755638) (lf 12953551032) (lf 12953551032)) (node (lf 15638241445) (lf 738671705165398036) (lf 15638241445) (lf 15638241445))) (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 130303739076749) (lf 98966247686196) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 85221546786828) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167084) (lf 101158828245024) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46731190509587) (lf 774704902311346204) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447589) (lf 8855256896282189807644) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 90170356006948) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135041812513980628) (lf 8560172045895129923620) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 119307280507017) (lf 954858784151855150) (lf 119307280507017) (lf 119307280507017)) (node (lf 1007667) (lf 864785691690139692) (lf 1007667) (lf 1007667)) (node (lf 15101305045) (lf 6051207670890045292552) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 9076861061328427384936) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 1135039058432458864) (lf 2617548809) (lf 2617548809)) (node (lf 11953940565910645915652) (lf 8855355995265201438784) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 972858889278717972) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797121270128132100) (lf 3449251) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 91277957943850287122169894) (lf 963875883574804544) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 1071941932995690510) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194287) (lf 891820483057057824) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516339658901) (lf 1008892084880957468) (lf 99516339658901) (lf 99516339658901)) (node (lf 93694038668630720082395158) (lf 8265096193911231774748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 107762541953072) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974965) (lf 8781623046772594769956) (lf 974965) (lf 974965))) (node (node (lf 1302683) (lf 1008913530995081268) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 9298239971626505338924) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 8707610875103090622472) (lf 6376054815) (lf 6376054815)) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3457359) (lf 13221601413) (lf 13221601413)) (node (lf 7046832137) (lf 774706007527227422) (lf 7046832137) (lf 7046832137)) (node (lf 15637995717) (lf 9298239982621621616704) (lf 15637995717) (lf 15637995717)) (node (lf 15906726059) (lf 7231862349700968775702) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789794827) (lf 107212988153886) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288719405) (lf 1008922874964869204) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 882787998591647766) (lf 14430134419) (lf 14430134419)) (node (lf 111225344864161882050265136) (lf 747687701318516772) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 30238650327059) (lf 963857187447791646) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322663) (lf 8264952079822667284510) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272217) (lf 891820486613844036) (lf 15101272217) (lf 15101272217)) (node (lf 7047159865) (lf 8707691956389057855526) (lf 7047159865) (lf 7047159865))) (node (node (lf 18144022421519) (lf 954868679756505152) (lf 18144022421519) (lf 18144022421519)) (node (lf 12684992669) (lf 954858784151945262) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 7969732107153134878732) (lf 123709958095064) (lf 123709958095064)) (lf 3440927))) (node (node (node (lf 10134560903) (lf 3424599) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 963864888458526764) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 8855446078252865290324) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873101) (lf 882795691481792544) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9530605704) (lf 116558433779779) (lf 9530605704) (lf 9530605704)) (node (lf 16308936883) (lf 8264852999531353325596) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530389) (lf 107760394469408) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 1062939679261065252) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 94568939372588) (lf 118209782161559) (lf 118209782161559)) (node (lf 532537) (lf 963857187447881758) (lf 532537) (lf 532537)) (node (lf 1826971) (lf 118755510911056) (lf 1826971) (lf 1826971)) (node (lf 16510730462) (lf 9076689898154307928120) (lf 16510730462) (lf 16510730462))) (node (node (lf 319523) (lf 1008918477656555596) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 8265006135112823734324) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 738668407435853838) (lf 1892515) (lf 1892515)) (lf 3359023)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 1135023665269669972) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 1008906378532208694) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1107966880112705556) (lf 16443547845) (lf 16443547845))) (node (node (lf 80396297311661228071944203) (lf 3195245) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1062952877763674252) (lf 1080962876816883764) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464460) (lf 972862741059141644) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007367613317292) (lf 129749620228128) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46732801187861) (lf 819740898585133084) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 7822284264148849655836) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1098968479434702884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041811574325428) (lf 8560181053094384680996) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 119309428007061) (lf 1135002774548742190) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548467) (lf 8855301941074556616748) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 1107960283042938888) (lf 14832804045) (lf 14832804045)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 3227975) (lf 4630585349) (lf 4630585349)) (node (lf 7046832167) (lf 774704908015599644) (lf 7046832167) (lf 7046832167)) (node (lf 117111747289221) (lf 1008911876090347584) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 9076861015148939018260) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 3391869) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943849737030778894) (lf 112160387219532) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513262256791076940) (lf 85222083657748) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1974385) (lf 1098987168514752544) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 1134996726765027356) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407757334) (lf 9298167905236374257692) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 127553751547952) (lf 5973401685) (lf 5973401685)) (node (lf 974937) (lf 9003056033251550101540) (lf 974937) (lf 974937))) (node (node (lf 18143888187405) (lf 1135006070465912884) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074909) (lf 7084369475098456277038) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 972852292208689160) (lf 15101321375) (lf 15101321375)) (lf 3195157))) (node (node (node (lf 7231862348606289805445) (lf 3211601) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920940896786848186376) (lf 864778000074801182) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 15637995657) (lf 9298113888429124780108) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 8560027923010472411158) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 98966986489908) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7583703087) (lf 1080981568514555990) (lf 7583703087) (lf 7583703087)) (node (lf 64327403610181) (lf 972862741730230294) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507124990184) (lf 747687703466000420) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 47832446984199) (lf 1134996726899245086) (lf 47832446984199) (lf 47832446984199)) (node (lf 9076653869361651925142) (lf 8264961087021922041886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007709) (lf 972885279906660420) (lf 1007709) (lf 1007709)) (node (lf 1007723) (lf 1098969576328790054) (lf 1007723) (lf 1007723))) (node (node (lf 855771350710796430) (lf 1008911876090257472) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 8265105211006091182126) (lf 1564735) (lf 1564735)) (node (lf 15101296856) (lf 1098955282677366796) (lf 15101296856) (lf 15101296856)) (lf 3178785))) (node (node (node (lf 11208351879) (lf 3178841) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 819750799894036526) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 9298167937122211463254) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 1044925280483049504) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1147016) (lf 123156242301024) (lf 1147016) (lf 1147016)) (node (lf 1482805) (lf 8264916049926136627228) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 10402529312) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566549) (lf 7231952429390097743908) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171532423) (lf 1008900880973979692) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 8265105202209998159902) (lf 106115288703129) (lf 106115288703129)) (node (lf 999920077649821850) (lf 134150821412944) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 135255903944894) (lf 9003083065844430651448) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1466531) (lf 1080976073842098252) (lf 1466531) (lf 1466531)) (node (lf 1564831) (lf 1008905279020580916) (lf 1564831) (lf 1564831)) (node (lf 1990851) (lf 738668409583337486) (lf 1990851) (lf 1990851)) (lf 3506479)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 127005875298439) (lf 1135024764781297750) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 8265105215404137693238) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 738671708118220820) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 100065759313974) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028331806791) (lf 698140415144149006) (lf 61028331806791) (lf 61028331806791)) (node (lf 61029808201775) (lf 891813885987192864) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10182981059645553156100) (lf 918841536836894748) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 6936804533563976614036) (lf 9298023790048298139676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881943) (lf 891803996086911014) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 972867685371740196) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878684850667668) (lf 878307492533633076) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564843) (lf 9298077842039919706156) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 7969732104954111623176) (lf 14832738461) (lf 14832738461)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3391821) (lf 4630683653) (lf 4630683653)) (node (lf 3825606693) (lf 864776900563173404) (lf 3825606693) (lf 3825606693)) (node (lf 47834057990151) (lf 8265096213702441074752) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 82466593570838) (lf 1908841) (lf 1908841))) (node (node (lf 11611119757) (lf 3506557) (lf 11611119757) (lf 11611119757)) (node (lf 105015105872015) (lf 1080976070956417100) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513271053890756684) (lf 891797948303196180) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7584211025) (lf 134148203872288) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136283269) (lf 864777994168983582) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 8264916051025648255006) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384981) (lf 134148673929264) (lf 14564384981) (lf 14564384981)) (node (lf 7986683961) (lf 828753594659766310) (lf 7986683961) (lf 7986683961))) (node (node (lf 85837127663780156267462668) (lf 1008913531129298998) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 7527136368864564609070) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 8560117987306438590472) (lf 1843297) (lf 1843297)) (lf 3375389))) (node (node (node (lf 4764803079) (lf 3375445) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 963857191877132318) (lf 11611234443) (lf 11611234443)) (node (lf 15638143113) (lf 9298167931624653324364) (lf 15638143113) (lf 15638143113)) (node (lf 68727060930605) (lf 828744798566744086) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671480971) (lf 105564056256576) (lf 10671480971) (lf 10671480971)) (node (lf 62126769446957) (lf 1135039057694261360) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 1098963531296833558) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 8781397866791225835556) (lf 1990771) (lf 1990771))) (node (node (lf 87421443301523) (lf 878297596391964716) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655861) (lf 7822284265248361283614) (lf 3825655861) (lf 3825655861)) (node (lf 1007691) (lf 1071964473856475204) (lf 1007691) (lf 1007691)) (node (lf 139104664527037) (lf 101160438923312) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 35736342749213) (lf 1080971125838446656) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228309039) (lf 9298239972726016966702) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 9003074034455920082956) (lf 1892581) (lf 1892581)) (lf 3424553))) (node (node (node (lf 13356032135) (lf 3391835) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307651596) (lf 954858788715397166) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 747682759421771784) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 1107975676205760544) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 82814444134824463330082835) (lf 131951596798019) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93091568025198314593337380) (lf 8855220867485170778140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 130852286480416) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329169461) (lf 8560118002699601379364) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026205551489900690) (lf 1135001672419401772) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105565532897432) (lf 9298239963929923944478) (lf 105565532897432) (lf 105565532897432)) (node (lf 8389402717) (lf 1108013062084804712) (lf 8389402717) (lf 8389402717)) (node (lf 8389402689) (lf 972885277557784644) (lf 8389402689) (lf 8389402689))) (node (node (lf 55528894341157) (lf 116553870327875) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362543153) (lf 8855446060660679245876) (lf 4362543153) (lf 4362543153)) (node (lf 7047258181) (lf 8781388847497343172622) (lf 7047258181) (lf 7047258181)) (lf 3424565))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 155653) (lf 155653)) (node (lf 1026919682631049378) (lf 138549404860494) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115624304824) (lf 7822284278442500816950) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 9002839848374808018958) (lf 15906709733) (lf 15906709733))) (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 130303739125901) (lf 819754098428919860) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 85221546655756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 1044926379994693664) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 711654507528044572) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 9297969746852769595420) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 828752499644497956) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 7305793448880598712356) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101715094462613) (lf 918829992434565166) (lf 101715094462613) (lf 101715094462613)) (node (lf 516139) (lf 7084369473998944649260) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 6124958618387998687240) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 1099008059235991632) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3195205) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1135030262339436640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940565911115702338) (lf 7822338327135587500096) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6912794663) (lf 1098959680723877908) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143932939) (lf 3252619) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026184060943) (lf 918839887301017664) (lf 61026184060943) (lf 61026184060943)) (node (lf 100948774286038799349235726) (lf 882783600545136654) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192090799) (lf 1071957873766367264) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525670547) (lf 954870333855924252) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 1008892084881047580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 1071947981182058534) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 1107975676206120996) (lf 16577781943) (lf 16577781943))) (node (node (lf 221203) (lf 954870335466537012) (lf 221203) (lf 221203)) (node (lf 855787295240175770) (lf 9298122878036193493036) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338127) (lf 7231871349203642138632) (lf 6510338127) (lf 6510338127)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 7046733833) (lf 1008892088639291420) (lf 7046733833) (lf 7046733833)) (node (lf 14430036103) (lf 9298122889031309770816) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 6125057705276382412822) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552966797) (lf 107212853936156) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071952929991475342) (lf 131951596798030) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 747682760361295894) (lf 16309199059) (lf 16309199059)) (node (lf 7584161873) (lf 1108015258624950304) (lf 7584161873) (lf 7584161873))) (node (node (lf 7822230220957683957892) (lf 86866653634590) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418983) (lf 8855220868584682405918) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272277) (lf 1098979471933243419) (lf 15101272277) (lf 15101272277)) (node (lf 860249) (lf 1098969576328527910) (lf 860249) (lf 860249))) (node (node (lf 990895282651873420) (lf 105558351306816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058221) (lf 9298023799943902789678) (lf 12685058221) (lf 12685058221)) (node (lf 6510288929) (lf 1107962482066194444) (lf 6510288929) (lf 6510288929)) (lf 3522845))) (node (node (node (lf 4764917767) (lf 3539285) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 918828892184739884) (lf 1417261) (lf 1417261)) (node (lf 127557845958792) (lf 1080987063388209230) (lf 127557845958792) (lf 127557845958792)) (node (lf 110016824881924623630630988) (lf 747687700647411744) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 783713206178758790) (lf 10201186371) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7717969971) (lf 7084261378811794538524) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726246480931749908) (lf 101165472088096) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 90165322580004) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171548823) (lf 878307491996762156) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543157) (lf 8265060166213724373022) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 1062958374113345606) (lf 1810587) (lf 1810587)) (node (lf 1139544861982818492) (lf 1108015258624950320) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1297089471455674396) (lf 112163272900684) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 12953575583) (lf 864790089736650804) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 828740400520101902) (lf 1925351) (lf 1925351)) (lf 3457325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1008922871206674499) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 9298023804341949300790) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 81367081943060) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268778629) (lf 3195235) (lf 10268778629) (lf 10268778629)) (node (lf 846771849111306380) (lf 954862087250280500) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464516) (lf 882790748511567884) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855504637150434525356) (lf 5369102368) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801122323) (lf 783715955829489692) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447573) (lf 9297978754052024352796) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 1044925283906158628) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 9002893903664964468772) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 119309428007063) (lf 1008901980485435427) (lf 119309428007063) (lf 119309428007063)) (node (lf 1007659) (lf 7822284272944942678060) (lf 1007659) (lf 1007659)) (node (lf 15101305037) (lf 828737101985218568) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 9076870070726705397868) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 7046750245) (lf 1135039055815114819) (lf 7046750245) (lf 7046750245)) (node (lf 14295867589) (lf 9298077853035035983936) (lf 14295867589) (lf 14295867589)) (node (lf 15638257831) (lf 1062930883168305172) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246859) (lf 3187075) (lf 10537246859) (lf 10537246859)) (node (lf 91277957880799342247591950) (lf 1008911879848591424) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62127843434573) (lf 1098963530759962638) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943791) (lf 107757508788256) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525703317) (lf 1008913529384468508) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 8265105201110486532124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 108862053597232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913385) (lf 9002983975657512042532) (lf 7986913385) (lf 7986913385))) (node (node (lf 1269907) (lf 1080962877555081268) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 7084360467899201519662) (lf 4362575901) (lf 4362575901)) (node (lf 6375989279) (lf 9002758780282980319240) (lf 6375989279) (lf 6375989279)) (lf 3260687))) (node (node (node (lf 11074183301) (lf 3490127) (lf 11074183301) (lf 11074183301)) (node (lf 7046897673) (lf 783713206781984798) (lf 7046897673) (lf 7046897673)) (node (lf 13356277897) (lf 1135019264605536332) (lf 13356277897) (lf 13356277897)) (node (lf 16040943819) (lf 7305649325995941199894) (lf 16040943819) (lf 16040943819))) (node (node (lf 43433863536651) (lf 94568939978796) (lf 43433863536651) (lf 43433863536651)) (node (lf 35737416622125) (lf 1080980469002928212) (lf 35737416622125) (lf 35737416622125)) (node (lf 8929188018558074372242) (lf 891797948437413910) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107241) (lf 6789149506826970382372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832446984211) (lf 1008893184392323102) (lf 47832446984211) (lf 47832446984211)) (node (lf 135801968320663) (lf 8855247890182446678046) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905638552) (lf 107762542051396) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 13872483031964266987576) (lf 8781478932684030279718) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 86441664369572614550798358) (lf 963875879145463872) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091053) (lf 963865983540903982) (lf 16980091053) (lf 16980091053)) (node (lf 123709958095064) (lf 9002749775282748817420) (lf 123709958095064) (lf 123709958095064)) (lf 3473695))) (node (node (node (lf 11208302727) (lf 3473751) (lf 11208302727) (lf 11208302727)) (node (lf 26941055082509) (lf 1008900884732313644) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214667) (lf 9298167936022699835476) (lf 5302214667) (lf 5302214667)) (node (lf 132507057873069) (lf 891802890870751264) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9530605704) (lf 116561320018004) (lf 9530605704) (lf 9530605704)) (node (lf 12282388627) (lf 8855148809891132719132) (lf 12282388627) (lf 12282388627)) (node (lf 134705007239381) (lf 108856349032475) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852679253) (lf 1071946878650023972) (lf 7852679253) (lf 7852679253))) (node (node (lf 100615985488019) (lf 954857684640227372) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 1008893184392675358) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 127553751547984) (lf 1728715) (lf 1728715)) (node (lf 16510730430) (lf 8781695115361749106744) (lf 16510730430) (lf 16510730430))) (node (node (lf 1351843) (lf 1008918473160097859) (lf 1351843) (lf 1351843)) (node (lf 1564855) (lf 8855301945472603127860) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 6789140487533087719438) (lf 1990891) (lf 1990891)) (lf 3408175)))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1135023662652096579) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 1135007169977630774) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 6125057704176870785044) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 3309933) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 1135006072345428020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 1044920335097200652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 134148203610144) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122309) (lf 864776894858919964) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702859460773) (lf 7896071240443822080028) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511405016791359471638) (lf 91269867372582) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023543) (lf 8707755005684329529380) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007049) (lf 1135002771931029550) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548459) (lf 9298023798844391161900) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 738665108900970504) (lf 16980353237) (lf 16980353237)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3260743) (lf 2483134469) (lf 2483134469)) (node (lf 3825524745) (lf 783712107270357020) (lf 3825524745) (lf 3825524745)) (node (lf 8412670172895966150788) (lf 1080969471202017344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 9076897043945958047764) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537246853) (lf 3416479) (lf 10537246853) (lf 10537246853)) (node (lf 96218744414351) (lf 954875281389813836) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271052884099148) (lf 828743703551475732) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 62129856946257) (lf 1107994367903711264) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339626117) (lf 1134992876326379548) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 9298239962830412316700) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510288983) (lf 129752774836272) (lf 6510288983) (lf 6510288983)) (node (lf 974905) (lf 9076843009546522525732) (lf 974905) (lf 974905))) (node (node (lf 51129505521685) (lf 864791188510081078) (lf 51129505521685) (lf 51129505521685)) (node (lf 8389107765) (lf 8264961095818015064110) (lf 8389107765) (lf 8389107765)) (node (lf 1827031) (lf 1044909887320358920) (lf 1827031) (lf 1827031)) (lf 3277077))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 918821195603345438) (lf 1400875) (lf 1400875)) (node (lf 15638143173) (lf 8265105227498765598796) (lf 15638143173) (lf 15638143173)) (node (lf 68726792478765) (lf 8707601875600417259542) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961593097067773902854) (lf 98966247596084) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62126769446959) (lf 1135024764043100246) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 1044920335768289302) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175186156) (lf 7969741127546529169444) (lf 16175186156) (lf 16175186156))) (node (node (lf 10256632915856606773254) (lf 1134993975838007326) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 8855256897381701435422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 1044942876092203076) (lf 761883) (lf 761883)) (node (lf 2072701) (lf 1107976775717748774) (lf 2072701) (lf 2072701))) (node (node (lf 999886538786652302) (lf 1008913531800387648) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592311) (lf 9298122879135705120814) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 828739302619283468) (lf 843877) (lf 843877)) (lf 3277089))) (node (node (node (lf 13355835527) (lf 3277145) (lf 13355835527) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 864786796167823406) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1053954476615417994) (lf 9298239994716249522262) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091621) (lf 1062939679260966944) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 123155503644739) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 9297933718055750565916) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 118755510911008) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566517) (lf 7305739405685070168100) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782210711) (lf 1008913530458210348) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532897460) (lf 9298122870339612098590) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810525) (lf 134148673929296) (lf 1810525) (lf 1810525)) (node (lf 1024113) (lf 7969885260326791331908) (lf 1024113) (lf 1024113))) (node (node (lf 1351717) (lf 1135019267223158860) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 8265096207105371308084) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 7969732108252646506510) (lf 1990819) (lf 1990819)) (lf 3522863)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 1135024762163740739) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728707) (lf 8855446061760190873654) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 8560027921910960783380) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 3375473) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349391) (lf 954863186761908278) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523106831) (lf 738675560569667598) (lf 44535523106831) (lf 44535523106831)) (node (lf 13503521126143666995278) (lf 101160438923296) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 86321931657363) (lf 89620667285532) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 918820091125661724) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 91269867634726) (lf 135804250415255) (lf 135804250415255)) (node (lf 65427854778423) (lf 1044925280483409956) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 972878684850667656) (lf 918833285130903604) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564827) (lf 1008900880974069804) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 8707601867903835865096) (lf 16980353181) (lf 16980353181)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3440973) (lf 4630814725) (lf 4630814725)) (node (lf 3288637449) (lf 918820096091717660) (lf 3288637449) (lf 3288637449)) (node (lf 12027736550504854511682) (lf 8855392024062220468288) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 925801) (lf 891795194289324054) (lf 925801) (lf 925801))) (node (node (lf 13758603405) (lf 3539325) (lf 13758603405) (lf 13758603405)) (node (lf 131404458746023) (lf 1135019266484961356) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839167571) (lf 85222083919892) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 135247849717792) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6641530511650192507012) (lf 864777994370547742) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 8855211861385427648542) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764505) (lf 135250333057072) (lf 119311441764505) (lf 119311441764505)) (node (lf 958569) (lf 882796790993518630) (lf 958569) (lf 958569))) (node (node (lf 103914386137229) (lf 1135007172595253302) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 7822284274044454305838) (lf 12953559221) (lf 12953559221)) (node (lf 6510338081) (lf 8707691939896383438856) (lf 6510338081) (lf 6510338081)) (lf 3391773))) (node (node (node (lf 1543626759) (lf 3391829) (lf 1543626759) (lf 1543626759)) (node (lf 15772000427) (lf 1008893188150919198) (lf 15772000427) (lf 15772000427)) (node (lf 127557845958852) (lf 9298239989218691383372) (lf 127557845958852) (lf 127557845958852)) (node (lf 62129722466349) (lf 7969822184643240591382) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745222795) (lf 105563317362752) (lf 11745222795) (lf 11745222795)) (node (lf 7583834161) (lf 6346391615862070296604) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726248130400632900) (lf 90170355646496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111830139851395719213236274) (lf 9002758795676143108132) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 100615582834835) (lf 810742501865848876) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655861) (lf 7896071241543333707806) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 1098986071620747332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104597410012) (lf 1044936275599491120) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 53328528793629) (lf 1135012670153392192) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228309023) (lf 7084369478396991160372) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 9076861010750892507148) (lf 1925349) (lf 1925349)) (lf 3457321))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90673421238057828838834188) (lf 963865987970154542) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 85221278351368) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 91262686642208) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10134659219) (lf 131954482806896) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 9297942725255005323292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 135250333057056) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576213) (lf 8707691955289546227748) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026202252887867526) (lf 1135014320024813612) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532881048) (lf 783720898397323308) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510321693) (lf 1071986464089030764) (lf 6510321693) (lf 6510321693)) (node (lf 925793) (lf 9076861041537218084932) (lf 925793) (lf 925793))) (node (node (lf 99517413499013) (lf 123151745400899) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362543137) (lf 9298167918430513791028) (lf 4362543137) (lf 4362543137)) (node (lf 7852630117) (lf 9076536752677232869390) (lf 7852630117) (lf 7852630117)) (lf 3473717))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 138546787237955) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953567420) (lf 7896071254737473241142) (lf 12953567420) (lf 12953567420)) (node (lf 16443580645) (lf 1098956382189256718) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268778631) (lf 3375457) (lf 10268778631) (lf 10268778631)) (node (lf 103915460010125) (lf 864790094702706740) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939107644646129676) (lf 738675560435449868) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 1098969576328445984) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 878288799225069596) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 7084369465202851627036) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106488855) (lf 882795697320525860) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664330421) (lf 882795692287361060) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119307280507029) (lf 918841538044854318) (lf 119307280507029) (lf 119307280507029)) (node (lf 417835) (lf 8264961094718503436332) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 639585917098639368) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 1108015258624950352) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 3288653861) (lf 1135030259721961539) (lf 3288653861) (lf 3288653861)) (node (lf 11953868503918561476612) (lf 7896125303430559924288) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040927463) (lf 8707691946493453205524) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957888517) (lf 3375481) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026049777679) (lf 105563317452864) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 1044920335231418382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 1098979471933243424) (lf 16175194343) (lf 16175194343))) (node (node (lf 117110136283283) (lf 963856087936163868) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 1080949679992717340) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1098969578946330662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 8560262117887677497380) (lf 16577650871) (lf 16577650871))) (node (node (lf 221195) (lf 1008905283517022260) (lf 221195) (lf 221195)) (node (lf 1548349) (lf 8855446056262632734764) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 7969741112153366380552) (lf 6510338079) (lf 6510338079)) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3408207) (lf 10000375941) (lf 10000375941)) (node (lf 3825606665) (lf 1080949682677350428) (lf 3825606665) (lf 3825606665)) (node (lf 1035945575395639430) (lf 8855446067257749012544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 738672805482364950) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980775231620) (lf 89620802109470) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260750) (lf 138548666662990) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 85222217875478) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 1108016358136594464) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230220957885309060) (lf 107212987547678) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968418967) (lf 9297942726354516951070) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622493337) (lf 1107986671658254392) (lf 123709622493337) (lf 123709622493337)) (node (lf 860217) (lf 7231952430489609371686) (lf 860217) (lf 860217))) (node (node (lf 8117414155484147122316) (lf 107215269249088) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 8265060175009817395246) (lf 12685058205) (lf 12685058205)) (node (lf 6510223393) (lf 738667307924226060) (lf 6510223393) (lf 6510223393)) (lf 3359007))) (node (node (node (lf 4765048839) (lf 3359063) (lf 4765048839) (lf 4765048839)) (node (lf 26941055131685) (lf 94568201175084) (lf 26941055131685) (lf 26941055131685)) (node (lf 127557845942408) (lf 1135030259721961550) (lf 127557845942408) (lf 127557845942408)) (node (lf 110016382146554406048989228) (lf 90163174998048) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9597722761) (lf 13087473742) (lf 9597722761) (lf 9597722761)) (node (lf 12282405043) (lf 7526983236581629083676) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400518164) (lf 101163324604448) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880243) (lf 972867685371478052) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834823) (lf 918828892922937388) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543157) (lf 8855355976573503766558) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 1071965571220619334) (lf 1827027) (lf 1827027)) (node (lf 16577847519) (lf 1108016358136594480) (lf 16577847519) (lf 16577847519))) (node (node (lf 1297089473536073758) (lf 954875276826345539) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1581247) (lf 7822284277342989189172) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 1107963581577822222) (lf 1990887) (lf 1990887)) (lf 3506477)))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 3691372583) (lf 1008922877850550356) (lf 3691372583) (lf 3691372583)) (node (lf 565315) (lf 8265060179407863906358) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 972858889278324756) (lf 15906676933) (lf 15906676933))) (node (node (lf 1253513) (lf 3309923) (lf 1253513) (lf 1253513)) (node (lf 1062952877763674276) (lf 963869286505037876) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990904631520952460) (lf 891797947766325260) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368015970476) (lf 118753161773088) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 29139004465157) (lf 810733699330375708) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973625493) (lf 7527136358968959959068) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1062939682415673380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513849524) (lf 891802891542118436) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 101715094446217) (lf 1008901980485607470) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558540946620442) (lf 7896071249239915102252) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 972852292208558088) (lf 16980386013) (lf 16980386013)) (node (lf 3449251) (lf 9076897092324469669996) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 3825606695) (lf 1135039060579942512) (lf 3825606695) (lf 3825606695)) (node (lf 14295801989) (lf 954868679756595264) (lf 14295801989) (lf 14295801989)) (node (lf 16577847527) (lf 1098959680724140052) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988683) (lf 3219847) (lf 11610988683) (lf 11610988683)) (node (lf 91277957943850287122169870) (lf 1080969473886650432) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 698140415546802196) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 1107993268392067104) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190661) (lf 1080949679992627228) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 9298122869240100470812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 10402529328) (lf 1777753) (lf 1777753)) (node (lf 7986913369) (lf 9076770951952484466724) (lf 7986913369) (lf 7986913369))) (node (node (lf 1269899) (lf 1080962874132160564) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 8264952088618760306734) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 828737101985349640) (lf 15101321431) (lf 15101321431)) (lf 3326223))) (node (node (node (lf 13221666949) (lf 3539279) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786177097736) (lf 810734804546256926) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 15638143175) (lf 8265096220299510841420) (lf 15638143175) (lf 15638143175)) (node (lf 16040943787) (lf 738672807629848598) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863536647) (lf 107213927677996) (lf 43433863536647) (lf 43433863536647)) (node (lf 62125695688749) (lf 1135023664531472468) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 85222218137622) (lf 1744981) (lf 1744981)) (node (lf 132507124990184) (lf 7231871364596804927524) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 30238650327047) (lf 1008893184392585246) (lf 30238650327047) (lf 30238650327047)) (node (lf 7010591510958326464662) (lf 9297969747952281223198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 107760394567748) (lf 778333) (lf 778333)) (node (lf 1024123) (lf 9002839861568947552294) (lf 1024123) (lf 1024123))) (node (node (lf 86441664369572614550798350) (lf 1008911876090232867) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091037) (lf 1008901980485697582) (lf 16980091037) (lf 16980091037)) (node (lf 15101313244) (lf 9002758782482003574796) (lf 15101313244) (lf 15101313244)) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3490135) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 1080958478770372652) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 9298239993616737894484) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 90165322481696) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1163404) (lf 117657945423939) (lf 1163404) (lf 1163404)) (node (lf 16308953267) (lf 9297870667660967264284) (lf 16308953267) (lf 16308953267)) (node (lf 121510599237781) (lf 108862053597216) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852679221) (lf 1098968476816900132) (lf 7852679221) (lf 7852679221))) (node (node (lf 118208171532435) (lf 963864884029186092) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 7896161313535881281566) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728667) (lf 129752774836304) (lf 1728667) (lf 1728667)) (node (lf 16510599358) (lf 9076843020541638803512) (lf 16510599358) (lf 16510599358))) (node (node (lf 1368227) (lf 1008918479804039244) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 9298023803242437673012) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 7231862345302922264590) (lf 1925315) (lf 1925315)) (lf 3440943)))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 1008923970718318659) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 8265096208204882935862) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 738671705970737172) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3162479) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763625100) (lf 864791194214334518) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062970472097415308) (lf 1062934733606715404) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856700463) (lf 135247849455648) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10182981046450943836164) (lf 878307490923020316) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134702859460757) (lf 8265006121918684200988) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038389123694614) (lf 91267719888934) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986896951) (lf 8781541981979301953572) (lf 7986896951) (lf 7986896951))) (node (node (lf 828746454143238280) (lf 1135014320159031342) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 8265060173910305767468) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 6789140484234552836104) (lf 14832803997) (lf 14832803997)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 7046897703) (lf 810733705034629148) (lf 7046897703) (lf 7046897703)) (node (lf 1630279) (lf 1135012667535769664) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 738672804677025814) (lf 16577781927) (lf 16577781927))) (node (node (lf 11610988677) (lf 3441021) (lf 11610988677) (lf 11610988677)) (node (lf 131403384971431) (lf 963882480644571212) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078771788) (lf 882790749048438804) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856946225) (lf 118753162035232) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108525670533) (lf 1135014318951071772) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 6420241643651337650206) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 134148203610139) (lf 6510288981) (lf 6510288981)) (node (lf 7986815065) (lf 9076861023945032040484) (lf 7986815065) (lf 7986815065))) (node (node (lf 85837127663781805736280084) (lf 954863182198366262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 8855256906177794457646) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 1098953083654111240) (lf 14967038111) (lf 14967038111)) (lf 3162391))) (node (node (node (lf 1543577607) (lf 3260753) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 86871619780638) (lf 3154485291) (lf 3154485291)) (node (lf 14564237449) (lf 8855401037858544992332) (lf 14564237449) (lf 14564237449)) (node (lf 59930564993069) (lf 8781388851895389683734) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9961593105863866925062) (lf 100065759223862) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362477613) (lf 1080987066072694880) (lf 4362477613) (lf 4362477613)) (node (lf 64327403610133) (lf 1062934734277804054) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175186152) (lf 8560036937906308562980) (lf 16175186152) (lf 16175186152))) (node (node (lf 10256777031044682629126) (lf 1135014319085289502) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1515577) (lf 7527136360068471586846) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 1044942873944719428) (lf 680011) (lf 680011)) (node (lf 8389566573) (lf 9076861025044543668262) (lf 8389566573) (lf 8389566573))) (node (node (lf 999903581552459926) (lf 1080969474624847936) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 8855446057362144362542) (lf 4362592303) (lf 4362592303)) (node (lf 876645) (lf 1062926485121794060) (lf 876645) (lf 876645)) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3342681) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 918829991696367662) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 9298240000213807661152) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 1071946878649925664) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1543675923) (lf 123158389784672) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 7084333436405832597532) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 127553751547936) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852564533) (lf 828752496758816804) (lf 7852564533) (lf 7852564533))) (node (node (lf 6715326495144419672198) (lf 1080971124496269356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845495992472) (lf 8855446048566051340318) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321749) (lf 1062977065811017832) (lf 6510321749) (lf 6510321749)) (node (lf 1024097) (lf 8560181070686570725444) (lf 1024097) (lf 1024097))) (node (node (lf 3557138469) (lf 1135019264605519939) (lf 3557138469) (lf 3557138469)) (node (lf 4362592289) (lf 8265105214304626065460) (lf 4362592289) (lf 4362592289)) (node (lf 8929278100447367282850) (lf 8560027918612425900046) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375413)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652258) (lf 1080987066810892384) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1613893) (lf 9298167919530025418806) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 9002749779680795328532) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060971) (lf 1008906382290452534) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028331806735) (lf 747682759824424974) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503521126143666995246) (lf 972878680487821344) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516071190675) (lf 85767142006812) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 8265060165114212745244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 972868789379727398) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880279) (lf 1062939679261327396) (lf 16577880279) (lf 16577880279))) (node (node (lf 972878684850651272) (lf 918841538447507508) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466539) (lf 1135001672419491884) (lf 1466539) (lf 1466539)) (node (lf 9298167940976408625308) (lf 9002749773083725561864) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3358987))) (node (node (node (lf 9463472261) (lf 3457357) (lf 9463472261) (lf 9463472261)) (node (lf 7046832165) (lf 85772108152860) (lf 7046832165) (lf 7046832165)) (node (lf 12027664488512300269574) (lf 9298113881832055013440) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145191) (lf 972859988789952534) (lf 16175145191) (lf 16175145191))) (node (node (lf 13758734477) (lf 3383707) (lf 13758734477) (lf 13758734477)) (node (lf 131403384938639) (lf 116558433779790) (lf 131403384938639) (lf 131403384938639)) (node (lf 7718215763) (lf 1062934734143586324) (lf 7718215763) (lf 7718215763)) (node (lf 62129722695761) (lf 1044953867785797664) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822122132367603810436) (lf 878307491057238046) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 9297933719155262193694) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 882806692436803640) (lf 15101272279) (lf 15101272279)) (node (lf 958553) (lf 972868784883105830) (lf 958553) (lf 958553))) (node (node (lf 846763051944411276) (lf 1135007169977540662) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 7896071250339426730030) (lf 12953559213) (lf 12953559213)) (node (lf 6510321697) (lf 9076626821371245559816) (lf 6510321697) (lf 6510321697)) (lf 3440925))) (node (node (node (lf 2617368583) (lf 3424597) (lf 2617368583) (lf 2617368583)) (node (lf 11745452171) (lf 1080950782188978206) (lf 11745452171) (lf 11745452171)) (node (lf 118760544960648) (lf 1008922871206674510) (lf 118760544960648) (lf 118760544960648)) (node (lf 68726792429613) (lf 1098960780235767830) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671480967) (lf 107215269855296) (lf 10671480967) (lf 10671480967)) (node (lf 1466419) (lf 6420178592157042720796) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 91269867290656) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 828752495148138532) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 878300894926897196) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543159) (lf 8265006123018195828766) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 972886379418288198) (lf 1827037) (lf 1827037)) (node (lf 139104597409980) (lf 1098979471933243440) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 53330676293663) (lf 1135012667535679552) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243487) (lf 8264961099116549947444) (lf 4228243487) (lf 4228243487)) (node (lf 1990885) (lf 6051198666989325418510) (lf 1990885) (lf 1990885)) (lf 3375405))) (node (node (node (lf 1122313) (lf 3473755) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 1008901984243941422) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 1044920334828765192) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 828753594659684384) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013707411) (lf 138549405089916) (lf 12013707411) (lf 12013707411)) (node (lf 93091568007182266614972436) (lf 7084360458003596869660) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002017000365523092) (lf 747687708499165220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 8781478931584518651940) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7896026205551489900678) (lf 864786796906020910) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499755) (lf 8264925065921484406828) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 1108015261108060268) (lf 6241820749) (lf 6241820749)) (node (lf 925761) (lf 1098987168514834502) (lf 925761) (lf 925761))) (node (node (lf 125906229502117) (lf 123158389325902) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362477601) (lf 9298239976024551850036) (lf 4362477601) (lf 4362477601)) (node (lf 7315693637) (lf 747675606690611214) (lf 7315693637) (lf 7315693637)) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p29275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104428381cb0886055c419800b114a1eac06950df9be639bc78d8f0f1a1607bc316902b0446393c19f833b0a0e072c29481d314b5437606b90dba12220ca86cc5970381435e3148642a15f42bc77b50d58726100a857c45b215d433e01d84d501ee10ac0ac88230f6f22b43db50c5862613c438850c386820dea333c6450ccd42c618981409e3f1b9c1d246e38bd217ac015469f8a3a05f22ebcf1d216243342fc85d50bae07bc31682210446190c14c83270d661b8c79290c31dee40ac7278057218a3c1c2ff80331e3e1b34790869f11320204452879aa18b11542258f1b218a3c3a371c62d03de088c19f90c31ded0d2e37183a4868b0d141a583a4a16342c478e50c58c464312446c8af111a1762863c1ef044542c686390cf1e3642e42258f0700663c6c86a8ed300b208d477b90612161435631581ef04460cfc86850d38a5641868308080a1a342bc77b50cf889e431e78790c31dee431c866ced3219708c477250c9868242e2862c05b0822141c8628442a18f016c20881ef0c5a40ac1118e4f064e0cfc79290930a1a43164178835115a226c3cb87b9010200140ac50c3848e3b92860c33f044542fe32386b0a17b140c2838e4f2033061480c50bb8d9a189c35850b1881e00cc215852b09aa42c479183131c3542e63998f24a16f1ef43e450b584c20e92830d061104942ce019852aa16300cc215852b099e3c8c3039072a15f1d2478d50ad8c5a40aa3d0c7a1012542ae1f985b90edd42a620886230a0a110a853c3f3214b16e40eb50a39fd620c2850c81b106d427e39e8f22a13b13c41898142a1371cc4792452b881e1804269842a8a5314a42b3852aa13314f42618526a12f1b7c30985f6a12b103c032850d212642540ac41578822110c0ab9095864a20d2849c6230a1a110a848c8a50f55423e009800f02ed0c9644d87b886430c941c983209fd301ec7f4508d825a165c27d508b8abe05fe1f6876e82f705fc00d817a8e270d94389508983da0124101471386d62a1a387c58b0a8a172a349c7130bbe1c3a347c6930bba1a3a843c58f0b9d421645c87e5913e1f92841c6f50df230fa3f4c8210fd1420612b82aea0ff185c105507d8dbe1c3283dc6df0c261c32112c3eb07de089283cc3e9069d41de07e8178a0eb0f9420250738dbe1c42838c3e5080d3f060d58fc10ae541be31b82248ba70f8c80145d18ba6157c2e84819871e208440c48079156201a0e2c1a9038941b626286e8a0d707c412d802aa0d31894220c4110881419e2088067088541960f786330bed418e319806d044141864578798a0bf3a14428505d84b20b0282dc4dd20b322dc42fc8ab10bd22a631386428f1f1e3c4544429881e10a221ec41108793a16456882e9cfb39f482c8e85044e39ca82cc23f0466399273ece671d2208b473e50578aca15c42475055881e17ec214505383662902828c4d51595413e3708572a09b1c1c3b0504b81fa04fa824c46b0af2120a823c5b907e61dc27d2c3eb1f4941162c9842d091d410e2da87270edd41060d183df01a2073a81fc7030dfa17da0ebc1ab03ad40f61f385b10ede18bc1e1858f0ec6191c0a3503b8b6240e61f38770a06f144c81acfe30f9540ce56b90318eea2b623c4c5990ec5051e3b087630dbe18342fb41418282004c0a3440b83da010c30a831104111026205839108111e1e00687890f0d40be3268474888f01e420c85210c6a111a813c521204d40b61f88772a05707bc19e8222a0530fb43b65027869a21d2812c6070c85408e31a90218dbe0d04394501f85de0e9280ec5930925406e1738350a03303f40be5017882e07b4028802aa02b130c2b95013915e1eca44bc8ad112d32ae65585729ecf221441548758dbe1ca204fc1af013d1f1e44d88748c3b186c30e8f66826f04dc3e35011894a403e3c887cca01b089431986370ee5402e31b8222a01307bc112500781fa05da802c3cb038521164228137917e221a092c137024a00aa098c121026200aa801c259058d070e2cb81c2a003164c27c4fff8c6a3ff620c84469ff7106431c84469fbb06a47ee4ff983de18e41124ff78782101a7fac8270f4b22943d24ff38786101a7f8c8bf10893fbe44d87b490031b7c38547958f2a20027f6c3c90ec53fae45788249fd318e41114fe7910e219e45f886690971ef444447918f22212a3f0c8b50fc13f967f0851690df222c4374fe38f1e21aa7f0c86f1116202a7efc807115621227ebc1a91fad3f762cd8fdb878207123e1c59b0f853f663fd88ab0f7d3f5e2ce83cf03893f5631e81f71dd13f4e3fd88ab116d3f463c78807065d3f3e12c82c29f9b0efc2014fcb86e63e627e4c1f103e60e927e3c25905253f161ea8fa69f87207c3dec8b50f793f0608181d68ff322d43fc4fbf883610742b94fbd8dbe1c3a7ddc533097a13827dcc357065d3ede29985a91f6b12f42894fb3860a3eba7d8c2e71f5f09641e283a49f5b06842c481b69f570f1c0958f929f5307140e083c702853e9e170832e9f4b06ac0b181d68feb1e543fa47f1913e1fc23f5c8bf0fd53e8e07e802a9f4306ac0ec48b3916a22ca7cfc81d1f3b22fc3e347cf91161f3a7cdc0a105253e661de84029f2f0f1414747c3835203141e581c48f271e4c3e141c3835204b40e14f958bda17940d581d702ca058c3944f938352070a7c8c46f0919) (ReplayFast.packedGroup 6 0x127424d8dfa91432284774822f1dad228611b82491d95227e319822091370c9c0bd4891955a29740ed8a44911f291c0f08aae911706a47d448858356433235bc1ef2019199e35b86669107105c84b48818822424a389c3f50e2521fe81e903a90c712ac82441b7834206da0e7c1a3039d1d663a78758837306840dc41bb834206ea212c40f0849109e207842690430d647e241d1834607420e6c1a3039908560f5821488871044221443f882210fa406c82110191f4641087d08f8b20843e248139116204a426c88b10c52106445884c9037222c420478d90361e323d7c81b0f5d1e7640d879c8f1722143c5483f913e20fa3eec89f0fb91fee45587fa8fb722ac3ed487d916a21f2408c8b510211e1645a87848f4322d43d0483b916a20ea40ac8bf102903ee45f80fa812722fc0494803917e200a3eac89b0fa9215645288548f4722bc3d1400d915a003236ec8a30db921f645086dc8bb322442ec487b911e17622aec8830ab921e643e855c902f21fc2ae481590f21572409c8810ab9204643d855c871f205c1c747b190260e3a3cfc815071d1e16408838e81f71ec407d40938f3e024a006c78500191e2e3c5800c8f1b1e340064ef78c4a019c24e84409dcb06a486c44fd80c213f2112c1ef04493b4e0f6907e9cdf07bc8314e4f80ce41a270dc41b205d37ce2d690409b930f8c7e64105835a0412131c1f104c508860f78220843f07bc10f4475883611d20dfc1a9037d07060d481c0838f06a40e3420b83da082a104c1ed041108160f68204840f07b4103421d83de087221ac41708690bc60f982f0899b1074266420383da080a0eac1ab03a9074e0d581d29a1701dc805489980ee42b2449c3ed20850cde03d8ff8823701840338de880c7018c787811b00ce0cdc76947d986f20ef41bd451b805617a4110429782b600aa031c89300c6114478d40f981b600aa031c06301f21d2c39b87411dee3c9479185212045018e07c80631dee224c727829700ca3c3c22890de852f018c44c429185220e5414b40638a36224c0318f1b1c9e01942288f0e8a37224c031851b1e35018e4498063056a42e2031ce4f1da6018c85042b78aba0e3c15b888080c7018c3ec4899a1a21f66449851b88a2046a19bc89301f2372477b82b521350af61f48fb0856f222c40b422380da07bc8318633056e0af4111411b81f2046c3a28f1a856b01b46cc411b823603e46e48ef711323c9415a909e860f206c3ec42b59126064402084f106261b7c84e81411f7a43140148027079e16742ed85dd028d088e1118157866e0e9208dc11b1da603e41198ee4823742bc07c889300da366479290c1112642bc0ca806d1b323c940f78e1b01f23c3c30f8d0b0e5a3c8c22b8f070a36393c07b850d02ae4254193821d06f20dec1de830707c60e9473782b50235146e449806d1b3206540f78f0f067a087411186331e4237cc28d902c9be70a640bd81c901c637cc27e84a11066424406c50df8e963c6a435c55d10d6144a805c1ef069a402a866c1ef044a074a865c29902f6072406c50c983de0cfc31b821ea1831cdc78d482f905e22b43cb80809b3307bc6cc485d916a21727e1cfc3080142868508f1aa17b01ec7fd442b881e10aa449c8931dc941be03b81ef069a41ba857c0f90e8e3bda850c74501f13fa60f78fe8a00f1574435c86b115621f27f4c33d1fd13f6e03a8ffc9e3b0ef42034d998c6e4302449c8931b3137263a380f8947310b42a648998e6203e2449c24b01f1209607b815889d713ac2b9480f8b2613ea3ebc8af11251e9e45687a68f73229444c466784e217fc23f86668f6b008407247b38b62173a3d5c00b02a90bfe45f880f071d03e607c82ff00de366403d90cc85ff03e478e8f0f05fe01b476980691be63b94150862500d6393c737845b21c23c6a3b3c3e7080d175e26a803b02310bfe07c82ff1da6432c6cc45018c0a191c366868c89fb1884250844089e717b435842ff80e603c207cc5d71b323c7422980f8849f07bc7f441d989fa1584280411b839637ca08bc5b30b9d03e678e85d71b323c3c85784591e0e116c78d808f03b203e48568ed30c4a019c6e48037082203bc864837906f60bcc1de8117062642f47918443214614aa08bce6f0c4a019c6e480370822342c70d81bf09aa06cc08d8a390f6a083c44d8a35106a038c221850302f503e678e85d71b323c3c85784591e0e07646e480370116023c22d8f1b0822342c72780650a0e03e43128443106220d4457889b104a1ecc3dc852b1e4639bc08b8e1b06260de41be832702b203d40a1813d09e63f6a08bc03701ee13540d9811681f33c3c78d8e4f0a0e019478e85d706ae104476981ef0c5a088c193833f1e4a14a48498835049e1cbc44d87dd1e461ee444f81590ffa03e407b82ff1c360c4c54741d99e1e42bc04784591e0e116c78d8d0b01ce3b947378df300c2437c76986250542438472787670fae0de41bd82f30f56386c07e900702fa16dc1f281d88f570184208803b09aa14ac79190a1088620c44178833115e22b445287b310e61eac08c811b0a72002c0ee80d2a143140c2828f25105718a443a47d78c4a07ac1938341042a3c943ec90a121511d9e31281eb1be601842088d0b1056208c44288ad0fae20bc10a9069088642a419384a10a063c94790817b0ed21d9c0ec50e180c2)) (q (ReplayFast.packedGroup 6 0x6447848ee71ca23ca46fc84790d861e9c42884b48323018424e85c30e923b7c7798efd1f6211e425b40f78532018c24e82c7072a100c07b8ef91dce39441fc81cb16b103de24e85c3032203dc30288331e1e190a0f1c329000a116c22c806300c212740f190f90ba63c247978ee71e52188c23c86c3212611022e9d0f90b861d247818edf1de63bf485484790d8642e441941e381aa0ca4002845b00da18b4863822107d20a640318061093a0b1c1ca840303c63cac77386210d7a13f441987b90d41078e2e181e31e063b7c77f90a90d7a22fa0f1c73b1de20fe40478aa6832312742e180f71066424442a8df90972395c35a8e5481ef018427e843f0a0e395a002c0630652018424e80d500da174c22b88af1df63c2c77483f90e6a3cd431b8d0b0442431c7298fbd05320c9c06c87a90f5a42447f583250faa20cc0aa81e3088203d400280f70362175470e842b0082064486848af81aa01b419480631c8a38dc4574e45893a018430f84411066424431b8d0b04420a646fc8e371c8d22be76f87391de1174e031849d21d622bc2e186371a16088414c8e451df63ba41fc85d29c8b187c3a590e11c9138de030849d0b8e3c1a455cee90e8e3b7a44dcf07113522160308ef11c8e37e486d88808ba7394c7de8df903ce1f543d644f589ea10d2194c0d5065222ac4428e37056a1cc478c4013832a01b419e821d02fa05ec1bd87d907c600840098fa10ba6157c2d980ef1f26153406384cf08ee43bc2154e378e8e3bd270ac64f012f025c131488581aa11443a38ef9056a1cc4797432981aa0ca410a8f13011e427c3168e6d00da226415a8e4d110a072c8058a5a9bf3017487b48ab91563c4c22d8f10915711442298f268237046c739489b8e961cdc76f82b51de10ca631d852f042a438c22e421581aa01b47fd411ba1ca1cdc15a8e7a81ab03546f4811b1bea37ac22d8214860f14d4569411b80c603546f48deb060e37c419486250236378c2e18f2111461d146fb84591bde43e46fc84790bfe12ec42988511fd63a14212853308850ca636386c30d7a37dc6fc90f91bf50c1e6f58453042b08cc6fb40d591560184031849d011e08547658e6501aa3b5c22d84591daa3b3c2e183070972214c4288feb1d0a110427e843f0baa3b6c29990f9084a11e476c430780c61b0c35e8ed921f23b6a06ace6500c2127430f86c7088220c44198feb2122215425c85bb0b863b5422b8ecf0bf61534267842b000600ec06a8e15039242b4722421580c622ac030849d011e189477b8833106e42441838f0508b6116472782a101b2226c78a82151ce2072c728421580c23bdc41b83070c4a0a8410a8327093a20cc848889b01b2035c001885510623fac295882b0972170c1948e3690571b0c35e8e771e2e43e40e58e7486530ca44154f17a1f2395273bce770396395a78ace6b0396392a727cef7106e0c1c4198855212212747338ee71dc2170c72784b908f21acc7758f1521d2391a78ac62500c2226c14c82a71dda189c85f4f059156018c77b8837060e20cc848862500c212740478f050542036444d82331f793c1645580631cce3ba477b883310aa127436290f09137226c06c4ed19ff222d270cc5ff012200dc13880ab1fea10a2455c8ab1da243b422990e69157023c0318f2308b6114c7e68e6d1dc60a844558e4d0396174479848ab811e3c8c22d84531dc611640358f051e22018c7e68fff1e2e43e478a84790d8617fc25d88531fd6109429984d515a222ac70c4fff80c63f348668f051e22018c7e68e1909aa2b0c55f858b0e1e159c27c4f3194ba41a453f4f239e623c8c2288ee704663c9a798c05f00c614bc81190e308ba01bc7988e7d0b863ffc7748fbd054203643d687a70faa21440f382dd09713ffe11987371ffe3bc2811c8a121be018c0478f311cfa170c81190fd02f60dec1f28fa10b662b0a87ec34121f71ccc79a502384661cdc3a08ef120463bba44dc1c91136085287cc6270c0a1b3432150f783960362415ce7b105639e287ac4cf0b761532798c06f1e6143ce23c9054a1e3171c25c50ef9ff212d2876ced108a23b52875cf270e8e3be2798c49f1e623ff439b86350c623ce2874c5071581439e3a28ed6a1cb39cc3a58e68a1c7113486fc7451e25393e727905f0965436626a8426a1a3133c09f50cd91562b0a862c5f9115143061f683a4a173215425d50af872a0712856c06b20ed0ce619c817ca1470c4c27b50a19bda1d246fa509f8e923bd284ec7491dbd426e1f990978b723e8284ac58d09193cc624f8ffd0c623cc2849d05f096941fe1658ee2824f049c08248b5806e22d242cc60108551ebe77385091de112de36180d9096e1ebc42c506987de074a831c1d307d60fbc10e504987823e4a821c3e503a5410672885051cb140f617681049143228477d8ecd04663b7a817c0370c3e22d4806d0a30885402e28385091e313fe642a88269f9b3c442e18e6c9e2f127c24e8f16915f22bc78187371df53f1668485729f7b394c0e58e729c8b39140e58e649f6339240e58e689f5311ec2144f25885217542204f239e263b441198ee29e1f1acc7874f21917e393a78dc61f08813c3e42a84b89e0f187c3638441117f417c25c48b588f6415218bc31709ed22be39d874b1e6922b6056802a915703f483b817d07d622962d98fa09147) (ReplayFast.packedGroup 6 0x37f617082fe9bf70ec42bf80a91bf3044c0dd4df781c622926facc511be3151c2c585cc9bdf0f9c7fb4ded8fea213a6f1c83f0f81378630a82049bbf02ec0e2436d87c20db47cc4ddd809a080a6e1c1490e2a0d4a6bfc60b040922be10282030bb6003c11048a38b2207122e9c3e10ba5227e0c190769137182c42cc043040d20960388fa28f6b1e9c1d2415980e605620c0c0710f6a06023cfc2af0fe21e7a24bc04901e5085626d885881a7209410a80d501a63d5a06ac07301a9034e06984971b8522162f68710906b0bfc3ef827a89e7179c279482b9fc2144a361c04d0d85209606980f08fa701dc8154319809a185418c82088f732b142558ad68f5b21a428747ab8132386a3d4c26307491e9e32782628e6317b42ee87108da7014435a46c7890a20fc40b46c38c160c3c10446018c0610a227ec6031f511246237865086530b9c1a942159f1a034c6e18329042a37740248490842b18047c5802d01a6370c7b28231048e08f47ab8f711e6e2264028804d1cc23df4719805701021e647f58f8701a6370c27e8f811f0e113c23d82151f1118060698dc304963d9227ec62100b600bc24d882f08810ca60698dc30652124679b823d1ec90ca60698dc309223dc41948f57092f08c47b2449181a6370c1238f6486533e347b280d31b8635fc1258f8b0c161ad4104805500f601cc1878f811c1238cc018882f09f9034e6bf8f6501a612447b88329007e116c7c5823f04663cdc7ab84eb0446125a275c30b0d85125e06984511f020ca42488f71032a3d9422d8f8b01ce38247c3849d0d8e1b4c56243299f0e034c22b8ddd092e39847be803708f6034c7b2845108b63e047c580650d8e08cc1948f57093612740368f8d01aa382224bcddd09223dc40698f6500d6115c7be845108b63e047c38f8b08f622d4363882710aa08cc25a8f570936127419e8f8d02b23822248c0d308b613aa15ec4e1049f217c43c41e58c2a0822069cd7f1f12034c79b804303ca01bc3988f8b092e3d5c12784910c72088415e860089231cc47c580d31e6e010c7c484910411125e39884971f151ce61e28fc68e63114c0f2472d82be041238cc04300da1ad20f2c1e51f0d180610384918c2a12420f2cf8103ca02140698f3700863d946bf845d0d6a182c7ab8209040e0f14300822f1ee118060f28f7d011e034c79b8f8908160c3c7c78e3303b2136c300803b0e5a208c7428ef71c12039c76281bf20a637720f2c4591f16034c79b8f890e823e3c3a5840b1ee1034e7b280d308b208fc7c540d38e3239847be8ec51eca089c7ab806d047e3e2c31690c7064e088414c823b1ee200f43018f8701a63824073808f0e61034e7c485c30396034c3e9882303ca1cb4215852b036238cc2678f8f031e42c2069c05d0f4e1edc3d580d28e633df40fa8f651bba0a4415f826d08f6299238cc7191ec91cb626a842a8e3308fc113823b1f163d5c44c8f708d870a1c10146b58c5a182c350d0c70442082415e82068c2f185c10445d58c2e081a277c043040513ae3a38f8a892f3e2411682371e6e3dc420584918e823e3a192c805065d0afe2488563092d085601d90d882b30afc319900881f303f407c907681ab0afc44f401389de13aa001c00301aa018c10a8df1011e004c6f080650baa37d428386a1056a37f44408835064a05644518ac082b3327403686330446431c19388251bbe010418680ef037a056407a813c8d43000c85085d581aa000c22d8df70baa37b415a87311bf91756001845b0e8e37da009c003042a37c406a806d00c6342c6fe85d51bea116c6fb80130c66431c19e87391bd9004e001806301aa08546f885d51bea116c6fb84571bde17ec6858dfd00da37ec45186b90e7237b419e90191bbe00ec00945d59a1637f46f185d51bee226439d8dec8bab342c6fe85050b86188c03685d50c66431c6f5833d049237b22eacdfb11461ae445f843c8ba70dc420144b78f8a06e2142c2850c96025a1fcc03708f60ca213ec27d0fca1e7a194c4b510a621447f58e851e490bbe03084fd054a43720f1c6c70d723bb20c8c2e70635046e31b822081b30bbc836400584c217da001c0d500c60ca400282b5000639ec06c845b0e6639c206cc49d00c20ad473d8623088220c47f58e7302361cb47388e7908ae065473585fb1cce3c1c2dd854d099e13c4215803b1c15000e06a8005056a0ca40308063093a01b4001845b0c5a22641108299110a03644198441087e1c6482085071e5d0366036862d04420a6444c909110aa078c06c85c3105612e2001c06301aa001415a832900c21274036819108ae06541fc86331cde431c14c833d110a000c220843f0c3e1c6479a400380c2127441888331fd642446fc80d71ca6392c0018f070bf643d421543f980c6018424e84b71de23ce427e82a5106642441fc8df91cb112de030849d0c461104419909107f2418c07b8e471cae0a947298623088220cc3dc86c70d410fe619e90cb0439064603180050652018424e80d503223c9c773861f088220cc84881e305320a947378f2a83c737e406c8e510392062419e817a8323018c06a8005056a0ca4030849d0b86226c87d40f7839614345b54005800a39a407b845b0e9239c207bce690e8e39ca002c0630652127406a806d000a116c31684590442431c14c83e903c6342c83180f721f2))) (q (q (ReplayFast.packedGroup 6 0x13fc26d8925036633ca25acc99191d002601b84b507f2214c00487a30155326624d8c98a2831af424d84b49a87091c6a1513f858644ba89ec62d0c8544ee5c88af103ba2ce2899c397073a101a894c5ed0d210bbe04884a105dd428e0d681a9009a04fa830c64720c934ae0d481ab1967231446581db11bd23a629781ad0aca15bc0d78d2b110232cc27c84d511da23a40154881835a06a42b2856f027e428c09e433d867a44a43a28d32867b44a46998c8b035634c489990611a5a187c4408c7d008a010c6958d01048608b46948d151a5e065415a88b5067a34f44118cc71d0a01942868442910300b4126823900b634a468a8d991a7a44ec0c68880a277016c01681ab067a2206663882f905e2202830d133005a44a46998c8b2276418463e513b88a234c2830c1ad035e09141268d011a52405c89b8d2b1a5e418445a513983fa0a3289bc05b00b2015c6968d151fd2331a899d1291a6606b40d79133005607b40f791359a0208b468a51339a5e44a46998c8b0ae206a42b281ab082e34ac247847b1236250c36288b5104e215423d8ce103ba12ea371c1ad035e1b8a894ce19211f43e464f4f678bca1a4270cd129011603ca692c47f1c310cf619e908e995711fc21448958c5a0882333c667112a3d9c2144c9f8ad60e743b842a385460a941508d24854715c42b585650ade327c1518caaa25f06bc0d580e4a2530e5c1d182930ae215948948d35191644bc2498d0104e644c423e8d2ea25f0e5c1d18293225706b40d79132a25344ac1cb83a3052606b40d7912904de09c48998c86a25344ac1cb83a3052615c42b29129092a44bc8985133840e07b42f0802aa26306b40d7896712d200aa897d12f08fa11e4646512f992211fc6a65129872e0e8c1499129035a06bc80b8cffa25a116463dccff044e08f463d4cff99fe08c463c512da25a08fc1198cfea25b34341138d20a2570e5c1d18293225206b40d78d23225600ac0f6912ca2570e5c1d182932252348c895912d844e343a895c5e1040d44a62b881ad0aca06bc0f7802b082e178424a9129192e44ac1038d0ea257105c6ac826d12d211ec6b751298aca15c420b8495225215942b88417092a09bc4b4912b191a11e4648512b882e44aa894c5e1082e44a41388969225711fc23e8d4ca253081c643495b835a06bc4ad8959005541362ca83c92099449e1888204a24b02a40dc51238cd619dc2fb5121895615e405481b91bc6445a88fc60f0c1a13da88ec64d0ae505ce7eb804721c505be0b781730055446e12f82c6a233105c20d848ca22f15e47c551158cea19a42fb51138dfe1c142fb417587d616dc0ba81d6a223179c2ed8710a21f119c22f862b1ff944361f5816303a5442e25291098f2221b2883c5b702ca075a1bfc3eb02e2074a13fc56d0ad2149a13cc27f06fe09e2876c53d21d9231e46381df11e5441607080f0a1c7167487150fb87560b3487d51038b3a0f3c3b0510180ea14b27c7c59d1f1d43fe30a820aa1d3167487442c98b6a1dba162c2c907360b1287ec12d1dc9424e1e39092a1f7095c13d50f78cf6123287ac4bd102943c635590eaa1df16442e74fd58e4e3f52876c12d09f143ae1f88770a1d304ac87150e7817a3f5a872c58f0f65438e1e78f92a1c302f40e050df85c23c5286ec8030fed436e1b88408843f18dc10f50d98df60bf2868c4cb020943361e185d2a1970f042e950b987861d8a858c07304393f560b583529ba318f416c8fd5040642240268dd10366388a856c7fb05f542a61f38404a14316d481c509f876207dc1b48302a12704ac0df507981a237b61578ded094d41de1f18fcaa0d30edc6fd86fb0f8a22f47cc48858c1a2214346506384ae20d27eac2d91fa9414e1de8e08a083034478a502b9ffe0aba811c0770439402e3088204a01307447ffc7cf0fe53fee10782a89feb0d5c2044fd39fa60bea7eec58d0f653f36170835d05f53ef63f582ae9f6302f47ee4fa98a6e13827d1c257059e09ea7ccc6630b0a1d627c7c3cf0ec53e361e781c284cf0e1c13382fa9f1711ac2424f89897a14cc2894f878e360cba7c0c21720f13df63c5887a9ee31c843928f6d8cf219b42fb4f65811203ca7abc327041e0d8c7a48f111ed93ce61f38f37877e101a79ac37308113cc61e580bb037e0474094808320d63b6a784c58f079a16c41f687630ede1dc43388f089cab0f3472a4f2f8b1a172a794c0b71e513cae12c83f1058d3ca6057802a9e4f15a4249446990be11a426e841f091d22ee40988ba9e4b18ec3a64f2385fa3c863ca88649e33072c2534f17820e05240cc4e6d879639b278ac3dd0b56054438d81d1065e3c4e40387ca9e2318cc10f4f0f8d560fc41618f0b80e60b1a779c3cb1de53c2631781469e0f07d471b4f05898e0412781c22b1e813bfe10b80e105813bee432879506053be62d885cc9deb1f144324ef38b22377a76dc0bb037e0a4c14681291d9d3b5e2d680d103a13b3e30882089d8b0efc7044e778986149273ac293051e1d7c05b81e49ce702ec7eb4e6f841e0cb2736c0bb037d39ae23584a69cc304cc18f4e5980e600aa72bc7f1101139562c78e538cfa1d8a728c67f017e0a4a727d00f094d39362d98fa49c970f0c7044df787de37da722c323073e0a3a71bc0a1052138ce09c8f929c3b217c26e4e0987c6101a274c4e90ae5) (ReplayFast.packedGroup 6 0x24fc48381e112a105e60bc8cdf00da03dc67082a3092614020bcc0f719ca08bc67040f7811e0e8c1ce85650ade03dc0bc806900da01bc03582c1198a331c64d8ccd0466089c1508cd5198643e4361840b19b211646578cdb09fe128466484db179505e607b81ad03560a8c01f86e309261e8c22c845b1102170c0bc817706820a522e1c56f0aca13e42b585cb1982333c6648cd3195e170c82847a3923a1f4c6618cc7047e3352249c28b0f450a562b5856f08a6116c29140f781ee003c01f82a281ef02144298493029215ac2b782a301ce03dc48e845308b6149444082950006089c4748d3081ef1b8c0a483a3035a15ac1ce856f035e07bc6cc822100560b1c20c852d000603dc11f90f9124103de2b581490ade14b40d58d2f194234b469e80f719c124862b581490ade14b40d58d6d1ac2329c67b8d7b01ef127407b48538926256442981ef124125660368920928714345e6491da25a2472490c45919fe247689a8d3289271844249820689ab18bc35844938516021415142958ade159427c856b0292149468f8d1b1a3232c428384d51591022e6b7849301160a546878d3508b208fc6bb4493892603c2045c2950aca15c424684930116325c07883a3072e06a40d7803f051e031a249cd35052a343c0458c9701ce08f464042958116325c14a8d231a6a124c07389208927022c64b81af009206b42498d3503da00ac20c8d65052a348c1d1839d19520b0464944938926335c4a18d348927124c14a814912b2247465449599a6a01a464082950462348a4a1c2951a4601ac490c23119012476064808500f9124e0378c81052a24746914295852a01cc03680f0852b0a540d781ad03da022c64b8049005610640d58d65195212744a381a9124217843718209218e33e40ed836d138d0a560458c97035e01240d481ad03da00ac20c8d650bc21b8c0d58cf901aa08246be90c7093624841b68942811702840458ca909260a54640891d846234d208cc6f50231124e691807305450a560458ca901422562045c1ad035e261464089891a460a5424e8d65083201bc2298d77011600ac0f6822d1a1d0a564c28c81010a261464085710aca028424981ad035206bc14a8d5908f6278c4c3429581420e8c0d68397035206bc4299017123a278c14a80a912d526264c28c81014201b470c498793ca2c740158cf9008206cc65f498580fe032405080ea92b301a470c4925801e0392463cff90851149e0ee8b56896b01cc072433d835a06bc045808f005606ac46388da85bb0b7468a824b1a410b7611882391a650a8e15182dd01aa03ba16ec2dd01e60a8c0f78c91035a06a40d7808b011e1b8c01590c7118a33cc0d681a9036632f409e836d1a550b7619e80f30546249429381ef10a638640d681a9035e06ac4c2861100860824371802b218e10641b682dd130e11ec25a89591909261e20c81a90356261c67489599242250e4a381db138d0b7620c85710aca123c0d481ab1236250c4e181db05ba25624c2c0f3054624942b8856503de214c2478e1907460e5c146808b1309261e6a4849b1ab526160d681af005617842f786d70d19149e13287a30a4e26223d1c0432255149e0f7856b0ade26143d1863916fa09b468682491a063fa46cc8ffd08a2149a4c2c853130e26145becc87047e32524c2c26d08f634346888ed1228124962b8856501e60a8c0f78853091e0cf4899892513092626648826d00c5261e6418c8c924b06b42b58565035e022c22d802b0b960b5c4924985854603cc2b8856503de214c247833d035a15ac0d784530116023c22d802b0b9644cc49282dd1a5625666798c8519de33ec6748009893611ec004492592b206ac4e1893f138e27540ee892492b306a40d5891b120e24b4490891703be24962558cf28a03337411d8ce48547140415147a38ae215ac2b2856f191e09b47e242a38746249419e8e19073a0b043d182a3225a243632390ba8f470cf44c4839d07460b044c38397124a0a3407981a90f462564486826d015234244c2844d20ad1e8e07987a310a706b40d78417008a00aa3d1c7a3130e03cc2b881ad0aca06bc2478853011600aa4c4c92513120cf24c3c925067a261c4c4cc89044e321a4c3c39d074614041608571130e0e5c492828d0f4603cc19e856519fe123c4c4847b011606b40d7802b2262278c136849d193926266838ca31a3209b424e82a116f91406492833d131244b470c83970746249414680f30a02116482b498987460e7489f4987930e0e5c1d18925051a38642b88565082e123c19e839d225e26241614c8384da341a4c3c397074624941468e190ae2159420b848f0f460cf41ce82c11906261c15189898a0244b24c3c987131211ec24e8ca2990732246418c93893a0a844c449258f4606bc0d690170ae2159424781ed01e6010c015833d1c322494644808f1926116c1198c94992732142b585651926172c2e188f6924b06bc0d681ed008600ac80b86111932346402181a90aca15bc6748cbb08163574104830f196e13fc0d989250466135c6aa845b1aa132ee1178d3e993311ec04788e290a71064079839703520e740d58c8f1a9211ec48d894319de06cc0ed8cbb11c6270c0c784028f47347464880f3067a06b40d485650ade06bc1198227045e35b40318d4103da405c02186c3081600ac6a68cbd1ae6)) (q (ReplayFast.packedGroup 6 0x442e3bc8ad88f4f0f9c78e409b81361e9a687c59d03523e3c7f48647208d27be17383eb1a1d27ae4f589ef005543b618d8615063d32fe65f8c48a1770ee413d9085a10a1d6264cc2e7193142a608390e299f70c743088cfaa14734b413d5097841a0d42848c21304223df26aecd5d04e9423e12b82749abb041c6ae508d8b523fc44338557894e155c289506587ca3f2a82bc779166540de38d84bd0a6605442894e33841e38ca121c2431e813ece3e28fb29da73b4c1a9502b8c1a1b3e30386ce9b0b1a8c6c24f878b723efa313c6271f0d3f5638d8f03897a250e2d58942848b09147748f031b6909167ea8239048a3b2a80bc06900da0b027c0c1671f010c261cf8309051d3fa685590470b7218bc6bd4fa986d62ab2182c3c5060a3ea27eacd95045a36827e2c017005204fa7e1c3c50e0a1a0c3af4d33841e0d8c6994fc1848e092c1188f489b4b08bc6d24fad87763eb27dec5b521d53ed6173834e9f6722f43ac4fa985060e927ccc1d700e23e827c8c70b06393e1e31487729e63083c1b18f3a9e4f0e7c1464f0b8e160c8a769c63700e60882768c8030f75396634a877082fb01ac0be4e3386c634d270ccf11043e1db2701c06d023537fe03690c699d30fc467441398b2e04e26f2c77917b11ade2dc83f30d6d35ce6b98c1e9bbf1c9c3b94d87875a0eac5794d858cd61242674c6af0d5a33a26c1c65304f535f633f82909af31de46bc4d7b9f7e051a6bcc77f18ed35de33d87889ae7083c5ec4d6f809613e26b6c06900e206626b2c18d03ad35860b484450a5135760fa83209ab707cc6774d598abe3c9a14bc161052d355638a90aa99c3095c6704d5182b63c126a6c1510b5610047cf81cc9a57200c3f5820f06be34aa6a4c53d098642326a1c697186535060d682e91f5d34fe4498c409a7b14742a64d359c0642c479d4d339bca42c473f4d31841e39fa697d0fb1a5b1f943e04d2b9cde34a61c382a89a4701dc1104d218b723e9268fc59f0ae504d6385831e8247048c09a802a9a3b1c2c1904d1b86c22a7a68cc42d057d1ade35b8073212d345640e8d119f3a37cc6324d0f863e0c7485183a49a1b028441b4005873e0e541d180049a132b440a88a5c9a0f047c0154d0383ae3f040be4cff85d61ba267dc31d063e01341034cf992e225d42fb4a1f943e288c2fb4cf78cb62e5a679c5850b122c7a677c2e9005533a61e28faf1f920bac2fb488d8b2610b444684f699cb37cc1ef902a99c33ef43dd4cdf9f3a073a651c725194533761618cd7058d28e62308a3908c900167e480050749336e1ec83d516a5334e1eb8cd299b301cc6cc4cd780e6431a66ac6ab208d334e1ea8bb4999f0bac1d24ccd8bbe176c3944cc9874a3f2412e85f6998f07fc1484cc5809610d2661c02102f9330637285f6997f1dd46234cbd80da087265dc259078a02447d9828c996f026c1314cb1860a0e92657c695195316e41f98772827304e40e34ca78d5e17da651c7210bed26162cb898499431de45f54c9d8d5a124264dc695208d32661f583a4992f09743284c9582923e1a649c42d1f2131ee1e38c7a992305442d581cc911b15b424646f18de22232647c81b0fcd1a9635286a90bed32364b58f3096fb2c745be4c8b876e4482644c5771f51099e1d88266923b168c48e4c8780b6110243ec3ed1fa913f626190ec867312ac88b4035806a13f20d2c101067103ee0d280fa8dbb1d4436e41a78ea221f2049c1a701251e860d387a0990b0edc4f14837877620da300c03d0c01320e30a912699030f0c85442158076085244fc06b113d31fe1dc8f9898fb0f2c6ef4c7b8b2e38ca63cc58f1df113ae02484ea914b0f944524bcd8782070a27ac61309e9175602885d4979701447694b7d8b72411c8558fa50c5e1ca258ec3e5220d278e2c391249313161c7e19124930f16cc2a385cc930b3e4c0e28095024905fe2d8817e92d702ec8494959817a43f24a1d037039924861e381c2923b14c47da48e988d615fc2ae488182c60fac1a7485385860b1c04a8e58906f16240dc47d38b360712343c6870f111e8e1f886ab0ed90f4e2d6876f0ed60f4c34a8e4f039d0cce1f981d286630ccc1c18330844b08940eb438987160e2440b46e38b5212f488585108b971844144820689eb013c27a456f9b0a089c6c1452d9bd637fc1158d868a0301c4072440383b630a216ec1e103be28c206bc1dd14750246045807ba11e024416e80d702f20a8c03d802fa11e024406b81790546140416e807300ee0e8c2b5839d0ade172c1258d6119aa329c371802f08060b1c6bc852d1af60a944a146e39ac212746b645cba11e024416e80d702f20a8c0398d2d1942172c24e8d2e81af035c69982451a01035e125823d1a190246847808501e631f463f8179047e31e2017c647211e0e842b782dd0a02172c125823d1ac2329c686805b0c2205e41518c95003e003c017809120ca082418886e921920a6406b90910f3602022e5d08f0a0234b46999137048a187c680844102f220dc645879d0b8700bc04045018a0209341258d288a03350c6994179809205e2201c3a3073a43247858d98867b31ec68a8d01045631f207bc04701d5021604280f682f31844145820681ef05e41ce80f7072e100c2b585650b9e06a419e8493094312840ed81df1259128648b81dd13a9124e0d481ab052b) (ReplayFast.packedGroup 6 0x3822655c7071cc100de2ff80368a1332ac71e85091d6932ae28385051c850a5625082948faf018424e8f1a806f00dc65546f19fce1722332c7d70de21992448c0d7112117f62fe84d308f21092463c4790bfe231c25d51d387861d828e8c13f1f9605128c3c3c1037d000623c85ff0882000421440f7808203da7a5c67f0da93bf62d983e503ad079618881e48ccf401c28b447f88fe00dc33341558396055276ccdf70d6136f68c38bfa9b572aec53780a9148d367676c8d9d1b7a08a46d54ed99dfa090411a8ed89dfb3bf41158f4aa39f164c27b51cd909617228e5c3c30ebd3986173836f1cc147261e18d76a38f0fc43b651c5a32207dc03144918cde12428e1c6810e061d9281bc5ab206d131e1d684c6a3330f748cc512b878241d26a8c1211aa132761308c9c99e715ec67949878b16261a867c3bf20e13d66303913c87470e8c0488653072e0a4a429d12b10a53d5e14c8f569db70f2c76d40f980e203e27a3c40f219d26261db89889b53366c6d448cb919607744624f3d876e06e2483c5bb120d131e1db84c69b6b07f46da4db98032003c063451b83de146a6d8cc851709132e08f84ca920f128449f81e1120d36966d28f47046236e26d2c2471b4933166d88f3d046a3d62245c48b198947061db81b6a37f0f243b24fc183da3f028dec59d0ec9131e1dd8b9482730f1c09c4127898e049a860c2eb218132660d58c98a26f19f489b423780960762091c1231f2508be1178236a2530eb40dc4fc183e20a3a396c5790aee3092265c4cb0e592dbe29a853716dd0c261e283089b770edc16b89889b670f2488987649b533b9c79f822b1b6508be7e0822f046609246d1422f9f8236a41178dba9dab16642464da78bbe44a218ec3c71ab60c7c18e81ed0245366e76a8da7044e366a76ac23d04623b528ddc59b0919089631b906f044946e659c8c8515c946de05c802a85d30b9c1f6834e824f0ba409348598c222162396c2e90e593d9e2ed8f66a34f15ec2be857916454306380906c89db0e6483644e989da13a2664c3c5199139166068c911889341e0238d0695cf031c079452795ce149c5874ae783be078457342dd878a391206bc2dd01ae0b745294cc58c1e331259bcb37234d36d609780529b4304dc0e64cb18a6a14dc564430b861632c2187c2e7218109360cc830f033908de11b8f3b1e8209346d04237a36e36d411b8daea36f08e411a8f5ca36b14d429b8c38a36701c40398fb4a36302a43798fb2a35f15ec2bc8c2ca35b0f1c0d48cef9f9233bc1d24f9183da07cc7c847d3817a1f4a7c8c5f50bc63e428d5c6f32353198c85d51a796820b2c59c51a587aa0cb2737c3db1cdd314e2bd85790aee314a8d1c53715512cde16882d7166d04d68768134a343168c2874cc38032330a8cfc5f30bd21ca28cec59718f9466e85b8c90a33316ac0a881d0a32f17cc2f0871093c702a432e89e2a3270b2c8c9519585260134767519384ae0aaa8c8c5d52016422415f518f8b2a40fc3b0514f8226453c8a8516b8df245aa684cd09153d46163bf89d4a2d346148b48bfca30b1bd48c244fd8b2e13f2080c10107491ed601082ed0f69458e8b18bfc9a1f0fcc0d483cf1f92343a8c6c0c1025206fa080c3470201462e0c481d6998316d43b847459f7e33042b94553a0e61dba178cee70e8a3ba2080c1010dce0bc217ac2e10766068412b83db055e1e7c3f687ef0aa61ef43f08807037609d417a832e9e270f747894df98766160c6fc51898342068c57540c38b3604a4061518783ee2e9a8c2c6f317e9460e6f0900b0ebd46063258cb69ccf07dc733517f85c245aa8bec3a905f9030e06181c0a2f72ebc1ac8bb4a2f3219c288517784ae0ec43c25175878241c289ac3b50eb105ce87181730285425e3e487cd0f0a1fc416f9097055133de67b8c5b1752197463b4cf7a26a196467b5135a26a2e9a8b9c595187545c61e683a4a2df184c388516d8ef22ff28b5c3b3229245427f4c3f303563f243b186711fd113162628728a2d31be46364dfd87b637f284cc7272131459e17082faa2cb1bd47d94687879a1a1a8b1c359183d4586375875ea293044c8a4515f85da0d4a8aec67b0eb942b613582fe8f6342b43d8515b955a377e3bf8ad68def0fb46ef46ef8dde1bdc2ec515982261be417e4d2d86ce10024f1cfa31a5a278a769c20d01920b0215cc3a501370ae404d44d5a08e42ac7ca84d482130424087878c910344340b18ed31101455e17683a48563182c10442ad85620e1415651558c0e190c2f3870ca2a7182c1485001a00215b482250d9822643628a8c3b30b06044c0db4c9187ba324230bc21f1e221dca028c0510c2d453e3df87fb05f13c4e0a885ab065e3c4c0e6514d8ff61f2a8a5c6070e190d968a58bdf06ca30228a5c35b06be2faa8a4cfd905f93ece2c483bb1f6620da8a3c293051e079602481e4a28b42dc6425143879235da8a0c3ab04ed329e3568ca6a27f1c6c7c44cfb879233ec3b2513787921c1c2ca8764840f081c021831a9a37346c55651358cc63162899c5ed0bca1ca2898c42d09fd44be29d84c3200310b4800512d8c6e1ca2895c1f103de0b0a893c5b50ee54496789832a840f0c6c8768206a243130c29d8593085a13da0b8c17102da00aa88bc63300ee0b02319c2c7058218cc8634cbf9af232fa80ac5932029)))) (q (q (q (ReplayFast.packedGroup 6 0x14bc10591c900c6124c2e488890f7a23dc4cf895f190a244247bc1f7119d23c63d384b689e312dc1f38ff70e6a157c2ca8593207243c434a88cb09e223c239ac3e71fee005c01281ab14063e1c2dc90cf12ea10242c980c701e6462c1bc44b7896e24fc1f985b92156075c46f81630e6912de47b899b132207244e385bb096e41341e489c323ba14bc4ab855f0b6a1d8c2a686530cfa3eac4b28917120e322a4cdc57b0af2278425b89c29323477447388f71336178400b852f12ae157c104806303ee1a7c4b249578392271c2d288e721e2478c4c18907026f04dc6f949478cf63e3a4a1c419083a14bc65885b50a49246e2d285a7128d04de09b85c891cf239c4ab891b21b612dc4a1497587da16e40eb90ab0682102248dc91b11cd255e473891b239224b44a1c777120524b600f85f3004a3f9c04780f10a862df48cf87a301c9246e25b88f78eee2782478c77712ad239e47383e711ee23c447148f791ce0f9c2558ff30eee2822478cff7002e00940478f3715cd239e8ef89c291a3028479e44f18b4e238c46888e7094337cc23580d10956393a249c57d0af2246a1c2c53511e10a567f38378814b02944c889d4814b0a5405291e4852b16e447b81739f4a1cd485540a5814a26ac1fa8385052a43a447b40a5a3ca0bcc00b85e1014a39cc105897506ce0fd416b81f702e63f9c1be8ede82e7438c1e782f30052124c0b984f12205124e17981c30326283c8cb86f91e0102961c288f707ea128424982950b7202923c3c583028b1be47dd40a585e6029401480171f4a3efc4dd87350b2a283c8cb81450df238d438d90a702ca2862383c3cd0cfa1d7a34fc3cd1ca50e1647b869f070a16741e78fab0386465c88143858d3e1e1c1c284b78b3243da1c2c0a50052005c1c289ab096e283c8cb81450df2384225bc5491fcd0e1634f8707070a283c09984b6870b24b400b8029004a007c4f585870f0e1a7c2f785e90bc217cc1c28cf90cfa02944a189d5075a06dc3df885f1fce1a7c2a18a1922c23eea1c2c92d002e00a4012801f13d63f9c05480a5128627541d68587036e1ef440f87bf10be1f043f2869f0a8628647dd82d706d61bac200875f070a360a6dfd1511dea138234fc9910d3d339612b8ce381a23392511c3691cd126464a18def12591e1e4c8892d0bde17843c38f8f13ff39cc4ff47878f0e288a514c4ad1f1527fe873868c9323288c8c28943945210244ff8991128606c467185f30bc217a42f78a1f014a190c169863d1c45338e2f985e10bd217bc50f89910052007c00b813d031e0824110864305a60912514c409128606c40148017145204f40c98fe69453338c4ff8943135602942f485e1003e005c1048221145236347128e21044e387a6c6c5e10be61c3438885950cfa42e2671c40913fe250c0d88ce29453105c20e86eb0dea1be45148115141d338e2f08017041625d44c889ab014a17a4014801f044207dc1658ecb1c2e083c09e8371137527fe1f189430bc2005c7628409080e25d41058395078628a467189ff1a8f038c84d4ce387c617bc2f485e10be60dc466e87750d56287a4ffc943135606c40528029002e04f48ec8e0b1c1a09b4137916492a31aac16349439e6a23da460c67d1f1d1e1e3ba8a28838f0f3c0e340a5814a23da383c3c9077a1a7e8f38a28836b00a400f83410d3d02967f381b5014a47b40838707052a063485347358bd217cc394846d87e6441a0dad1ed13aa0dac08381b5081b023c0cb41b5814a041c7f391ed0e0e24b40da81a1052a14bc46085e9083210342f984170292062c0b1816513761ca450c871b1a8e3dac6df8f6900b600cc04087990a92283c4ff810b097a16a43c3851308da401a383d1e913a9136e047846089b3166c87044b7882e107438381158b2a13fa052d1ed13aa3f9c2978107022a023c0cb81490a86152450c8a0f097a02941b089bb02c625441ec8735128502967f391ed13aa0454083808f0a8628642a48a0f097a23042f08419081a17cc20b8ce31d32339c74d8d8d0076136c26c805b01023a9c3cc87970f361c2c7f58e8510aa438c49683ad02161e1c7208ea11e3641542d488e9014a12da720c9d51d3a1dfc20c8e9b082e3a6425c88c709363a8c87c8ea4822b17a408a89ab003e0dbc86389bb1fce06542f9854314321ca438d8d919d12364c417c2311d2d04567f38195031a178420c801f002e17cc1798549141e1c4437c81151b223acc7208209105e39e4764822b1b323a1a8f7c2e106ba1c6c78951eda3d647b47f34f5186c6083c7a851ed881228a42f485e1003e005c2f9819506e60dc44d5870d218e082437a8d9f03ee3ce44ba4d9f9dde3b741188d9ea3d70f0c3b351e98ef2438c51451e78ef227528f2c7791451478e0d4859d1f7d47863be89daa3bf12ac4e34fe78832105c7f351dd8832105c7f388dea1ef106c20b90f6918b237c0ed88c492ef25dc2f485e10c8527ce0d485911b4925de20c841708b925a64b489f30cc625da4b4c6590cb625a2498c931126f1dd449b505d87c641728edc3ef220d476646588f6934b16d42b942f789b60bdc4d251d787de3e828eac58d22313f9e047845e94070fcc78e49e59fce27942588a029fcf12ac25789f29b4b16c47df4cc59b4a331219dc1dd148d055e19d81569cc3176c2f2868c905f015c4174e3d8782) (ReplayFast.packedGroup 6 0x51a47bc6470c6211fa478c2bf1796018a476c4bd0b4614422c6c58d0b9d239e0ae816707090c562d38da10b910a1e0248287062a43fa471c30f0e51237e025848b086a184c3b248258c92026423a401380262092091c01302450c76009831c919f004c66448cb802636ca462c0131ab522fe0098cee915b004c8d648a18026463a43fc0131a0d05c60098170852f004c14b48538026329a3ebc01319d1001600980048d93004c65146c180263dc2352c01313091a2e00988528bef004c83045f380263db22f7c0130d4905be009816e8263004c09845e9802644522f0c0132245149e0099112824b004c092451b80263ca2278c0131e1113a60098c8c81f3004c07c44db802641aa25bc013207d124e009887e828f004c0a3447f802617da015c0130055107645f87d68837010c104411b82360d4c10e4419a2ee207a20bc3e7224d100e116913b15e6076c59d427983ee09e21c2c013016246da1a3c013016a22b207bc01301ee00ac056813c85ef122c8b787648517004c30890608487149c5b28403163d08b611681dd03be2bc2116cadd03c22ce2114c0c919bd07a60f48603007a3df20bbc0e32219029642f883c805316c43b540138052004c05281770709004e00985d10a7e16c43b8876b07da467a112c3ed0ee106d62dc9038834b02ec146417d834a0e920b9c8a102e608ec11f82271e9105ce1168229048503161f3876c805305cc0628029014a0f9c25b41738052124a08ac5ff08fd03160148177014900a6009903a804b0f847f9401f8d221b52009c115014a27cc00940178a961742009c115014a004c8ea858d0ca60312009c0131e72106a009c017122e04540528013003e00943558983138e00a40b9893f01ca37cc3e487bd122239544f08d0d01dd05ce2d881728053045405285b1005224fc0b9c17311bd00a62e8854b1189005e20d82f70026045405285d10a961514355801f0052005c012851b1f8a05f40da8cb301ca03c422d86d9051639f20dac0130d56007c0148017004a146c08a80a50ba214fc2a2854b1caa16c435985e1083217cc20b83f32156426c0eb919f01ce06d41a38461198a1b3411282090e263674144803d118d0a267668edf0462365a112c3c5026905f60098115014a39542d886ab0ba21784014801f002e17cc01280ef054603946d280f307e642ac0b9858b03ae08947e2851d036a05f4385845b0db210744508283051227bc104441d8bc217cc38581f5064207d473e871307fe08b679d822d1eb9106e0098115014a17442f785e1003e005c01280c70546239c079869108b61b6217bc013022a029435582f708360ff41ff8f5a883716c42e8841b19660fcc85581b503ad106e2d885d1003e00940b9819501ca03c217bc013022a02943558017004a0bdc0638e551d1a1de4168899685ef004c08a80a50d5617442d8801f004a03bc07281731d1a0fcc85583fb03ae06d474e411582ee004a045c0e323ad004e00980a50116279400980a50bde17a42f0841b082e045488c848f017e1a2c4a18384822b166447840138026022c4bb82f721ca045436086c91d250bde2a588fc802725dc2f785e900263b64872811513e610746d2858b0a9623f449b89f31966475487285e1002e17cc012890311c623b432c8f390de6031c46780a90e16376a08ac5ef0bc2194c344858d018b02446d24013811625dc2f785e1018a045400989ff05ed004e0d585b907e6075c00984e885ef02948f58906822b029420d84171daa2792062c0a50bde178417b81150d16031434442f78bd2178420c841705ee476432184da822b022c20d841723762792045c97709e2246c04588cb13e6152c659408b91ee045400b841b082e009449689f31262022c84a80c69263163c47383970ec524b627888ca923713c42f785e91db2232a488c91712ca32144e148f7822a17bc2f0868b09e2439446544f187ce3fcc49688f709e20f9c08a85ef0bc200a400b802523a2254434589110b1a031c48d8dd71c5a022c0d98930922317bc2d8891092a317bc2f489439c961ac2045c5ef0bc21a2c2d8808b0b1a246c75c408b8bde1784345841b082e3efc24a808b123725a4517897d0cba27e247bc8f7123625dc009859500f642e248dc91b0b1624b647880a4923723dc2f789118bd23efc35883971c1123de2d880a50bde17a4358855f022a178447b91191c961a2a47bc5ef0bc21a3485c88f18efa1ddc51744e9a15616e40b98d3c822b13a4052877d022913a608a8f3921ca13a2473c58f1b49232e1c280a489d31dd43bf89e0822b045405285ef0bd21ac41f884b6883b15943d94115a1ca28bc79c877913b5004e20d8417083a004c27481148e6b0edc4f140c58836105c2cd80c5091d13c61e085ef0bd2382435842f78bde17a417b44b78f021ddc4ed8ff3145d124e3be80a4870b1e048f042f79a8e1ac214ad1cd22a1082e1f8895082ef1e0425b8409096e0f9c7f984b70926082c1f385bb02ee153444987d9080d05de10585e10be61c2c25b83e71fee124c7e288e705ee05dc501829485ef178400b841706da224c104838500c63dec71582f71f0505de25b83e71fee124c465820b11ce00a400f817712863ada105c4b70416124e86d892c841712dc1f38ff70e6a232c48d88e70bc200a400b85f3082e107427888f1027a13fc27c8d8d0e1a)) (q (ReplayFast.packedGroup 6 0x384c18cc3191d911a7624d86451046225c34e474b8e963aa22aec58508d61572509c3cf2379281630386050eb927fe2d8870e920707540e9855f120506b60d6851b07450b0602882be85170fa412c82c1042e0f34145851b035a455a145c3cd07d209641d1901f051505ae2da816a93df0f6c4f749f992d63b6a476c53111d924261ee89088f0f044c3c3416b82d642624d5c3f1135527d61e48caa928716648e148258c0e41f2002c39b0009182e4a18b0a89131224412441b8c16106a0f5c1eb212127ce7cc8d028f6b06b43da49ef85a234aa091c3c7024527ae1dd90d893cb0f347f449e38b6a40b413088a493af16d4452876e937b16d44d8c3c307ce228e451903880274294009909a92a70f344a949ad817e35f24d3c9c913ba178c0f785f503da116c38586f30455257e0f881f312bd264e1f883a4834b0f2c0d248cd932623343ba89dc932723344eb497983de07b41448227047a368a2f8c5f112f2275c1f385f112f23fcc4eb49798efa17c487291eb13a117c62f885eb0bc617d43bf878121ca287a4b8c6531f1d259e1ac82e122f9254e33e8fc08eaf07bc0f8875692670c4c1bb48ff875a161c0db475787e230822a3c95d00f512362f18015004e17d40f6813f1a3910762a085d080f71de403d431b893a107203dc9330bd617d403d81db11fe254c7268729215501ee50d8933063601ec47f8547142614cc24645478a8e25c2246c9b1134e284c16dc4bd122101ee18d89b1126601ec16d88fe80f724cc50d831b136212344a9807b07221eec40188ff13620d9c72689bd214a0f541708c94891b01ec1c881ef03e20f642d588ff05b61eec7ce81cf0192123416080d113250b6e8a8826f142501ee4fa83670eae254c1ec91ef137a0fb47e4807b12f20b6c4c4407b80f63f0218dca1b12660c6c1e2875712a60f642d58fdd135a1eec7ce8c91039a23fc4de814912cd26b64fa8587075a07c40f681b901420a324d1c6971bd90c6e4bc893311fe0b6c46688f913260f5c12b89a3119a23e44c985b106ae0d8418d89bd072239343b8848d12a61a5467149a393123f744fa42db85b60b3451588f9132526462d981d6863707cc0f6831a92e316c479749338ef224ca4b3c1ef03e607b41b78fb507220c6e18d81331f21257629f85d092b70b34200475783561d5a484c1511321234e2cc915c919b1de44f7475787e63f2232dc7810ef22892246c779140911f6200878119a5071e2ce81c685471b34776426f8a8e17420d9c1dd22a104f61f3801503e200740f98023027a0f0c4f983a501220a8c3298789018d04f62f185f513461d5c20481b304de0ef41e0847d0e1a04f44f5865b08b2116c24685d111a607b40fb8add1c3e3cb48288f0c8cb7194c36c865a891b116422d81d888fb023c3ab426f88121d5c4d18653002a07c400e81f300460e942b281a90ae20a8c063848d08fa023c2f185f50e1a27ac137447d8bc6005401385f503e607b41b9842d027e3c2a0d9c40903660dcc46641b388121d5c4d185e303de00540f8801d0bea07cc0d983a505461c3407382c112b6257469c8d27054232b20d9c9790bc617d41e0870d12ba04f4484801503da008c4ff877712e23f740638967135a11f46e681b31c3d26b66e981b31c4904f600a8027031e04f223ec1ef044e373c23e8f528eaf268c20383bd13f2278c4ae8757135a26c437c85491425278e3ab88fe935b07bc0f6875713621cfc0fb8d9b1dcd09be0f68d391a2609bc46649a793ca1bd44f149a381223f2450c83bd0bc607bc2fa81ed145e1c344d689b104561bcc4d187770a9217444d349ad93f225740fb81ef03e21bd437c8a1315ce0b6416589ad1326308635582c295cf07b439f85491dcd27e62f185f50e1a07bc0f6822b9b3e27e47a2822b1b6d28be2fa85e3077a1c3446683bd145e27ac0f781ed03ee367a50cca1908b6023c2e888f315bb1ddc47f4a1981223f241de8add1432023c4664a19811e178c2fa870d03de07b44f581f714323bba56ec08f145f0ef44694a199e6608cc76e4a0f851228266d7822b1e7527fe0f781ed1d0e3a541138e78935b26b437a8a2a93f308f41138dac8d8f068c2d6846b0d8d27ce0d483cf1f9127be3bf8a2a92bb257437a897893d7234c37a88fe91f316c4878465b91f2196c47f49e593621be450949e38de6268a4f0ce691cfe089c74549db8f021ddc4ee46518cd2276c3b8855f0ad21d8c1ca865093b70e441cd87630ac619424eac6c92051271e391893693870d648bf49bb895a39aa4d5c6ab0ee5267e3158fda8f7316ec4cf87b91575267e25784b1156517de16385f70581266e1f28ff2932f05441ae871b07ba3e9a4c8c5331fa92616173836f063d260e3a78581102125f62d9858c892324b43dd426184c212424bbc3ef01c6074a4a1c943183a37bc4b4c7811815250e6f7894318152596303880092bf0f9c1d248a391fa1dba009c0db0025011e1e085911146011c7c949578df213824a8c77718412296391871f08fd011e77e804711490a2e12c900305823f1c145828c928743943bc8c20927f16c41f3876e926f16d43b545cd8b1e1732498c3c90ec124b67ce8df2923716c42c7876f11fa1dc248bc5911df124462c181131b7d023642f87ca810f0234043802a808f02540238012920f3e84481c391038923f631787630c8e) (ReplayFast.packedGroup 6 0x217420784dd0dd61be449888d4867b138c2a884e6863b104c20a881086330d841ae8a86862f08fc857809e8623047411f430f8b2a0aea182c3e707861664182430d87e23f3a145c18d06820de200ac015051506b600a81ac860b005445142ef802a26c215dc01513790a5e00a89d6851300544f14013802a004a141c01513a9021e00a808684db0054473424b802a23da124c0151149091e00a88fc8483005448d4047802a011a11fc015068d08f600a838482470054091423b802a232a111c0150e89085600a88a08413005443f4171802a05c20f9c015052d07c600a885283df005436441ed802a1b020f2c0151af506f600a86a4830700542f94179802a17ba0b7c01502dd04c600a813082e700542f44157802a17820a3c0150a4d049600a8124827b005428d40f9802a13c2055c0151105021600a84b680f700542494069802a051a032c01508fd00ae00a802a80bb0d2c3b0404d87261d6c374402f837e07041c8801d8abe075a00ac01d0be2005200ec01d011e00544a9813d11b600740478781002a00bc63c88f2805f00544a9813d003a116c0f781ed02e606541bd81f106fa0f2436c8085061d007600e801512a60174017836b009900be00a8953003a07bc0f6833d027a07c4017405d827a236a017c37d06f6008e1e4830e803b17ac3ab801d0bea008c07880f901c9005600a813d077e3f04329809112bd009e2b78231047a37a200ac027002a00bc46d801700b900be0f781ed07fe0fec4f04015804e17ac2f1801503e200742fa81f303da008c02e88cd0eae01941bd837d11260fb44568ffd0a8e25fc16589611f2e00bc467406580ba019407e854680cb01742d885e303de17d40f689dd1be21c2c4e485d10de60654115402780ba009c03d806506fa0c341bd85b100d215942e7406580f6064c055402780f601744ff8017002a009c032814280f707bc00a81f1003a07b4011807b02e601740bc815706f60fb4456854711b5055e0f681ef048a055c0b9417983da07bc122817306fa055e0ca85d080f702ac03d81ed00ba055c4ff845b0a960c844d38713009901ee0f981ed02ae01744ff854b0a7e269c1be807b078e0c8a0abc5e30bea01744ff870a822b16cc87740fd8b221eca07cc3f30b7211b47d287290edd03de0648f1481a716cc84340ab8ba2017203bc3c70fa501b60548d2f190901a61f68fc880cb178c00a801d0bea008c385831d091901861e2830e80bb276c32d89d0809b07bc0f6828912f2282201ec5d5009a076201dcf11043e1daa01bc1fd1189002e1a4834307490026315800780f23ff2000c0070002364a003c00900d23b0a000c0091d860c6400080d300163a2403680071d8e00247618cfd02f2184402188591d2e371410486a10b960a0c12486391d523ad4182815705de32f415d8de6801700240058ec2800f3a5c0048ec319fa092c119823f0492364c7448e7b1d52010c2e582228003002476180071d5e3a5c1258233047e09246c98e891cf63aa40008dc51a4a04543008de68003102c76480091d8633f427582231d8e000475a845100c1000675e80091d86001c0008eae801708cc74b400980123a2403b80371b2603e401b8d9308a63ad420d82f3113609940048e89000e3abc75e803d0d86102c7098ec900760854411882710523a143d28fef1dee379c0738dc508f602ac00585d6807b1d2475440378012186a01ac79d010100260048d9319fa3af401a8ea9048239ec01b8073092e1ad201bc00901e100d60048d931132390c02b80071d5e00f4709803b01021e647f582151d923d6401a8dc503ca199201ac0071d5e11ec01a8037084e39ec06984cf0622320c33e869280130174077805d1b8a33f438c8e7b01aa3a5c7638ebd04da001c75786bd001203da02ec0e71bce019402e80f788a63ad202ece4300ba001c7578cfd0e3239ec301862d1bfe0c9c01e8e13086e03dc07cc45b1d8103de2848f4680cb33f438c8e7b113208ea01ec62d03de001c67e803d0a061a746c9845b00da37fc02084531d8222541f4850901fa060c44f8343005603e47d0825f0ace157c2b483a5013e06f407b8317209500f612386c31cf600f444a806d0bf6364a01ecebd000e3abc12386c31cf6180c01e88991c861a746c9845b031e3b042298eb500ca0fe46f3849d087e20c47f5842b0a56133c764831306fa38f40a043f9800e3abc06a80e71d2e3b1c6e286bd09360fe234ec2470d8619962fd8e7a8c8b032407842478c8a091c6c9464599fa1c6473d823b9d5208ec74b4007800e3b0c32284591b25001e00383199cf608fc74b4007800e0c643228d9308ae0182322c00700d23b0c2fd8e7b0d86091e75482471d2d17ee11e8e9680ef17ec73d406984963a5a030c7411d81001e74b806908ae001c76180691d8201dc73d806108161912030c0611d8519163a08ec880d301a46c9460181aa3b1a03bc007047e3b0a034c00704963b0a030c74b1d81001e0038ebd00d2379c0308e971c26127421b8cfd08b211546c98ec1006208c474480810f2e3a1421f850900ee22643698ea9047639ea034c60100d201cc6c8461b905e3a22300ce970c0239ec22c8d9319fa1b4c1188e888c033a5c22c823d1b2517ee1138e96800f112c75a400188f2191435c861b0bf6103c24d869d000243cc30084251062001c01d8e7b0cca))) (q (q (ReplayFast.packedGroup 6 0xbc51389ed129e0e0405a80ad014a00744e943818686103c20a9093037e26a41e586fb12e6137482c8c7e814b0d0c2078413014202d405680bb03e625cc4bb8663131e121c64790fa805f02941c0895513ee00bc05a80ad0bdd00be2088413038206fc017855f072205247d080c9140e12ac37143818b461054208830121260e044348511029200bc3004381881e105442e84dd0df61dec4cc4301816a02b42f78600814b103c2099187014202d405680bb003a255449c89410cc6121c41e885f070900760f9801c811b17a40e2840f082a10440d185ab0bea18b43528603011a13ac35089f7014a461c05083010a2221a441d8863140d0c060a890cb137d029620784150826041c09584df049e26cc430886507020e2c41f87950d3a1be4052848104e60c02350c62d0d4a103c20a8fd721c6013c083831109be1ad442d44eb8c0607142f4862d0d4a17d42078413142a13ac7eb90e3009e028418886b510721a8235ac5ab03461054208841310ce205430d8510811b17d40468a151ce625b2046c62d0d4a17d42d581a3081e1054208808d1fae438c02781070622137c127861b22f2216a046c40f082a25ec27480bb219603a48c389bf0192041c8cc808d09bd180e0e285e90c5a180c352c5770af2279a301c5e9038a18b42fa85ab0c0620e442d88870d4a27dc4ef81df0d3a1722352c40f082a104c7eb90e30142041c26f89e70d4325c424346038c5a17d42d581a3081e1054208841310ce205428886030d4227044fb81df009e33aa301c40f08223f5c30146a1881e104435090e30c07180c4ef46a18142041c188861b009e1a740528a148d3b12ac503461b881e104430d462d8bea16ac0d18343081e10542088413144e28344f68fd721c6013c2bf8311020e137c42d8867102a144430dcceb1a96072c03a8ca48beb16ac0d18343081e1054209874f0bea3eac849896b0aea028440a88391e6a17ec3bd89730bc627b22fdc40f0826258c2f189c08beb1d543a785ab03461054209834718a617ec40a834910b605441c283c10ba626da1a3c343141a0d1c4d441c58bd20d0c2cd89591f6202f47d581c51fae13640618391023a154430d894f144e17d450689a903460d1a30dc61b0c0218b22a8c1c50722196c0e9890702c215440f9465b81be196a332d10d06fe196e06d802a8c5b004c4aa461b8b46041c2078411034617ec50a89df049e180e0ef8ceb19e2112467a45fb83461dec2fd46018ef624f225bc415082212da278c40f082a104c249881510b613c22fdc9cb068e26622fac3430b5227f21a3c74f081e105420985810df60d1a2f9c7810efa27622f8cceb0b8e353a127c40f082a104c2bb824e8bdf07cc85345e991860d0c47a85e90af223842bd8901068623d44a3877d11f517a61a188f50bd21ddc48045e9868623d420884150bd21c548d08871101a21a442e840f1a1e3e3c88188c90dd61b7c26e88eb209a23543be899711f6235c39281728bd317a4480834311ea168c20a84111a1e23242f783e707da237446b81df096d17be7c78653079e1674207841108261db434a88e50bde128c423883b038a120405e88e08bdf0d0c47a84af095623ec6bb88e08bd7104420984a3108a17222f4c34311ea1dec6f788dc862f0dfc1f5859703a63e840b68569047e0c5c2c8437f81be0dfa2f1c663090d17863c089148baf165417745cba3921df44974591824a3b922b7c9d31c96263a2a8c569062d013e1e7859d11be071c02784f5086a183c509401d87ca007482445478ef2274a295c149214d149e3c089de8a37083c19845158686343c4a740a5881e105420980a48a131a5438a84f9882a104420985a9094644242874493882a104424940a58afe120c05284de870b103c20a838489e31cac26e440b87be102a237c46f00c913ae4f38bcd11c10d2620a84110691139e88484a889c704c4015843309f112de0a88c91206a144224bc7150a1d124e18e87ac891b076c484447fa14e27cc6618e1a88573fc442d424f849e137a205c0d1081509061f88240868743941a185d10a961de4480441b8df224421fcc2e706de21f21a4c31d10d214421a1c3f9083610ac2c4874f068616cc1a4870f1dfa05240d08415082227ec49f85d112ba1c542978a0b0a2a16a423f43f987f214bc2e843f988561bcc20d858306860d24207841509ba25741fc442b891a0d221fcc85f116e216c4338efd029216cc20a84110b1a433c1fc8d550a290fe64f48c7f12dd0d0e20d81a1068610ac4aa85b10e1e17444ae89490a5e252c1fc85a9128910ae03d834888370d241a1841b085601ec4aa442b808e266c49a441b8692103c20a841b008e16cc2c685d1219e2464215852f1216161433186f30772416c3ac441b86920d0c6f7890486930d0c49e841b068624f42d98349210e277a1a4c343127a16cc38789cb0b0606844e285d10a5e14fc1a485a91399123603d85d10a96240223fc31d10d110ae02385b30e1e248a20dc1151229102e20884130b5a40440e743fb91ba272c7c6891486871744297853f0a8a152c1a143f98b020d221c2c6f30b0213721a5c3ed04810d26207841508261d3c37983479c3a21e21a1c415082223bc47585ab068621a428790370e2a05fc46b434383461054209898312020d0c2bf858311c2439c4614343882610544c189010b1e) (ReplayFast.packedGroup 6 0x289c1e483090a421474391854706920d0c2da8099144e0c14427830906860264513841108261a5432386a30f1228844fe89ed095a128c47a85ad02c9151e1a18099144e0f2418481490e4e26e438a880d0a8e15543b482470d5a193c2b2898f074a0f6c16f820f066915561a185b50132289c182d0390ca20c120b2c165129d151e1a18099144e0f2418485210a3a1c8c1a4c249028e1d7c20784110c1e18147bc8f750e823dda184c3430e4e26e438f87230132289c00e840f08260d2450685830a8e0c2412482f713520f247e18147048e25cc3af8599076e194c33a89ed144202a424388430f8a1fa40dc8fa30a5215ba17bc01d0b060ecc17086f906ba044c79182f6861300741a18a0d0b0626e404c8a270bba191c18489a90e220b841ae91cb22d614a44e9430986861a8c356898f13fa288432786470ed20264513801d081e104c1e482470ebe1e242b289ed074a12b41848973076e02a432e8483191e3e8a2a3c343069228342da903913a614a41a185b50132289c81c89d30e4e26e438f8723003a1dfc3b88a21072205cc328875f04921bac38289c3135114a600e834303b6429c4a743498e3e1c8c1a18099144e16541a481730eba02141a9c6a30ca10d261a18099144e16d42eb83058702274a04cc3430a8e0d0c47a83430132285c1f3852913720c142d085ab1f4a253a182c371003a16243a781a1060a05241a48715092614bc047819c869343541a94305803a16243a781a1060a1ccc1a4452986861c6c294894f0b56054418245298686429c4fe81490b520c1600e85890e9e068420a84110826199a04cc343013227f217bc01d081e105408984e481330d0c47a801d0b121d3c0d08343082a104c58e894f0b5a204c40583430b6a0f9c3ba88930ede3f2c51089b90e2a26a487882e106ba39bc4c7401d81320d0c00e8555141a14cc50b85b511ea24ac2978305144e3f5c87190e9023a023c2cd8169088a0bdc29286e50a510c1604c8343060a24aa2aac343013224ac2aa8bcd13a6172c3bc8a268b970d0c04c892b1f1a15561a1809911e90bde1a18099141a26a437c801d12560f3c2ce852f081e104417b84631ef21554388430fa01e12a204cc099003a1ddc29b85350f0224d44918927061e2452275c151192240d428b4099803a1ddc04c84eb0b960d1c052846d0aa2167415d801d0132178c7eb90e303be237422283108bc73f5c7c7848b081e170475645e184920a5c49b83f10c621ac22e5c3cf0fa6103c208804f0b8a3aaa2cdc23f1fad15563038605142513ae29b8a14813300743bb84eb01323e34226c53514390266275852f09fa10bc226816902be00ac2618597035216d42b9809921f9113627e812d0b6a39dc226819889d7240429a84eb11dd004e1f980128aa314dc4a4454f8a6e272a1a3c535068d149e04780f2811b070c87e8393072202d4056808c8a2b136405e859b018604742a843478a6e282a0b3c12b0996424c11f816901060662052c53711d500be25589c4803b059c1a18347003a289c1a1859d1fae438c47a8107017a02ec7c68fab12e6283401789a9014a1be426fc8650f2a427a1c0c77f1441007600e8167068e1e041c084df09d7165c15d842b0be50e063c08167068e0e0426fcdef13bd0e0600e878102ce167415d89cb0aee0e02215cf8f220619a404283fb8d4e271a1c0c01d02ce438c0838fd7079e103c20a841311ba0fec23681c3023a137c49e885b0346169c40a90e7047e013c0b4861b1995007600e83810f0227321c0cdef02cd0d1e3bb8343060b37bc2a343019402104420981c58b4a128a0b3c343125617841a1892b123e169400e8927081e105420884130b6a40e40b383e70d2a1dbc3bb877d0e461c7c49a892f02e60f0c18285d70ebe246449186eb0956137421584a282cf0d0c49585750af60bbc49a401d8686007449581670b8e0c0448290ab208e1c5434a84f9123d059e00e85e902ce245418089051a42244c1f28fcb0822071449a83c320ea1c6c00090a70516111c75841c5803a0c0448281c5068624ac2d184110e9e429c8558149088e33b41a44301803a059c48a83e7068624ac2d185e9082a10447e5890f21b6244c0a8851110e220344cb41c5803a0d0c495857b126a15e448c81670b9624520b3c01d06861e0449540a58686103c20a8107025a137c506401d838a17a41a1801d179a3e3480281c321fa0e4c1c880b5015a0234052816713ee15e45134167868615ec2c289ec814b02841a1840f082a104c0528a2713da253c4b9874f034616ac33188151072121a052c0a1082a104c2d180a50346149c3a7877b102a20e42fd412982ba059c11f40a586022552046cd510cb607cc0e9401d8bd20714046801d005e14540528d0f129102968718fd7020e0284207841509be218441f8d0f1282218c4a2402f86861a94506857f13d900761a1801d0aea153c2aa8c531f560d1c513401d803a04a408e80a5005e2552052c01d023a04a4083840f082a104c1c084df10c2219441f879509d6028405d80a51282178c49c40a5817602b405083430cb607cc82183010bf602944f644eb82560474094810706861ddc4a789a90cca0e1437d89b9030a259c89589d2870b196c4814381929200be32d909a803b0d0c0178a0d142a252400e91870ef6272a00ec0b5015a0074180402f8686)) (q (ReplayFast.packedGroup 6 0x29401783e7052e287400081650b82139c2d290470506255425b89be82cb029401783e7052e000427385a5003a15f40d08415082605942f585c90d2a221c06288150e2a1d3c17b8a1c82cb0004052802f07ce0a5c3bb844c814b00bc00085df0bb617740b285c50b821ddc052824f09f2113448084e70b6a2df4878895508162652127c3c30429029600081650a6e1df42e085c5005e0d1c0528a11163a16d4878855113f6102c4c541658bbe0d0c1808165038b000427385a5003a15f420a84110eee07144aa81dd081617244ca88870f4643c443387150b6a468450e41c580021ddc0178b7d1201059618083430bba176c2ef802f003a00042be83c30cea059410a90b90dd6051c30386130abe071481c89fb0d2a16942f581dd11d62df44a441c5800200bc00e857d081e1054208841309ba216c7f8824f2072268434a81c4849f0074000857d082a103c26e88650f2a06841d98381022616f4127838b1aae1d1c17e430189f200bc1a1801d000215f420784130efa0c7428891d32396157c329903909021a5441c8ff1060114462ee84f90bb600bc1e1821500021df4508801d0342103c0a38613135e0e0408985bd049e32e464088fb0326354a27cc0010eee1df4516434389f20d0c000877d140113e61a1802f09ce19d40b284eb8c0e1b62273ca0709931ddc00043438002171c25784ab063a0d0c20284938cee190436c440580021ddc4fb43438bba176c017801d082a0f0c8e48165042a1bac0a389e71222267218ec02f000227c43bb8a2d07861664340876282cb19d48e5402f800200742f9802f063a1ddc4ef89c50b4a0d0c3b890470eda19442da893d0e2a27340ee853505ee059425589b5138207bc81588d286870c7401780010be627143bb89df003a1a5435386a30686165410a8085061e1a7c1c988d30ca619d40b9896313820a5c83684ab1916273438a85c509f10d0e00085f3063a1a8c34a802f138a16943bb89df003a104420989cb0a9e10140ee85c7068624f425182970b72075c42489cd02923f8c47644058002169400e857d070217ac4cc84ab079235dc4e04343863a000400e81dd127a237485585b908da3e94666431d8f020002187c595010a1d72017c0010f020e4400085f30eee277c1f983f1127a26040008d77138200bc00e800103ba102c4e242f7803a00042be841508221bc48d042ef803a0684000857d063a21a48558715082a104429040759ffa111c03a833282cb00042d18415082213aa0b1c569208902666f980d1061d00061a18099144e058c506800113a60f0c1f3840511ea0dcc1b889a905ee26e2000c01d0686058c506858302ca285c04c8a27081e10541d682ef0002253c1ec8533121223d44dc83ed070226a41e482e706de124c3dd885b036e137408386eb1309124e2d5841508223e7443381cd1b86143a1c0c01d082a106a000c34302c6283400e8165142e14cc47a82ef075a160c04c8a270342103c20a841113fa16a428887bb10b645440db84dd1352041c37583c9130a26e438d90a70002124c2238cf085df0d0c0b28a17003a14a40ed8149129e16e41f98fa1019227f42d484150822104c85590470e2a1a54273851682c70d0c0b1894f05de26e42dc83431f4a23d2177c3430132289c2ca82ef0dd6474c4e98165142e1054208871b070214a40a489fd0b52145c438880d209a20844d4438186860264513859505de1bac0b1894f07e616e41a18099144e474c4e9801d0efe27943ae8771144225cc329867b0d5627b4036898e82c70d0c04c8a270b2a0bbc37591d313a6059450b801d0b56076c0b189b90e7e12da0b1c34313fa0d0c04c8a270b2a0bbc37591d313a623d4264838102c628821c0c3430132289c2ca82ef0dd6474c3bf89d2869316543b0875d07261a0433781ef050641b40f842ef86860264513859502ca285c4fe85a90692274c1e182ef0b7241344a789a9070226e42e988f487031054208871b02a23f944cb434986860264513859502ca285c00e84c9070226e438d877f1442413434f89a912e60b841a4894f035616e466a90ab208e263c899862f199a0b34042822311a61d7424489ed0152374a290c52b0a2d0e061a18099144e13244fe859511ea0e040b1c34302ca285c2d48411082614847ce8ff10aaa253c0b1904706661a5406484a88aab0d0c04c8a27003a076c6f9898f0a8f1e8c35587250e4205cc36a4521903a00741d683430132289c690894f03b60f64200869f05ae25ca288c5a9082a10442098ff110ce14440a483330a1e032438a8caf095113261a1836706c226a44dc89f511e90e761f687210ee50d260ed8f128613132467f430583b637ca0b2c1650b6a0d0c04c8a27003a1dbc49b90ab07220f9c1f8894f13a6263c0ed8349060a191c3518789144227f418489ec86930d0c855894f0132289c3b0859913da1d7c00e81db06860264513865300da25cc3838a2113fa0c26256840a860b0d0c1848a0d003a05942da876f07ce274c855894f03b6224c4dc89370132289c37589c313520c140a34309868605942da876f07ce274c1ce8391126e026451384c30b2a447410a83058d4e0e020b2c5b50686026451387270e4626e4184851f0a3a05944d482f7141a16540f28247072e44740428249223e1d720f2c771193e0e440f285730c921d8a0b2c3430132) (ReplayFast.packedGroup 6 0x7fc2f544158dfe1052466c6710059069612c81a48ddf02ec37748cb8956172201fc0ef01e200fc06348c98efa297a462c257059e42ea461c777149122961ed88a4915b1ddc57748a5841e464a451c2cf04ae0f7c235869720f122865188a61149e41a452c489f86c6146a44bc77d150122563bb8b46910b1ddc59448838efa2aea43fc77d14dd21f664280a9214521ee1658e6690cb1ddc3be8baa805b00b4449884490b31ddc530485389564732422c3e70fb3101c3ec840890631ddc59f482f8eee2b1a250c5a70941209e3bb8a7090271ddc58647f58eee30520d2c3c1017606948ca91868f5b0b2c84046d387761b4a32cc679198d097632c865d14e1080609e852105260a4412e84db04020192371c13b00551ac637185228c7f18fc36b40b389b602ca2aec7810d6114b63a7855c804f009c296474189561d023d4c677197d1ad61d486b48ddf372412c83e307460efc37747a5853238ca3cac353079212c40a385610ebe19d40b9824919fd1e361d783ad164500b63c0802c89630f240a38760805b1e3401644af895e30ac2558c34895f12bc2588c228f1b2a942558aa6805b1e0453a878100590f4e35c85e7042905be3bb8c0c805b00b40b78551154a0f4c529478b838a2a9a1e9c5b50b4e15e43be8aaf06a62a9c6f980d108d63e741e988870e461c7c2e48173061e468a09cc0bb0271108e2118421082516962d285a716b11dee2bc857715691da68268bec8caf36c4583402d8f0200b22d0c777172913463bb8c3e8913097414b44838efa2f0a159c3c90e0a1d7a016c55114ea05d40168a9682df1e04449816e834f1ddc58d416f94ea2a5c2a885b5154e1694552802d01ae294c0d4859d1fae3e3c88180d10142194c3068489209e0ce435c8839155e3fc4284402d8b6a2a9c55288d90356343c82390ab2136429c51d86950c5e027428f871f0192036c2b9816f0b2a00b4554877d155e05cc35c85f9034e298c05b85a0834f169423584a7109e1fd4423883b0f7a1e441ed857904ae0edc05487a1056606ec24183390426084426886570712069a3abc77d1855131e26381b88e973a3c74182311b1d1c9e35187268e8b063c86847418b4a39aa146c4db05191cf63be877715b51c9e1f382968e331ddc55e47138eee1df45ed470b8eee2a0a37bc7770efa31ba378cd891c7608c471c46ef86160a3209fc965027e0b72374c60522a501be2da86f680d701ac0378e768dc741bc292468985261b2434442339d7e3a0c1198e8e8da70ed458146c98526184414640b3805602cc04f46c18eee30b235ec77716c51ae61a9824900ca1a9c49b46b5876a0ecc58d46b18eee30da352c77717891a863bb8bee8d3b3f4c89a468588d603441e946778f021df43bb8c4a8ce714dc61e46718b6a43c2333c5b50ce21a0c3eb824920591996383835307f6051a328c25d1b09193e124893688c7118c663464d883e0afa318c599047518b62d2846b0956129230dc1f10511184e2be85771625180e28e90a68c0309644c945fb86ee0c6474f45f58e62284a2f5c7d70d150276326809d08e90c662f58319152d17ce29b8bbc8be32ecc1ae8bac8bd70c641b38a848bd3420c5f786f317cd118e342867300c90146158805108c516861008290838f10c48e741438022050c0e340c182d21682059c0b30181178e0b4852500de06622ecc537157d172e17691708b7b150c6b0441786c639ba10fcf11043e105a2d0c15f005515be3bb877d16f51556222845e8aa31ddc558454f8efa291a295c1ef0f4503fe01080ff0f5114a66588ad08903440c4428f8e882b05e436a40c1818200aa0d3c10b0902105437684bf0e2e069a266c6972101040e372810309991486341867100c9144628b87830a21145e3be8c428a231e0462145098d2e26ea27cc2e106ba45aa1a2c3450dce44b2278c3b30371139e1e5918c889b07ac19643438b4e0d0a209c413089913262d28c3083d304140154001800207a225bc0010ddd0426000810883d700040f5448180021e32006c00100191136000887a882b00042ec441380021e2a208cbbf081f37cc618440b8cfe3462202c2e11cdd0e0666788e2868f15f459743438b4a2daa18ec77717a90c063be8c7485ef0fcc0d583c3036a2df404d8f1f215507162d681c485df00ec107835f05a23cea125c66300d9071634b80d11be6403c4dd403d8406378401e4165885e443a03ac63500e9029649b89c703c90266123824b0a4500762da801c805f16d426185950eba1d8c381801d87220e5c14b911d0ee1000601791eb005e000427c81650992285429b801d0bda1a8c0e29039018a171c2da913307020db44d9401d8992000400e809905de077417b40998992029401783e7052e2874180800102ca285429b84f909ce103c20886950d4e1aac03289950132255485580750dbe352c6af8d6908aa1cf46b14099800200740ee8098860300042648165142a14dc27385a5003a15f40d084f082cb00043bb802f09f2059435190390b6a157c2f684e7000211340e284ab080a19ac64942efa08e13244aa4165805e0f9c27380a50002007414b816503ba17142e384c9143a25548558509208d0596000877709f2139c000816509561014052802f07ce0a5c2d2840f143a10b417b86950d56265404c89550be20bba04cc0010b4a1044209809885ef))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdec52987b321561744853858b154e1c5429781490a3a2aa42358aab0b521a3625e886a86f739545588ef3147629d45538df301a21f243de88370142199454b837b1a6519962d883ed02fe1dc40f687210e4a1a8c36c86e900c9191e3bc8a82883301b401481e51caa10643bc8a8314c242ac168836b214e430c745458f86be100220cce551de61de41ec8a8314920dac1d682d10802106440e4491a16e0c1220ccf9d1be62b1a0f2c06d005223e40f2424186ce26220f2c06d03ca03f412090ab208e1ecc853909b0ba21c5428e86950b160524064852f08322a945328a7715662adc55a83d708fb0b342d484bd2102144c21dc86f0fe5106620c877914c510663318779147646c4554424184820d2e3bc8aa4848303f4120877914e909063bc8a630482294a0f2c06d03ca034c5588a7115062af41eb82cd01a603f4823909b14921a540648ce11909079603681e521ca2af2120ca3b190a1eec7ce8df3154d079607e90e5156229c45418a61149232143dd8f9d060a2b1a036c06d1e7201b455c802914da07941208a9106da2a7c1a58cd514b90d2e71e8a45190a1eec7ce8c910ce22b42120c06d03ca2ae41208a6d15b2198c71e8a4501524592120c06d1c96079653f8a6d00da2ae40f28ad90772198c12b8def148a0b2c43e41e5a3d601b207cc3d706b20b8420c88ee80db2ae40148aad221601b466a806d14ba03e454f80ff8ce2079456840f98a8e01b6556910b01f229b4199806c81f32ab48858a7f155a0b3403683d701f2346c4c48d0f148903e616683d701fe29144c4836708762a42036caad14fe29740368a6d2216297455688c101f21a7c3838a45153e16543758acb13862424548866515a103e652e81a311261a7c5618ad10b2a16b46f98acb0a9a1f4425e853319ea23a2036caad221629fc55682cd075601b468d847d103a3e746f98ac280db050c5228ac309223212014c91300da00a455c8ad701f22b0c6878a45038a433c53641e5a3de2424548904d159507162c3865d015232146f18a2881f300a452e891300da0f0c55c8ad7158607147048a7e80db456c014c91300f6244c07c8735155e29bc55d858f04822a0416683d70052291c03689890ca60d9c3b183c9152500a62d8858f079e3e3c881834b1cc2183434686470052247c0f2424194de2aec12083c9079e2a4c52383670f1637dc52f478b87b236ea39ac9150efe2a9453a8a630e6a28ec687878a923f44cc28c8c78922b1dfc5528a630cba245451d8587190a02a43e0883f14522a9a48ac3cf0481243e2c3912881f3244c48f8915155e0dac54085b101f200ec4878aa0922b24543bf8aa4923f244c1e682408b9709641f485ca923728ec5548113150d2466233862b08bd245648983cd0482163c48a89e50efe1e2e3c58a52922b1dfc53a4913a066244c48a891912263ce448a877514de198c6f787b3148e36ac2c58fb30de62b3248cc7751575245656d8abd1bde29242c38f3914e2097464280a90f8220fc5148ac6922724443bc8775155d244656d877f1561243e1bd8d308a57242461241439f1e19d4460859d06a60f3c0d483ed11f614ac0a1447f8b720fcc23f490b8f023002483c78116ad24163c08c2692071e04360426384c642aa480ce57114923f62e4908d110d23ee1a984b10827176c209443b86a6411c85586a708731c840f781730565104e353828282db10e421d841281ff39cc0b680fe91ef097c01548f58fd64202479cf9f11df0eac1eb895a91db1eec433891c82fb433c0be47b58efa1ed2475c7cb100e146a3dac77716690cce82386a70d4642ac33e870711160c3c36f84eb0e21098e39490470d46335485583f303561b7c3738707074a098c65b8332842b0c542558909185d050e14186a70f6a08540b9901f1c2a050c13148e787ba23963bb8bb891c71ddc5ba401fa266333400f48e1895604da2c8c77718890dfe2af8675140a1b4218bc2cb211d06f63bb8c6282e338242048395067e0b0a092c37f062e036c0de8591024a0e4c05a823f02e23c1246fc1f711bb083c732412382461722466c4ab062914ae1a9852b0cea1d8a199ccc3066506d620f84fe82fb16e41f98f99214e426c0d583c3036a320404d817c91171c1c1a990ab208e18bc0a3488387e2350412c83c504163c3c06e81ad027a44e445f43878c5e0e0213cc38705f1074e16c827882db038c1f58fa103a6157c0b645f581c6445c4bb416d86fe0c5c0b6823f111603a402081c0824712ac61840ff9fae02b487183cf0b3a06a41f5837f047e049409180ff0cd217d23abc7810ead00b601688cd1105236e16c8e6691b31e0458c48d78f0230d2464c781172516de2ca911f005d14961ca8762805b14942db808b00591ee63c08a528a4b149401686711191149629281df119a1ee446ac77d155d1ee60168e4b0e791aa616c81f71dd5149646685250bb31df43c08aae8a4b1ee401683f10b6a169c2bc873d11263ef47fb85210576175c34a85610d521eec3de8f9d1fe222242e4852f0bb211ac25184370a4a05240e683dd0efa2a82354c77d14de3214523463f8d5218fa39cc0dd01c200aa333c78116c114861f885b521d61dbc38f86af04b20f342f585211ce917ae1e683f104b235042f5856501220e8c32980b71f2e1d9434581ff0dfe07c22f5c3f104b2199c39c8f97016e) (ReplayFast.packedGroup 6 0x16b4256846b1fae438c7c690e9014204a4083831118762fac04180e1042e01f42bf8437145220e441e8ff110be128c0a2869500de310209fc997206e04fa036cb911782095c62382cf09aa30241ed806d16be11b484d8c4101920e04619406d9722311c0368bc089ab2e446238bc11a422d7c036c06d18650dee168837a890305dc1f785f486f70ab472b851a85030a046bc430d8142424a140c4811ce61dfc59882811a8e2ddc0ed801506f63072140c02908fa39cc59881c903b60a02100c41b1fb237e200ac3f104b20f3400a80e1035a172c80f820104321abc186441b8226106a240c0290efe12046a38b77174e10640978b308933076c8a2830489032e9c20c8b31025e11f65bb82f58b720fcc26a41e7859a396417a412f83b6079a08fc11f025e00aa20dc6f912cd10662ce8fab1f1a12021bdc521022e31c2140cb7707b231941d68bd71be63e7440e826785a20dac20041e787b2079a12ec53d098616da0f3c36b1b7504565ce8c61022a304a0f2c249061104fe61d904d17d5045e48491ef18d641345fd4115a336321206ccb9101522c5a069c1ef01b101ee25e8533083500a60f285d10a7e00a2023c25d01e500a60f2811500c201ec08b858b008e00a41f28407077a05041fa81c903ce1f5442b80d3219e10243598693027e2af45448ab5147a12ec37a81131c5d04fe1bd837880f70794030807b0ba214bc79c813f156e29545598abd0b5624fc6f787b30ece068c3a78715147a15d42c583bd156a2a243498141097a1bcc3c3811310b638bc43387350932143a09fc1e5022a23e401481e500c201ec140813f0f661d9c2c583bd10d504fe03d85d10a8a068c20c85850e9e1744297903b127e1d9c34a8715077a04fc2d58267157e29a453d8a8d08d6198c1ef80d10dea44d44588f9d1fe220540e8850b0951099e2d581a304ce16143a784bd0de611f4235873510f2205c42d88b11fc61e4426e87591f1211e478c447d947e299c8348a8a88332b545388a490f661d9c2c583bd159e2a541fbc7871dea37ea140cdef00c1099e1dd83b91465045608a895d03c909766dc817f812a039209fca6b14862b248348a8e822b018479c806103ca04546fb903b127e18bc27989750e51045603081e50052045455d807b0eea2af208acdef02fe099c3aa85850e9e1ecc2c581151c120ef4435825d027e1dd45379069152509765238a43148228fc12e84bd095a1b1a133c7751b5505fe03d903b0b6224fc56d8a4915aa29c45308ac70d2a1c5412e8587015216ac51488391fe2219c4dd81cb1f121c3c5674115822a04fe3ba8acc822b1bcc08a877514de41a43d38a92822b28d42c28a4714660974462406183ca257408a81e504ce43945588aab00c22a9407e8a3b0342161c3a790ab0f6617448538aa70e2a162c297814908d616a43468aa880c32aac8728a530b5603f451d8ab107761d3c5528587034223e43d985d114ea15842b2858b0a5e0f7c55486f3097a0fdc553846b01a223a439a87d110b622c48cc81d109c21e1c3ac8a970292041c54386530cca05fc03082e7020a1b6405b8281027d0fde3d9858b15521bcc3a78aa501fa28ec2c381a114c62a9c63f846b0e6a22c208ac1e5005204541fb80d308310fde52a81db01fa28f208ac1e50052099c08a847d1bee16cc7798e5507ee0ffc2e885cf2156426c85390470a3a14bc2ba858b0e2a03240a486950ef229245418acf15aa2b1c0d084bd08d616a4289886910da20443f8838d055d147685586030ba111f67798e550dd104560f280291142034c6fb86471142045406985b30ba2173c2ba858b0a5e42ac84d90a7208e228c38a851d0192052434a877907ae29c456a847d159d228e51f8a67158e2afc0548257059a46aa450c0fd21ca1ba63bc86e890d7228452548458ef22b6a39ac5a921e91ba653081db14910e062d4846b095a268a133c26707021dd413343818ef22aba133c1e521ca24420f2c38104ce433c13381e51a8e29fa0f2cab903ca0e043748ad914da211412b836d15221bd443587348dd30e044cd826794ba0e043748f3904cd1e2e1b1820f0a36105c0e58d2884cf2ae41c081e514da0ee43a781a30f4e2a4437a878b18fe22dc45e87fb10d62a7c1ee835d05c2099c40c486b82e20b2c53f478b87721d3c0d186f518fe22c445e88030f162a7c1ee82e1132e206456882570ce229fa3c5c6f50e6a095c53f817187c21aac0b887a28e6b31fc45c87e50772198c0fb82768dd30e048f58ad887030e0456c877915590e060f28029070239cc19988908cd318a43684381955a00a41ff83f703ca2ae433481ab14da351c1a98d0f2136411c85583f314fe29140648cb70d2a1a9c05490810fda1ef43f090fb0ca60c3c5658dfb15220f243ca83808cd32ab401483ff07fa0fdc53681e511223f5c87180a11f1e19a433a865322062974556814315862a7c49986e914fe19c4684817b1cb51ba687d80d10fbe3e743f5919921022b441a5c6950c9d07968ad8ad723d640c2036c4ad0b5a228a014c1e51e7207940368029069621121bdc3e11fee3fcc4ba87b31496162c450434b86da102481d893f0d460cfc0f786410db2402c73e41e580da00a447c806d0052079472a837b06962af22c7c3d705a2163a20cc77915790dee036802903ca10647798a3b0342395455885850e9e)) (q (ReplayFast.packedGroup 6 0x2e0c82682b3174224245d1411583b604545d1816d174245443dd8f9d060a2e720b6c35302d904560ed91ee82130d4c2ce8d0f21d20f3c7c78f9322063f5c59d8b830cea041c5ce86eb06220ea4170835901a20bf43fb8f9d23320c82067c03919a607ec0678109022a02a42c382cd19a60d4c0da8213035616e4236909b214e0fcc8559047019232dc04e81490e2a333434a86a7210201941c087ef0dce3f8c1d283c917e62fdc7db8bf48427095c16683ab06a62d2c1e4904d05662dc45b9871b097a14cc10986950d4e2db40a3875f0ca609ec0f388f50fbd084e8268b7105662dcc29984bd0e36095c16683ab0422194c13d87df13de079c5b6421187920d4c3b1875f0abe051c0fcc6690ed5079e2d4846b04f61f7c3f388671036143c24e8484836b0d4c5ef8b5307920acc1914115859a076c24c838905660452084c35316122c041e4904d05660c8c5958b2d03a62baa067c2cd05e612041c483fd059a0bcc1c481db01520d4c2538109019e08045b8816d84ba1ae414b82490dfa13b2084c5b92136429c1f990ab0192052438a81e6819f0b3412b82f30712076c05483ab06a62dcc1008b7102da0e4c1c880cf16da1a9c235830f010a05cc83686e5021105b62ca871b05c2095c16683ab0ec6194c13d87df1006105a067c2cd04ae0bcc1c481db015208045b885950e360b842c381a107560d4c3b8876d16da159c23580cf02121864314816d096e202c20b416d84ae0b341d587630ca609ec3ef87eb01260aa4108821282131654054858700d20c3c329827b0fce1e4c40d81bb020e06d2067c46b015208045b885950e36253417085870342095c16683ab019e033408486190c6a18a410984b710161f9c1c78821234a43ec13a87510ea60534153866103f205b46b344b78b0e1e4c40d81bb020e1b440dac5950ca61d6c0da848684270b841d587610ec61bac329827b106a1f7c3f187e70ea21d4c40187fb1036208417d8487029a0002084c2e10342095c16683ab061e0214329827b106a1f7c3f3875310061e4c8d281bb04260a9c08484b71b01129e5a981ab0b7211b484d90ab208e306c04e862f00da0e0460b4481859a2c241e98aeb2136429c85590470192052438a86951042395c84043d396120d64166835308722cb42408391094e2cac12e83d2894f2c241ac8439165a0d4c166848107222c9406885ad05c21be4253869521021fb43f987f90f9e023c2a1917d1e2e0742253c5b506a61dac4e3871f049205cc367875e8903330414b8695164a11ac2d680d121021fcc420808f0a861904254843708c910e6170904116490e261b2898886972c241ac88ef103a3e746f98b2483f70b3466983530b3a343c87483cf1f1e3e4c8818fd70ca619d408386eb01420d9487d87df0fc63e743f587fb03f62d2c5ef8bf301a24664840834b17ed07ee1d581f7060500e61a983ed11260ab420980d3051e361c0fd803917a62ebc5e883f715f107ee5798b8317462e8403d8d21080500e61a9841301a60ab44498d21231209041fe803915d62d2c5b983f716e100e612b82cd07ae0d4c20980d3055a224c0ed892916022cb45928b2b0b5611ac068857f097a14cc37c837f0d2a37b484087ed0fe61fc43fc885d102221041c4917d05f613743a88753095200e408681fb08f61e840b6437f86a60fb43b8837f0505034e1a9830f010a19d4069817284830f5c166843915d609045a5443988722c0424c8bf288730b341eb824107f72c941b3838791e637ca1c2c8211da237ea1c0c3530b2a333411143238356426c1f990ab208e32dc1c3432197460b4e12485bc85670fec3ca42ad86a623ec845872508710a3e0d48fd71f1a43a41e78f8f22060a1480f86750e210a0612c89f8842f39cc20c4023804631643bf8c2881670964240407d8176196c1c281610165008e3d480290502008c619807d181239cc58b83cd042e0d8c15682591f8e028405b823b17d6451c1708765027e45ca11dc3cd04b20a3c7e383f11a8207fc34586af0d5a1f5c2b2823a855b311c5e08697041e0b4c15982ad0fe6210428485ad05ea2d7a10bcc47186612b403e8c090ca61a0c31e8091042e0dd41908bc104b20fc46a087d7197602dc34543218d2e083c16986cb113a1fac15682b38192034484d8b5e842f194c0488c0906c6311c31e8683079a0acc6a3860116be085c16f83f104b21c6c78a80c91e5617dc87c86e71edd0ace1b18c470c7a30cc5e08697041e3d5c486913d1e99085e2908c4083a71c6c1b18151206e3f8428d41cb932e31020e2c3b322b104fe1d98df90df2452203ece73162e161c0d083cd188e348400a8b5f17820f7c619846b095a1a5c2d680d11376211c7f8889d00fa0b4c6f6838d11261d8c4088c410b2a12f461d407d8ca60b4c31e86ca80df3104036cdf91dea1e1a011c7a9188e2e4432e806d1a8e0fc45af802318120f740378b1701b2161c1db8c3308d612b42d68a29038a20e44218ff11006219c3e2813f0376310408385b51f7a1dbc34a86af0d5a1c5425382490396097461d8dfb17d60f240a382b30c220c8c19082df1f7101be604865d1fae438c7c690e90142041c61d8beb06ca15fc37c83b105c20bf43fe883f145230ca011cc4717221974619806f162e03642c383b71452210c3f482d90122074c13d8beb04aa008a037cd4716be) (ReplayFast.packedGroup 6 0x42c47a18f41115243e438291be804f00341e483490046166408b802716be0eac64c864b1fd9009e08b800d0692008c5e083df17220b3c1fc8481090a30cc0a480d120121332006c0271a8e045c5c882d9022e2fac1308c0905c22d7c1ee80270692008c1b28c330b5a2e448738b17139e01e40648f151882071c61d81c5027e1fdc3fe80a701463e743ee81d1029e052c00687970c7a07dc2e1825280f3045c5f5826118120b84013834900460d948738b1700f231040e38c3b027e0284276407997d63024170836516be008c58b8b910a06054425b8c3b094e023c2a4842d221e01e422f44a786ca0dd40fb8e4909de1352130c117004e008c5f58b9121ce2c5c1db81f704c111f63038eee84c334fc011836921ce2c5c0b582d5187505ae08986f91df61e1a013c11717220d245e08027059e2fac2368d212136429c6198c41181203240a4836507b60b84266871b1fa21fba013c11717822d7c1ef8b9104ae0b3c5f583490046439c58b83b70342009c60482e1186616b4130869701a23104840879f0b6a1fb43f9855b0ff21f3c42084a903a210dc0a4808f0a86067473b8357038a30ea013c11717822d7c1ef8b91059e0d2401190e7162e009c0b58c3b02261be461980d1099a1fb43fc909e804f045c5e08b5f07be2e4416783490046439c58b8c410b5630cc34b80d121021fb43f9885d0f9e07440a4808f004e1e1c61d40278a9210b40ce819908be119c85e899f0d86009a1c1c787096e216c1c188f48803130c4d243ab993244340bb8cb6871f413461d41c78a7a130c0e3861b0dfa44821b0cd7f1d210d2608b8aac86131c548e341f596be37bc575411783ea1dfc1c78c59061230741a483f115ae439c59881db022e31c42da828919821dbc5fd86ad049213e412e8c6a86131dfc0fa83090693351c5bb43098efe2e9c16b877f071e31640fa83d9174e0eac6ef90e704322cc45fd81db06ce100440f87bd22a231ac16ac309069219bc34086fd03e20a0a0fac77f15ae1dfc1c78c59174e2f5c0fa8c1d08fa0d848738b3103b613cc47741f58efe07d45bb8d2115ad07d63bf8ad70efe2e9c5eb825705aa0eac1c78c590b32439c59881db0a120f244fa836f18d6160c28987bb0fbe06dc08381910ec607d425345138efe0e3c62c90e71662076c6888bd68a131dfc1c78c5917ae0b545d390e71662076c1eb83ab17f634b43bf838f18b22f5c8738b3109e7076c68a43fb95f20fec57544959796402c24a44ed811e03aa10cc59906de0b9c67d83c907e21c1410c44eb8a9210b488744d58a92067225bc7871e420712240c3c90901129e3299140861332741a4830f0e061abc1414289851219bc340861b04921bfc18442898b3246fc64e86310e0a1abc14441c78e06071a248cbf322a2317a07cca9f14fe03e4548426181a21a5c123d1991ffe420210cc6ff048e07c480d82610432051a242c5ab0b5a3182123c599048e09840f7448187da16641b783290ec6106e337868103dd0ff63408630871f0fd423b80228713091c3b742d585aa0b345d3420586660ab45a541f9804603ec1698389040a07e45da8baf226e2f4424682b317a507e633e83530d3e1c1c2af838f028e1a9c0fc438f83b60eb45ef8bf3060a3e7440e858e840b19f41a9869f040a1c1a1c4ce7316022be41c4833315d50e26739913716562c9406882ad16120e141598b2c870b40dc81a919885a70bcc07d802305a60d941c28389071b1a7c2ca82f30e0e1cc41e6867d06662d4c5b8841b04021ffc050884d05220a4c3c3861507360a5c5b943898e0e1bac34f85950cfa076c1c48bd109f22ed21c4c1db07520e2460b8c5f060a1f243de87f9121e3c1c8b3438983b613e48a8849118250e167398b0915f20bcc1998b2515d603441ba82d10f490b4e01182d301f50d660f7806d0c2a38da169c2f30d3e1c1c2ca87310d3e1c1c33e8205a11613ac0f741b5873204be1cf82eb0bed03ee0da802301f600a4102812f170e2e0c8748af305a6335459d42d38ce22e8c826848d174104be014802301f606d4102812f05a60c8666a8b4a825f00a409782a7854e0b4e1e482138d56084c3d142a796023e341e79103222201a2102c205170e045466a86711676100c8f78ba2842701a431486d6833f15240cf406986a61e8c878855f00d10816179836503f70dd433887a305ae07dc66682051dbd06d6011854701f504562ce83cf1f263f5c18881098106441207dc023007200a2067c46b0e69032e4b38257059a1ff43f2897104f500e61a98039019e2ed45bf83ab01962be407d8baf079241341598bd117a612341918b4281f70eac0658af9176a03ec5a181ab0b7211b484d90a72156411c04e81490e2a1a9c1c2838117a103ee05481db190a1eec7ce8c9117a605b41008bd081972ed44c68cd306a616746878f8d21d20f3c7c78f9322063f5c5a18bd122f62ebc3298675020e2f3c37580a1062215fc170846b05fa01543fb87fd107e121c06582d317a5032e4018f9d08d615fc0d18151233212f439a832f019603ec3a887530e3a108a067c03919a60d4c0678b8702122bcc08a8b3b035616e4236909b214e42ac8238b9d1746032404e81490e2a1a54353846b0b520e045d084bd036a2e0c1e48322836b161c0d088210226201440487bd10221fc447f838d07fe0aba08ac1db022a))) (q (q (ReplayFast.packedGroup 6 0x71614882930c2a0e6c2a94023a3d6008a01cc00d005239cc01283cd0ba6008c58b80d306a60ab433e8c3b17d61c1c34f889321160d646204025822e003401c8024820b07cc2b0855f03ae07541cc80df0cb608240824025801a1a1c0124175818209fa012c02502ea0fd4011800d0e0e1a7c375855f0b2a43c40e281db03f2303c627848d138631541598bf0838b003438383530cfa0e345a581470d4e08420bac00d1ce60fd40118aeb163e07e434f816b8abe43c2012c025022f1a1c0064025801a009401cc3f50666008a012c00d0d0e224c01281b107ea00340118117002a0fd40fc8038822f034c156811717e100e61fa8023001a2d941698204804b003434383f5001a008c7398b1f15d6151c0fc400d801a00941e48d7723d600e207fc2ad0792411c15986a704c500e601c8025001a00a4030c3c906a6335423683228073018401c8c0916be00941e4800d056641346208c3b070a032461980d1178203ee3d186ab00d218dc16240f7840e065a030c02500c243a407d8b65007205d407d8b1f004a003482682b3189e123462a4039801a0ab4012d1eb0072009400680f702d619ec69080ff08da42ac4698ccd20e505ae01c80f721ce2bcc0068b831722100c46981cb0dd62e844e1807b170e224c5d140f7972203ec5cb4039a3d603dc006803903962fac07d8bf081ef47ac01280f7038a00e4006816b001a071e0d5816d0b7242ac823909b0d4e02741c040f7807200340e581c5038e30241708b5f004a00e47c6918906ca0ec400681f503ee07ec2ca852501ed07ee1ba800d004a00e47c68b17185202a460483dd06ca194c8058d0504fa095407bc16d041603dc62041f5804a00e40e381c516be0d945e08c09001a07440b68c4083a30b848208c32838f003401c8025038a071c0e5c67b06a635dc18783910d4e19a43b641c79f1a00340ba80fb16ca090c8f7816d18a9071601c80d30019031e6dc80c7026235ba0a7c0dd2235052e17681211e0900e68f5803881d30b2c12b80a9076e09ec43e80e90fbd03e63c28805082d017e170813e807300e4006805f01f22fac5ef8b0117ea052c5d78671064212345fb414b86ca2fac1668bdf07aa00940a58b4b08da42ac823909b214e2fdc5f987150d2a03240a485a9210210ec7c4414b97d6076c0a588ee81f3017c1b28039004a03e40a78c3b162e302417084b708da31020a7c02501f2017c1b28039001a0d4c2368cd52156411c84d8ccd0d2a1a9c06480650dbe234c07d8c4f163e2f1c62a82cd070503e602f83650072003407c814f18762f0458b8c090ce20b8425b8c40829f03e402f8039038a00341b2814f16a62d0c5b882e10ce212dc5b9414f801a076c0e38671029e2ed20e3c1db001a0d4c0e3867b11a635dc8888391015602840e58c1723de31a20e5c20100f6306a0e3c0fb022d0716006836503f62be207cc03923120ec402f8365004a003412b81c518762d7c58b8c090df2160c08983dd05c20bf409f87f70ffe028406c82ff109a30a42ac80f909c907161a98365038e07145a98b71040213e405080a9048619ec4698d7722220e4405541c583b607120e3ccdb06a60d945848aeb069610e41e98b2d0486067e2cc867b1aee0e4414b806f940a1b6202fc039004a003402f8beb1a422c045a581db06a6151c5d782cd04822fcc5f88ce511a61a540e3405f804a348402f803900de00320aac0a10a4d01be2a3889315f22f045e88b4317a6076c03d405f853200e4012800d06a60fb444984131a42067c23b867b11a635dc375839301560284143826d038e1a5402f8c3b00de2c5a02fc36b059a0f5c12b83b1064e1acc0e281f700c609d43ef87e30fd61fec3c7908105560bec18180c900be0834171810700060d540cc87150a5e12ec42887b70e9a08e40aa8d8a838f40ac14140ab9ab20afc055876e838b0a6447783fb103a207c7ce87bd092245441828b70833f045c1698c3b162e0364037411784862c7c627807b18a900e66f7802521ce06c4006811717d62fc41538038822f067c873811702ea0b841d8800d06ca3f5c05680a121c6041c2ce81a903620d4c68791031f1e11d437591110ca60bf40b987f70ffa1b8440187e5134a071407d90fb178d07160e581f4833f04540124175981203ec6074117804a003408a83ed051d00968f58a6d1522009455640f98cf61932012c0f9022e00940068a9f1a360ddc0cf8595208e03fc0ba867b08fd067e0a082e107aa0ec40148a45159619ec0d081c50402044c71387f7196a42b20bac353215600bc33a824882d719ec07f414f95f213e45e840ff86a642ac823862f061d03e6556800d004a045c44891891a360ddc6738a9f14ba03fc07c4117879e045c006414b903a3e746f98bf2822f35dc0144025804a045c55640d386a6104c0694117829600347d481171b0e22440ba8a6d15222914568835303ee104c0b580d31595052e1be8fa9001a0d4c449841301a6153474f85290a662b2a08bc143001903a63f588030f150036006811723d6311a053d08909de03a203cc08f033d009e4548eec801b47ac0138d47004e00341a48023022e2d7c10c8289181231041e485990c7a0d8c1c7871b206e14cc43388a70ec21bac3a64027822e2f046a18117004e30245c88bc1059e00340118599041e22943f787db0c7a0d8c128807f01e2) (ReplayFast.packedGroup 6 0x22e1ed82e10b460d7429a871b04c60cbc2ac882a80a7164c045897701c6097c218856902c2056c0f98187047a10cc24a80528863022c4bb825f0ace05840ad8242882b01845c78c311bf61eec7f88c9b0e81103e2d184c887fb0b841ae84b687df2ecc5de8bbf0be20b8425b43ab814201b21d1c13300f10e365a881e115c50d6657681e116c10c5618a8b5c86ab11d468f423984be03bc070823d1eca00aa07bc36f01ed05de2a18fdb08c1038e4bb816102b605dc07183ef01120eaa09bcf451b6e08e47b1401f86b2007c79c88830bb104be1f88d41078a02fc09783a30c0104be1e28259017e097c1c782930d9204bc015401f85e60d641fe87a30d56103c016813708160db400f413785e60d641fe90f10abe103c1c683c90ec6194c20a81371c961e041aa4137805a2adc5358ac10f02322c09b8aaa882b29545258a570f02322c5298def1461103e1fe91430f4e102e3c08550846708cc747440387b20f7454b43fd85e60d6482985d887f71df44a843eb9232119c32186070c0a223212fc25f01ba11c4058809e825f038409743438b460d0a119ce8304661d2c113889b1ce10f4e2ed85dd07f90f1e66b8da8875723dc31941b7876e15f40db43998efa2b4a1c7c259078a44e21c6c2f31a8e0d621c1c123025601841ac87a70706077c06b8c7b155217643bb8ab1055a2a5c553838981a20e121c1c7a70f710e063bb8aa286fb15ec2be8a4886b31e9c1ac427b8e4a1c8413d43598f021764091806114a60d563bb8ab1209a0ab45548909152d0d2e3be86668693296c0ee8a42868f02fc20543238eee2cba09bcdef148503be07880ef010608f2091c7a70f020c8c2bc8137025601845ae85a715561ddc62290e9209a2c548da81dd081e3e744438122864704dc1918904826f1e0409b4337866e1ac209bc347064604dc095802d069207740b382b3034d0d261a4834b06aa0acc2ae85b50956128434286950e461c7c0c186d486ab0d2415981a70b4232143dd8f9d1be615721a5c02d02cf150c0b343498566240a1a3c13700c20acc19043238f020c8c09b877722863112191c323026e04ac8a1834703ba077c03b81a6868f0d243c091430aba0f7c0688df30f9a1fc41a34349878a394405f865903a90d1e8a1889302de1684192c25705963fea191c13700c2450c190c7810d790c560f08ae8861702fc29342ed8af60d1a09bc12b00c214443be86670f0216ec3d4904d187a15dc29b82ed1632077418585a711ae12bc09b430b8b761ea44498c0b05da2c640ee83c90b321a1c3c4866f11ae23242588df3138e1f3434a87f111490bde29b8b1285cb1bb425f871705ca1b72176d0e900ee00b2143c53102a20c52095c28705da0a1c3c091eb175903de17383c70256424c09480f6850f1ddc17b8f3505ee0184143830b03be07745e290e915ed0c2e5a08b4703c20c2a143c28700c20c8c190809b209a1e045df8bbd12120ab45d94323850e0acc04d43218f022d02185d0e915bd0bde185877723d62a0a160c77715f90a1e3c0848281371e0435240618f02026c160806105ee2eb2030d06500c2426c85380db02b607cc044828680c30bd403086a485830b0404d889686171e0453a42c181360b0450182f793360bb63bb8bb08583026c3c08bad01fe1a920c6c2cf0999026e04d82f50581026e16090a72136036c0f98d2108da16e404d8781035616ec17182ed1e720bdc6f7903921562df420486a70d46027466686df031a0614111859f060710bc0ec42eda14e426c0a480c91a4211b45f48bdd17ca2f8c38d86a1038e411c5f38695123a44243a042e3a14e426c06d81f30112056c2dc83f31f320b4e11e80f2858b1ddc5ff42c18582026c4cd829685831e0404d8a868557020c06f80f0854f1ddc3be8bfe852f1ddc54a427f8efa2fb20b2c7771609026e3c083f3052e3f2c853909b01b607cc044815b050e026c13e82f481370fcc13f90a72136036c0f985b91f32022404d910703560a9c6b2830b055605948da42ab8d6e36a204dd09b0b720fcc65b809b1f2a32a2153d09b019216840b782cb0f490a663be8b18852f1e0450188d501fe15420c8c56d052d04ee09d8190852f164c89842918eee2e7a020c89f1809004e05e84d900260104079428f87a2040203ece6d18fa139c08e856300f901be855859911a6072c33d86df00de1c42143c5b907e63e64141c13d01e509fe1f582e706de220213ec88b00c109ee2318064820b3eac84980b5015a04120e2c67d014207143af427790a63212136c0bf0cfe0b044d6410183560fcc82390ab21360404853426385c20f6c8bb832484c302f407741f58e4a1c840ab81f484a70f7c76b4251800a0b0a121c59309c509061ca85f483d31aac8e383f108121d9c1ca8f0f1b320b0a0c7c089031e07a2108c82520fa18343684209a01635fc3684207a10a09da102c063201623c2100c151224a46620fdc15d22bd07e6170820f1922054489241f5857e4074218846e8203026c0804011802224920ebcfc30cfa105438341d58736122208bc5650ad60e2464f405f897a401c81b4039810600962a18554804706741898198801b045c00680250666008a012c039004a008c006867d1ce60f34383869f0abe16548788f3916be30246198c3b178203441c28c41056607140508b17181230ec1b2805f17d5)) (q (ReplayFast.packedGroup 6 0x2840838481236a17243bb8c3f097a0e241e0c2cb19c90e2634a849b092e1db2143c5a101960a041718321034e07742be85a302a232443e487cb0f7a3f8c26391c10142041c2408777227e30fa0a1c88711123e743de8df302850a063c089030196069c140828707e233543d186ab21e2053c190855d0ace157c0ee83890b42220c12c82111e1e04c42a484fa8713322c32986d4850f032c0d3890301360a1c19081dd0aba168c29a8196850f0a0403085b907e634841798f991f42036c25b42819206032c0d391a70b46140c2dd859f236a08f419081dd0502026c3d186ab0aba12ac2e488871112139c3de8c850b420a160f686d48503032c0d381dd0a0646d42d18280847b06ac2dc83f32156411c6908fa122663334353823c8503065c2ae42799766065c601417795ea07dc5824145910e22247ce87bd192210c20a1c4a715ed032e6f78143019617620a1c0cb02ee04567398418819737bc0bb859d0d3e045468780cb01a641347c687b90f022a1c2708a74819705dc687859d0d3e251c08a85a3028a050c1c180cb08060a040ef8287050a2a34545827915110a1e23284c914e60a1c53d428583be050c4a391030dd60a1485484f2850b168c54c8a9b04f22a72140c4030346140c0bd84650706168c5548a8714ea298c5538aa5152e12f41d88257046211ac0a882e119a20ada065c1771a1e051408a83830286167434f91030dd6293c5298a4b149a29441d48fd721c6028408380ca828b05dc4a38d0f1f1e167434f86532206183437583cf0eaa04540d490e91fae438c0508285020e0f04388805d07da1e040a242798a620a020a2c503028a09e45f38bdd02560e245f242798a0646d413c8495177905160a28b88892b2e3424a8c0489e7259c8a68c90878305dc8718107022a3e3c7eb8285014243a4687859d128e194c881860d0dd60f3c0d48711120e01741f687810a062dbc5a4827916b505de0bb83c10e7913b637d86630d390f060bb811509da0f045e685d30e260bd437b83fb03a615ba276c1770ced0af63a786fb05790a060ef819682ef37bc20582811bde102c3c08176832f15e447041778a0637bc09491b5011e240c2bc81150136168c2ae84ab08d613b419081a301a21ddc61f84bd070a05bc07b84130d4217a43498d751c0e3e0c39a88e91fb6216c45387d11efe255c26e82530a1a041c20f8149032e05dc1ab8f248253248409444ed920612ac04d8061208e023403e81051a42426c34a85a10bd21a4c0b780c90e82095c1d88d751ae20f6c1708819109d08c62558aa4822b08c408a82131c7a1762275c77d18791066873841884270f3c10942318f0238f433b8e3d081638f414082310ab90a0605e8526846343c42af8fab0f461aac2b38e3d120612ac0948211050238f428185e9011e18fc23780f31b821b547b080e10462369c11f83111ea6342c81e872889cf3e7428181a31c8a32443a78c01019e301223acf8d21d20066306859d03521c448278475003200842cd44e5870613040ee8a3689c7292453881a103ba29846a390a712ea2a0c0a4808b154513865318495152d135653181e11465133651b81e1150d132653b84ab14f113061c18061149d12fe047843301d912be047846f095e03ca25bc13106ea01e2257c0c90142073c85b84f0895314dc5f3448583e61402241c1b103ba0d62121c3cd0cfa0d4c34f875f0daa1b642af86070d4e051c03291470dbe0e6c3b74201841e0b841ad820084773fdc1cd89f8836b0fc41c78d4104761ce43298683036a02447d7416182c2090a0d7c53b035d0cee19d8a5e84030f7410044718766453a1ebccd50f51099e1eb8266834f1e040d343258e3200a213ec3db064903fe13e80fe80df450c03741e58bbe0792233c26d2321069637781a481ef25ac07b438f816e0e3a232c77b0051045e1cb8116889b0efc2e944458b4e1212209c5e5082510d60958bae87070bcc1c1401f85e6007a091c2f302450e7e1ed844c813302643b14345873e0d12193c3270f4910ce0478549085a120c22f899f08cd0fae0478549085a0faa15dc3e7078616542198e090ba6474c15d87631cc242fc43a876c8867023c2a48943085a24643218466808f023c023846e8073023c2a1846f01e6025405a80c103320c4401c8445086a1904232410d8df213040868c88885f18343864129811e04b4772854900f20664094837484f315e425e84e110b62184401883f06722d644cb8c02828b2f8c6168c271f1a438c3968c25020e1be426f814484eb168c2d38b5c815b0ec40fb8fcc809f04b427e804f1dca10bc05680c0833709e413a404f825a14f426181c31dca066c0cc8393015a020c0c74025a1c63f5c18880831f1a013c01241758b6a251c0d4853d1a9213f480a843320f611c40ba42fb86d20bea253c12b22a22ef224ac1a302a2022a0a5c15d0295124604784ea891b16843de8c850d811226170835d1e2906be047842d08be130c2da912f090611140908161835e0582241c08f085a44bc22f8445026112062a4900088ff2bc48e28afe8417082c5c691511701082e64281b7184a044c5f140fb84160e5407d446f811e03c2231c67b08771aac36a443988722d240ee8afe862b0c540ee81df162910e60ef81e115c110c632b8c00847b027411141878e4a055a0b0c5930ae611c412140e38342) (ReplayFast.packedGroup 6 0x14d41f681170afa37cc0cb87c90eae1ef404786871726470479e810701421204275915117da0b9c1e483a50f12460407640e3808203ec04280e316c232443e58fe302a2168c38d8f8923de1da427540ff91da454207dc0410196168c2e285c701f61e0c0f081df06b2018485590472136429c69087150d2a03240a48b270c1609ec41040fb8efa01040658b1905ea120a07cc3df048d038e02082f4810b010433b406d86b601b2020c04103d2010479c8041010a3cd41c14085808247ac020808521b60a5c020808521b60f8441780cb1186209c4ba885901c60df43858df30f921ef40d984f1190a02841928777159e07d40b1876e817f095c0fb82cb08ce08140688ce31bd6126c7ed8ee2810b021405f885901c60a5c8f7838081c7010406584e50eee138a05fc0cb214e01840a48777150629c455180e314910216020808505c6119c06580bf01d615f43b383a707ce386428180d7011e11bc293818101421bc40dc81510f761fd449688e481af20c406b80d281d7171c0ee8063106207dc06940d790f62252069c777169d021604280cb008d029e1018011014d02fe0b28813110a22b416080d10401021602083e71c32102406585030b7616e411e918b1aca167c01e85351b5101b61ef81f880d3018421c40418196010403680850f02072406b801f0b76140c29a8069039615340a0891b1c1d01a60e480d7003e01a451d8a8723de02fc0698a96819b1e0435040c78e42022e0ab86d480db1e0402080cb0a0628ec042835300da034c2ca904d03961a7c18c8377154a298c52980a9035616e48559047199a1a9c553822304621eac6ea406d8a6a140c2dd854d00da151c66a80d7003e17ea036c38300da2aa403d84c080db16ec44884cd15520ccc037806d09aa02a45524085881601063c0808500820d4c065808b0afa07740668d770cf6450c4698391074e072c88880ab018e02840dc87bb1f3a37cc2318bbd00f604aa066c53503ba15f42d18069017e034c2ca904d0d3e05142e480cd180247bc5f140cda09a034c2558c0323de2f92034c54707e21aac31f8069072a337205fc53503ba15f42d180bf055a031c0a185c90956309403d8be2818f30bc03d8be4817f077405f852b180102fe29a81dd0b4609e429a81dd0afa0f740a882148117021402080cb011602fc587868722862bc457f8b1123de2c1c2a3837f15ee1a541e040bf8a6a15e405f8af70a8e2c1c58883dd02a2233205fc5350b46065c588408b8196021402085c701161a1c8a1847e8117022c07d854721e203740648b070ace157c1c2869f1626023c2a480c701e5022e12181c9008d02163c080850082032c2d1808b0afa033405f8cd521e2241c5ac855f0a6a12ac34f85c9109646e2066d14300de072c5a4807b16b502fe06580410116021428180bf01a61654826869f047a2d2459c890716822d44642871b06ba0b843dd88031cdd02fe0658041011615f40d080850a0646d405f890716822d6c03d8b49019a0ab45a840cd96b21c6c2d184ab08d6172444388030e6a0e2c20b40bf8afa03fc85590470666426c85380bf04161c5434a80c902921eec140886709562474612408b95ca3354690806f0a6a2c4414384ab161d02163c0804106a6032c0428d770cf6450c469806f0722072c5a4911115ca2d6c1d580aa810b01041a980cb019a022c07d854707e2335435590f1029e03841c68ae50ace157c0758b5b026218fc2a4808509f503ae1fe84390c7e12c2066c2430081022e02080cb0116348415680d3120e08b45ad8ae507ee2d22045c5c70b7e171402080cb01d641340e38b49120e08b41c68b4115ca2d640d0808b07b6095c38d82e106ba0ecc2d1846b02a6051c06682a50542128c7ef832c819b168c170871b07b6068423581470116053412b835d076603342ac80f8819b033423581a107b6095c05482e10766168c15b91a103ce1d443a9886910e219843de880d0376043c1cf41538a160adc2a48d6a828f1294423884922ee3f8c2ac850e81d7171c2e2804101960a1c0758b5901fe02fa075c1a10b8e16fc2e2804106a6032c2d1834700c204ac483822d08720e3449d8b5b0e3602a41db8257079212f419a814d02a6023c59b83890192079c07586531b721d7c10e820f028e3d54353866887130f6c12b846b1bda1a6434d83890fda09f21c4c46b107620443d088630ea2108a19ac4bd07b611ac38d81a10b462474434887110de1ef441d8811101a0b940dd886307161d4c19a8111021610840f580cd0f410d1e28182f307de0d1c4858c0507ee2e121a3c34707fa2e321a3c1a107fa2d6c853814901150a1e2d18af715ca2c1c58883db208e018484d90a705c21c6c34a835d0192052413d832e8503168c47e427b9012202c3c8886f0aad01d603a90aa817f308c5ac8b8b185e2f9485590a71bf61c540a488ec80831e0406581a70afa0a04281804119aa1e8c35590f104be0c847a586d70daa157c2b481dd0c0a18a433581ef02de32443e4808f0f7a131c050848f097e03b422a85d5236a0f1a020c0cb034e0a0404d82e3064207741438651017e19fc6ac855d1be61f2c1a3826d100e3f8c1e28e5107361dbc38a827b02de054448e8040850f026c065828105c60c840d381dd0afa168c28185a1050e05bc1f6855d1be61f243e58f9d0f7a3f8c44384c72382)))) (q (q (q (ReplayFast.packedGroup 6 0x18c1138e8c803f14f40ca85190b3e03c404e8572803b00040f480011bde0bcc00a801d06f2104c4ba8349005e4724136832305da007c1d9804d00aa01746f987c90f7a06e405080be80bb00540de4055802a238a026c0150eee2e92017c001068637bc00a83490b762adc53e8ac114b61ddc0cb8ad50a520d4c127401d800237bc17980151e7247ac3b3832305da0e9c00e846705c603ac01787c90f7a05540dc402f803e00b6179887b01ae37cc148401f802a0c7200ec0011bde3ce4023800123d6436c6f783e70b7616e48558b7d047a429c84d82ab01b6359436f859f20320c0c0f940199d02170474140018f0216ec00087a9002a145c00e801904fe0a240914019803a005400085170b761ea43ab85d908da085c1a580190b4e1df446c804d024617ac82688d7119219cc042401d80021764016801d003e00540008517112616d42dd87a90efa23644b484f909d6130c017825d0a7a19bc02a85e10a450156340866f049100b600e85bb0002439c3d4401f802a000428b85bb0f52439c3be88d9111e11b4241401d802a000428b88930b6a16ec3d485d908da006410b877d11b225a427c84eb0b2a130c12e853d003a1d8437e8099014900661a585d90b761ea40ee8217053100063c08015003200040368353003e19c4159806102562f945a485a51be61f243de802d039635dc4698687128e19ec1c8911117022bfc30988d1015500b61598be3005a065c0b684a8803f2fa40918d4703ae450c826821304ea2e3c61391b51862021458a40018032005400f83530002067c00088930b6a19c4016846d02da0d4c17985a500ba015403483b301c601bc3dd8f9d00f2300c27c8c2e80f31cb46f985f311962eea037c72d041606e41e681c480d32c3c57b8b1105ee065a02acb5115ca13e45ad40018002072c037894718722d7458a915109f21eec6038f9d0a8e1042000c001162a309c2bc802d06a6103c61884ab00aa165434f823d171e2d746428c8b0f76194c7ce830f0c7e104202ad1b5052a30e2000cc27005a3e3461891b50001007e2058055034e007c00a85910ce2026c00c82e3064200542c8855d1be61f243de9151035e134202ac01f002a1644449816f0032102c44982f302ea0dd42f4869306ba3a9a00fc0150b2219c404d82f3003200b4481846d0642007c35a81a70aba46bc2da84ab09421a146f986950e461c7c3e48cc10f7a12341c8839b0372060c7cd401f802a1644016846d0642240c338809b0032157425584a10d2a33041c881c30bd21a4c75d4019802a007c036835300aa19c415985b500d2440c7c789470856006202ac015003e01b402a8be9005a048c6a390e9062901b606685910ce2048a00fc01f00aa01b41a9819e80db0bcc00f826d00da0f440d3810103ba0c82036c2f3003e09b42d080550b6a171c05e87d307220e54660876f1b0a102c353871f02ea055c05585e9040a3e141398dd880ab00542c8806f128e0c5200fc015005a007c02a846d0b6a0d4c02e86710486011a02ed10308ea3e3a02ac01f08da0c840ee81a702520bcc2e385c50bd21a4c2a18f82803f171400a8591184e30c40008b15062a33541998d212136071c064801e800311ac1a982f30352084c6878f8d0b3a0f3c8818f8f18fa3f5c8718bbf16ba30e437591110ca62e3c0508097020e0c44068825702e60ec419c80550db6017441c883d07da3fc404987fb10be301c31687411f9a043419e86210d320002016c02d155501061d884ec803f309c20a8c38802b1df400a806d0082032c03c8d4701fe0cec00f807a81ff0054036804120ee01ee72582a680f3005402080cb0b761ea4026807b209a01e203dc88f003d01e602080ff0a6a01b42dd87a9002a01340da88c90792032c46c88d70b46351c1a58483010a1d5c1e9859904321d844b486ff07ba05440f883091e0501363c08bec802b01b400a8d47009a01e4725810e80f301b402090db1c960fec03c856e809b01b400a80410196392c3da40158efa01040368d47069616ec3d480cb0b46235c46c81dd00f625a400a88c9009a0b543ab85350109013646b85bb0f520fc42d18535010a1d5c2cc80ff05b61bac3ae87610d02106c814876f03e2159c02640ff8f0213aa042c57d04ed01ee065804100f22362036c06d0706010407f877d0082021403681170a0605f4065854f14be0c1c19d857d0b462a0403d8acd0bae15a456281971be62aec3e486870f7a4114468887e822f01b4087c0410e7903fe3be8a9281f705dc46e406d8efa01b203cc1dd23dd01b6042804107ce3f2c03685d307860b14020808500da174c1e1871301f60bd42b783df089a21941b883e71f9607dc03c88af144501e6020844d0ba60f0c43280cb0f6a0e4c1b885a306a20d3c38a814901fe073437b87c90f7a06dc083807880db010404280fb05ea0f9c7e580cb1c32043c0368b45176e47bc095406d87ce3f2c02081171e7201b208bcb4d17c20d8c0a88c910e3623aa036c3e71f96010403683c32306045c8f7807b0576306208bcb3d11be2d52036c56f00da0fea087cafb1606182c0368aec81f7021402080fb03ba0bd48f5856e81f7021402080cb23d61ed2042c77d0f0202140208aae810b1e043be808481c722240a187bd17ca454461740858082235c02085a3010a03ec0658b191786038c6058d2116c2) (ReplayFast.packedGroup 6 0x2bc04f84730d1102e601480b9052e30aa05cc0b91e6a003206bc115012d02e6179829501ae107461580b91bde2c8205cc0d7185616c46fa826f1822174c1df8b99219a317437a80b918ad09be62b826f16ce45d459083fd05323142137c0d7132e202c437903704de314214cc98701ad0a5614a83f50362025c06b85410b5e1de42e68c5c852f086400b821921ca211208ac1b102290a5614a90e50431045614a90e7022a00a214ac2190ef22b6c59a854b122d08660008218852300043bc81f8851f00040fc415f8002051a090c15f02424342095c12b002e28ca144c5890d39066e3e087bf0fca1fec0cd42878eea08120d3c533038901062c08040817f02fc0d380d108690a060ca827f80021de40a9427b83ce0eb41ea82771a9a02aa13cc1470ef2050a123c6090c1e1b6205bc779032900de1e283a5117e00dc05b8246847b3eb411e42778156060c0ed81e684eb02dc6da427386c6072a131c0c908dd0976071820f0395093e06490de848f0e4c793418f8312063a121c77903e9020e0418220847b23fc0fa423181c637cc0164173806608c2006ca93002e05ca000c001001900a6000802881b3000406c423380020c6a118c001118d08be0008dbc845b00046844229800245a2113c00119ed088e0008364843f00046b94219800235e210bc00114b908560008a6c842700045bf420b80022d0a104c00114fd08160008bd88403000425941f9800231da0fac00118b5079e0008b3283c3000429c41df800212ea0eec0010971075e0008bb483a3000458441cf80022f7a0e6c001181d072e0008c08838f000460f41c580022b2a0e0c001187506f60008c6c8373000459641b7800231020d9c00118e106be0008c728353000457541a780022d2a0cfc00116bd065e0008b76832b00045564183800231220c0c001185105f60008c4682f300045c1417780022a420bac00117d505ce0008bfa82df00045fe416d80022b420b2c001153d058e0008ad682ab0004522415380022b620a6c001170d051e0008ba8828b00045cb414380022e42098c001174d04ae0008af28253000458b412380022c0208bc0011655043e0008c66821b0004632410180022f1a07fc00115f103ee0008bd281d700045eb40e380022f0206bc00118b1034e0008b30819b000463540cb80023072060c001158502fe0008bf2815700045bc40739aba06ea028c051156100160bc8005058d014600080171891003e0008097162e02c40078b9117822d7c0068c490e9e06846208beb00a230241b280aa80a3000400687a90826000404b800d162e02c400783d100a230a40008beb001a312437a800f17220ecc0d08c4100e630ec05cc7870226137a039c00118660fb45f5800d18921bd45e08b9104ae2d7c1ef874f029603bc7ed807b010a029c03982cb0f623404031849b05be0ae4776407380022e445e08085014e41fa028c001012e2c5c058800f08ee011a007c00117822d7c5f58c41001e30241b281d0801f000400687a90002104c007826d1851003e0008c33001a31242c4874f034231045f5846b001e30ec3c3873510b5003e0008beb001a312437a84770296023c2a4846f05063f6c00780731ada014422f84f5045502c600080971882000400683d700023484604800d18922fac5e083650dea1c6c853909b0d6e036c242837501123d44107822f104a3d3a052c001001a0a3a030c1511f3a200c0304099859a418a04bc001012e099400b800d07a20404000800d01320294132809d0ef22de40ed87a90d56082416b8e6681571c6c0a88262814b00041b3800d013a1de45bc8bd903b60e1c633409d8002003482b4099800245b204bc77f0126025c0008779002e31ca04bc0010132024c3bc801718ee2ccc5d4809d16f202cc84d8d2117b20dd40648097183d027600081db0b560f641368c5b0b0e12ba04dcd4705e9026600080930ef2005c5fe409785a20c9a049c00121ca0032042c001172207dc5f5407b80020dac1b48bea80f300048b1406f80023792036c0010ef22de2034c0010ef22d7a030d1991da60caa02ec001181247bc5af405580023282017c001005d01362358107057900be0fb8b86805b000461940258d2a1eb200fc37908110076480801986b6101200ad0891bba0702000c015000200b400c801d23d60a9a00cc00107ce3fcc00084090002007400a8019005a009400f402da0a6048a00cc0011bde0f9c00e90db1e6a07a479c8165080e01840958e190afa0e4c1d3839701a6029c1ef85a703ba39f400f90a10b6a1c9c87c876f0c12006415f80a1016202e40dc80c10f7608a402a401f802a1ddc5fc401d803a1024000401d85e6007400f8379112600541cc401f803e47ac000401f80020dc400e835705e60fec1f382e11e723fdc43287b503ee007c58e856f03ba11c437b853d007a39c42e08062803f1ddc00a8300803b0bcc00e801f004b224c1bc401f8002007c7258f392392007458e80472392009200fc001003a2c7486d82f31bde19c4850821f1e721d9c05387270d4e0e4c2ef801f02ae1b6430482bf014202c405c80c1005e01342be84f10f763e7402a80c905e6035c01685a711ce073a02ac0ef0e8a03c2026c2f30582204c3bb80fa805f0bcc2e380eb00c61ddc0bb401f800200743388b1d1e7237bc02340198b76007c11980190b82)) (q (ReplayFast.packedGroup 6 0x5840358198821b0dac13941058ef209ba081c23f1dc9017e2d5805e812f0fd404b410187420d1207dc5ed03c903a628f8102809f0f6c0744039809e00e202fc1a300bd03ae1dc820681cb16042c4811681bf00f421a40dd85ae0b4410940d980e2440206bc0cb0019034e2b88c96815b04a40c18181005a06dc0e0874f19e602b441b40cf8306067c41b90b70461033636b800c804304f4146401b8042006c07240cb8d6600043d487750f4e1acc00083e71fee079c0b780cb1e72054c0af82d903ee37446bf915503f23bbc1f582288197000431e816f1e72057c46d82d906c102ce1bc81410d2608a414c80ab1c5101ce3f087bd00e502be33686a30da902b606787ba815705540bb8113038902a625e88b1116e11a439a40998e9e11ac45d8c7e807b00f43bc80e2807b02641048def01fe16240d08f39042602a40eb82e105e600f437a83b50e9e02b40fb87f70d3a200c329866302020b8c233820b0daa1b641ee89970f6203ec134847d0e4d02a686d8208813f03cc07880af096902663ba800c811b19e40ff870905b900de1c783f11a821ce412c81b5025e0f14441809f006e405c0784037835a00da03ec0d9030101e61d783b90285014e0298175075a048a029c3a9076604a201ec1d706ba10d200cc0010032071c0a9800d007a014c0dd807903ce05ac7d540798392060c1af81b10ce206bc13d888305ae051a029c20500a624840de81050156071c0e98167035d014e0c181e700a602ac13b8205038e0eb42c7881d1f3a0c140874053840a060c0e3909b214e411c85580c902921a5438a836b043e0dea01ec0010032003401e81af0b6a19c41028183038e0dd4177403d8002071c00c818300f2054c281809702de0b841d483d5007a02ac03e808d0a2a051c0de86930452043c0fa857f097a16a42358d47040a0b3412b8d371a760ada01ec26321bd006600081c702a63ce40a38f3502de00f40d78019100a202c3fc87cf015a08a45e680530156098c8cc405383ce06840e382e11e72051c1f2907105560e542fa8205043e08741ed91770596345a00cc1c70e36265c00c80ab040a0f941209070807b00040a98f35001a014c3f1803d0e2a0f9c164403d82de071c79c814703ee0d7417083b1013220143fc80ad05f21bac11481070a7a130c0ec803d09f6203c2af81f50bc602cc5e680a903cd02ce29e8f39028e0c5c10283e31c120e4c1ca81210c661cfc39c804b1b9502660e3801903d20812029c00102a6071c79a816f1e72051c20481f7163a02ac1ee835d05c20ec43fd8807015a0be43758229020e14f426184fb0abe178c395846f06ba0b8400c832f040a052470480dd03320e4c0c74041820e064200ec0df213500360b18001003a003485087a8801b0104075801d0166411c0cb821901960034170811506ae06cc820810c808300740598041031a3ef41f88297052a0b0a020c001022a0a9400e818d051e1d3c000821901960b841da8041019a2f34046919d0386256487e817d032e04c41c88395044e02841ea81a3058602640754041854208ec14786fb0b020ed410c80cb05c20bcc000811506ae3ec411782270d390076147811506ae0864065801d01660034170829102fa014c0698fb1179a069405c80cd026208bc0204053822a0a440be828f0166003437a83b50432032c170801d00a6476c0cb83dd03461d3c00083570b123b14098822f05121ec4113826904d6066c09f8107225e0332059c00104a20452029c001022a09440d9801d031a04541ab82190196003406b817d041a034c02980b320ba093c0cb40538432032c00683fd019a0a3c37a83b505c20074000811506ae08bc14382890fee089c4018053132e065a106c0d702fa38f400e40d787ea035a030c1a305c21ec4056825500c21fda00ec0eb0d2a000408a820d0e2a0074152c00d04a30dcc3d4401d85e6045410c80cb06ea007479c8130841b03ac147811506ae086406590ab032e08342da810d036603443bc90df02fa0dcc006420d8ede0f9c150418d851e06343bc817c831b08640c68f11022a4324062418d841a0a3c000811506ae08640658d4707e2065c1ee818d0b6a1ea41b98ec50ede0034098871505c21bd405690dd065906360d98251041a0a3c000811506ae086406587a90e360dcc71e8ec506620034369822f100a1bd40c642518432032c0a4815112ee065a0f8c3f103e20942150c29102f9086610c81158812045214bc17d012e058a10cc21902fa0dc40b1411b82360ba20b8c40906e205c4101c5b10b1a00a20b8c17121b6080c14b429986d205da14bc001052d07e60a381f90d1e089c354429788120dc40a94295872a3822101c77502c5010e1019089008603ca143c22f05f507f61f48efe824f049c37141bb87ae02aa0cdc3b1033606ea0efc47b116a3fe40ef418d8ff23f3204dc1750252072c27c81c0803f007c00086b30f51007e0c686b312ea026c00f418d80020db40c690cf0eea051a0c6cd4700020a1c132909b0192429c0a48d470b720f9400081ab0eea043c0e383db031a1fbc40381fd077a087c1b1851b06561c5416f82b90ee507f63ba800122ea079c087909b0192071c1ed818d0fda06841678d470d6e05bc1709177041e345a09dc3c503fa04ea137c0e3038206dc0cf81d30395002e0059022822b00043d4409f84b6) (ReplayFast.packedGroup 6 0xd741ee874f07c607dc03086710371016e065801880b305c407f8f3902560db402bc12304ca010c018403f9a8e2244004c67107e21e8c355814f0302000402881430cc6024436a86d7007e369c7b3860503e2019400483d1020242d2004c0e1023e3364685840c800b0fc435590470ce2053c0008051030204a42c3802d08d6067c0d181b721e2157c2b387a30012050c03e8663190a02b47d987bb0f821bac7ce883f0daa1b5c320863f1922121c6d381cb083e00140f886f509fe03841a6812702e9002600080510ce206dc3d186ab208e0fc47e7803700120cfc0ba82110dea01ec75340418d2602ac0a08e308067035c02080290ef2065401985b92072124c3934041805225f40a9403381ae015c10483e700663c740bb40339e72085412b803502ca00cc0a983b90e9e03040b6802905e60b8437a835d2082085c0d591750b7242ac8238155199a41f435381a107fa1ca46fe81c50dca1fdc2c9857300820bf202bc3e3006a059401980c102da351c3d186ab042e05ec1168f1d02a605dc10886f50912398c24f8e5e806b3ce40b680d706da08540bb802908ce07dc00382cb02e20822019c0292392035a018c2cb005707dc00140278ef2043a00bc0930301002602e81748007005c0048d9500063b9c02b805900b6391c7658ee300563b7c44c8ee90e6e009a015c0091b2a0164765805b1dc618e402b8e4700063b9c3a1873b1dde409c778401780063b9c05c80091b2a00c47718017005200ac77480330c1210b409780d5038a3bbc379800102a500ce00480310006117a018c02b1dd2001c0048d9500063b9c2258ee100623bbc85984d310521f1c0f0403180563ba4001803113fe31e44b2403180563ba430380091b2a112c7708033000e000c77380d5099e078401a88768057000c31d82f0804f111c77840098012116407e40098006002422982f080133b8c004800700c6009c776849b087a20cc42a86bb03ba018a013cee3000611740048ee1000e018c77390f91dd6009c77787430e5e17f476f8ef110460ad474290671d95009e77080630006117487c8eeb08f217fc7718009000e3b9c30385d10e921ccc76f8ef1056a035476584cf00ce4034212400980063b9c31186251de23b2c15a909c800f000c17880031dce14cc281812f000e114c22c8ee30a0a141c7788e470c52023c0e280290b26009a003c0fd00063b9c2998503000e0714014842d0b260024314802b1c8e009e013909c8057001c0018ee7005211dc29981c5085a3b846ca8033084e20b43ce80570101009e8108341098a13da004c0031dce140c77887af0a0a391c0048ee2800f03f46ca80030a06005c771862b004e1ebc0038e46804f000c07e8d950a06009c0ce80171dc600ac2258ee08057009c7238057002e3b8c31580031dce00cc01590d31ddd00ae36f88750c0e4094032836f06a62092013c017088e3b8a00bc07f00063b9c02d80271dc2033407385030a0e391c6858ecb048a08d430486291dbe03b486b83412042385c3598eef0062005c26b8019010211bc0798799012a01c40259013005603d408c40ed80063b9c0c28e470a0e03b2073c0e7025f000c2e840ed8ba2039e06680271dc2016c0018ee700c603b426780e703c103f600182f081db035c0018ee7048e035439f8eee81cf21cc7428443087e04bc24e8dea81ab000440040cd9de2000c3998ee681731ccc7784027800610dc03f841f08bd000e0138ee900c61b1400180cd0a7e018c0138ee9017237ac1198ee3217a009c12240b98172039c77140b9804e3ba4001824501aa03b466c861d1dda365405c806281cf000c0138245019a14fc85e4003804e3ba4066853f0006115c770806301ce371c31e81de81db3b7c01387471dd103360768ee308a2009c774824501e2018c06a81e3019903b60768ee100c6009c21b846101fa000c09880e71b8d04c60138ee903be009c31e8ee881fb03b4013843708c23b840318ee901fa37ac065823281fb140c0138ee90c3e039c6e388b5205e208c0338e851d9610f406a849b1dd903b622b84491dc6009c77481310a7604f4076802701f903b60318deb046603b435f848b1dd504f622b8d9508923b8c02d80271dd2187c28184431066215403181e31dda126c0ee41318262115c2248027147200a2098c4571b2a1124771805b004e3ba430f80631156064c70b8031010203c43cb8e850882126c77680fd81aa0912013c02708b63652013c063089e3b8c098854b01fa1154770803300b6020401487990f3611dc7f58855085208042fc849b004d04c607e844f1dc61154770803300b601fc00680f1025e02043cc87971fd63a1422084ad093610a48628eec81fb113c771845501fa3b82097c6210c4a3bb406a8eca81fb1acc0b980fd1dd6188415140fd8d6605cc77586cd1dda02e624d81dd20be321a049c12f0ef202e404981f4817302e41f989910ba20074014815b03160a0a05cc7790efe02e472a8b690262076c07e8b2282631de43bf80b91caa2da447c8bc901fa1e346268df31f3a2074133412f828a1de48728b9a824332f404f411b87da0b9c08d411787760ee40954115828606043318115061a42ea08ac143030201f48d44113882608948148d590e42055a035c1430396067c0718133005a034413e87f30f9e466412981b7029216d429e84cb0986))) (q (q (ReplayFast.packedGroup 6 0xfcc84d90a708da42ac03a80db090a02c40868089005200cc0798461004a01243138a0f1aca0102019c08904ea00a6022803a803f0004019400d803e0034021826d0052010c0098d471e7211b400740438026029400f800d006a0f9400a904721561a9c853840905161f64020d09b01b6429c23681f30312061443a823701e500fe76782b10db100f68a5842f0db100ee02580f2806b25d400a81250009008e0a382cd040900762a58202802f03dc0024007806a005c01e80070875005e00e836d000a03dc1404007800e005c00e836d007d005e00e80171e6a005c0038023002a010c0344017802e008c00a822d02f6153401d8e5d1fea0a0200bc017006b1e9c00e401786ae194c0038023002a010400b8069006a010e0478779038206dc0e58645070900d601180150069005e00b800700f2008c00a80050ef2067c0e081b7028600b40d184450b0212f437980990eb2060405e805a8083001c00e803d007f001407b80b6807b001c0118015020900d62a6803b045a05ec01e8e3e803b00d40038755045200fc0208def002e008c00a819f038206dc0a1802d034611142c084bd0132060406184d9003a0982020c007007e37bc05b403f800e1d54011803f0452153401d8040807f005c0038023002a025c01f8409022e1d3c002800f033e07040db81750286021411181cb07e21bec1ee8060807f023c00b80070eaa00541148693007e0f9c86d81e9014e3864115403f800a0dd201ec023002a08b40bd88910a9a00ec72e837700ee00a200bcf39002e0a0201dc1a70a51005e01d8265000e1d3c01180151e7200e402b80e50616005c0348043007e00f2021c1db039607040db802d08d6017a01fc015007600dc00380231e72041201ec097013500e605d8038807709940038023002a00d401d8f39000a067c0e081b7005a0f2c05d80f7034616ac2c084bd0a660c2c0df8175009a005a01dc03b1e72001201dc0351bde065201ac779000f00043598019000e008c01a83f5000a02ec0a9803989d203ca003c023000e00d600086b30032060c013d0db0069001e0118001035e057c359801907ea001416b800102be054c07b816f008607dc00340238d66008c449801880471de4013803d0046015c0b38194804700e401f8027007a06c400280151122132c379803b006e0484047828302d2150c011824d045500ee01e81b1002a22440478053007a050c33880e304ae00fc37981b1000a072c01380151122132c2c485b5007609741658f311e8a045418980ef05a6150c6b64053802a1d5402c4039807e00f4013801500d206c40028589077616d43bc81cb005a0f7437980530f921f343e787bd11661fc417288371f5a1d64050810b0222194c87880e301a201540a183c50cb200e202ac0a304e2197c32a826b03d60aa2029d0f1046100fe01e8779038100f63d380278eaa009c6f78893016616d4878889307ce1a4c11480151e72185c04780a70455009e449802680730754149402786ea005405b82230eaa1a4c114874f0b6a3514013805700a601543bc819f0382072c1ee82e113d643c43fb8f5f007a0bfc14e829f053638147b981591e9d009e3aa822904461a4c7538f5f07fe00e406184d904c21f0c00ec11d0e72000a00ac001006600042dc83f30356348488390a7213600740ad80db010e42ac074913305a60d54009d09b01b6004c2f78089016a03ca009c0130051000e0a180e3059605d404280031afe00546f084ef115e165c09b86fb0381009606e80e30596050a005c0df040900161408005004a0004690803f00c601c4690800107da015c06b806f00da224c209809705ce0dbc1e28027060a1f243de823d020e43b40058067203501c602b824300de01b413c824b0932043a005c36f07da01c4392821b03f6002a038c3ed1a460ca4033c1ed0e420b9c1f681ef119e1a8c069400b878a0dbc173811b044206b400585e704b6136c08f813b0269018e1408d210002001402c8056807f0a046908001000a015c01f805983b601b201fc00506d60162012c005050200fc12f8893012e0b9c1b78f81023e009201fc00505020fb406b88930826025c1b7803f0652348c80d403f81ae00fc351849303dd00fe20980c720510016140800501ae224c209800f0d561e8c03d86d50e4201640f68157007d001600280d680b722dc42f86ab0e9e1bcc25e8533015213742af841f13560e740c382be804b08e40ae840c800b0094355803708261e8c390808b007e0012012c2811a42067c1fc81b70b560dbc02b81a101c600b4012814300b61f4402ec00103060c2c0c0852d097a0e8c0e0405b85020dbc69083ed04a6052419482e91c06027a012c02d01ae104c071828106de34840cf83ed004a094c0a482e9010611bc07991b302fd009602b82811a42038c0cf802d01a2035c3e687f1004a0b2c3e687f10f92095c13284131a42067c1ef836f0002060c2c483bb0e9e0fb40d08073212e0abc37587210d2a022c08a402585023484132819f01c600b406880d707be028403e8025022501666a3800100ae035c20987a30d561c84045800500da0f6414282431b761de40a3405780ae027409440579e7204ac3d3805900ae03fa02cc05900ba01641da90530245016602c805a80bb0174762812a80bb035c02e8cd5035101761f181551f96048c37a805903a2) (ReplayFast.packedGroup 4 0x201c0ca8133000a0c7a007cf39000e04e402b80090d56004c00680010cb2023405081331122033a004c6d50dae18143298003002600340038017033e072c014802300ae002433889370c9e038c38a80af0cd6050c02781808013004c00b81b700061b5436b8605000e00a401181cb001a067c004800f006e3cac0ba80c90911003e0db800d033e068c0718015001d002600480030daa1b5c30280070052008c00b80010d2200ac08484908057001c0018013001a01ac00740098026000c00b81cb036e1c6c36a86d70c0a001c014802300ae00340cf8653015e19ac0a181810012013c07140238ca6024400089590b2e00e40e1869100460e44899876c8053005c0098194804f00947984023880224dc3248248802f0f9c0118f1d002d008e36b80c50c521b5430290a1000644cc032800700023ce40478da7003f03c407980950865005e204800306f10056006819f005a03442d681510e3646643e587d1100e0174002c3570a35000e00f80130002008c0288005004e005400b8002804f004c0ca80239126009a00fcf39000e46740024015800e00140a581c3025a040c1ca8f0e802709fc3bc83f50d66000400c8007002e00140a5919d02de43f40e1812d02be040c1ca81fd00464224015400d801a280c00980351a8e007c00a85b90d6e)) (q (ReplayFast.packedGroup 3 0x5e00a80090d560004002800b0d66000c00c80130396073c0e686f51e7216140a6802f04ae198c16580ea802b00243558001000a002c0018015039e09b40a684670061005600280090d56001c0018f1104da003c1f387d9011e007a007c00100160dd401340058f4e004c0ca80050026050c00486ab01c6095c00386b300060064006892100ae162400781b70b6a14f42618337004a097403581150e7e3cfa007c00d0026067c00486ab01c600b406880050286000c0e58695004a03e2002c0090d4e1a8c35580070006004c00683c51e72067c0e580e3005a0344007806505d61c0486080fb0e2a06dc0a891990f96) (q (ReplayFast.packedGroup 2 0x5d405f8def1e720d8c107801102f20b2c69a4007802e002435580031e2200540028007001e37bc2048011801a011c1bc40078d66000c00c86f50026002435580031e7209740168001000a002c006819f01a20dd400b8f11000e0d7424481b71e9e38042da84c3007a1b7c008801b0ede00fc1c880d90041) (ReplayFast.packedGroup 1 0x3003a0002001c5d10003035c00a80090d560004002800b0006004c0068017000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29275 : (runProg 6 (evenMask 217) (s29275,get4 s29275 0) p29275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [60] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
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
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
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
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h80 h88 h100 h103 h104 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29275 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z928,(R Z4635 u103 103),Z928,Z928⟩,⟨Z1627,Z5654,Z1627,Z1627⟩,⟨(R u49 Z2530 49),Z7096,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3739,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1127,(R Z4975 u12 12),Z1127,Z1127⟩,⟨Z1945,Z6010,Z1945,Z1945⟩,⟨Z2777,(R (R Z7415 u80 80) u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),(R Z4115 u12 12),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1332,Z5122,Z1332,Z1332⟩,⟨Z2188,(R Z6354 u88 88),Z2188,Z2188⟩,⟨Z2982,Z7519,Z2982,Z2982⟩⟩,⟨⟨Z564,Z4379,Z564,Z564⟩,⟨(R u29 Z1472 29),Z5432,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),Z6691,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7789,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z985 u84 84),Z4695,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1729,Z5703,Z1729,Z1729⟩,⟨(R u49 Z2587 49),Z7224,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z3835,Z247,Z247⟩,⟨Z1154,(R Z4998 u12 12),Z1154,Z1154⟩,⟨Z1996,(R Z6122 u88 88),Z1996,Z1996⟩,⟨(R Z2812 u63 63),(R Z7438 u80 80),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z489,(R Z4160 u103 103),Z489,Z489⟩,⟨Z1357,Z5161,Z1357,Z1357⟩,⟨Z2235,Z6426,Z2235,Z2235⟩,⟨(R u127 Z3038 127),(R Z7542 u104 104),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4439 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z5489,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R Z6806 u88 88),Z2382,Z2382⟩,Z3363⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1003 20),(R Z4914 u12 12),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1788 u36 36),Z5738,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2666 100),(R Z7304 u80 80),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z290,Z3954,Z290,Z290⟩,⟨(R Z1195 u88 88),(R (R Z5030 u12 12) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2090 45),(R Z6234 u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u64 Z2854 64),(R Z7472 u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z508,Z4219,Z508,Z508⟩,⟨Z1396,Z5224,Z1396,Z1396⟩,⟨Z2275,(R Z6502 u104 104),Z2275,Z2275⟩,⟨(R u60 Z3066 60),(R Z7572 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4519,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),Z5537,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u64 Z2452 64),(R Z6860 u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3712,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),(R Z4935 u12 12),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5823 u103 103),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2753,Z7390,Z2753,Z2753⟩⟩,⟨⟨(R u72 Z332 72),(R Z4087 u12 12),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1255 29),Z5060,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,(R (R Z6302 u80 80) u88 88),Z2159,Z2159⟩,⟨(R u113 Z2927 113),(R Z7502 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z543,Z4326,Z543,Z543⟩,⟨(R u60 Z1420 60),Z5264,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),Z6578,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7664 u88 88) u104 104),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z793,Z4548,Z793,Z793⟩,⟨(R u93 Z1580 93),Z5594,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z7054,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3577,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z933 u84 84),(R Z4644 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5658,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2551 113),Z7165,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3759,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1139,(R Z4982 u12 12),Z1139,Z1139⟩,⟨Z1960,Z6050,Z1960,Z1960⟩,⟨Z2781,(R Z7421 u80 80),Z2781,Z2781⟩⟩,⟨⟨Z465,Z4130,Z465,Z465⟩,⟨Z1342,Z5133,Z1342,Z1342⟩,⟨Z2199,Z6366,Z2199,Z2199⟩,⟨Z2992,Z7524,Z2992,Z2992⟩⟩,⟨⟨Z599,(R Z4392 u103 103),Z599,Z599⟩,⟨(R u29 Z1478 29),Z5455,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2339 45),(R Z6764 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3320,Z7825,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z991 20),Z4704,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1735 u36 36),Z5720,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2603 113),Z7245,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,Z3860,Z267,Z267⟩,⟨Z1169,(R Z5005 u12 12),Z1169,Z1169⟩,⟨Z2003,Z6150,Z2003,Z2003⟩,⟨Z2820,(R Z7442 u80 80),Z2820,Z2820⟩⟩,⟨⟨Z496,Z4169,Z496,Z496⟩,⟨Z1380,(R Z5170 u103 103),Z1380,Z1380⟩,⟨Z2239,(R Z6450 u88 88),Z2239,Z2239⟩,⟨(R Z3049 u124 124),Z7547,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4451,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),Z5501,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2393 45),Z6812,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3683,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1007 20),(R Z4919 u12 12),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u100 Z1846 100),Z5745,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2713 113),Z7309,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,(R Z4055 u12 12),Z300,Z300⟩,⟨(R Z1199 u88 88),(R Z5036 u12 12),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),Z6254,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2860 64),(R Z7486 u80 80),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z512,Z4227,Z512,Z512⟩,⟨Z1403,Z5236,Z1403,Z1403⟩,⟨(R u100 Z2283 100),Z6534,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7582,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z724,Z4526,Z724,Z724⟩,⟨(R u93 Z1533 93),Z5557,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2457,(R Z6951 u104 104),Z2457,Z2457⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1099,(R Z4959 u12 12),Z1099,Z1099⟩,⟨Z1871,Z5838,Z1871,Z1871⟩,⟨Z2762,(R Z7400 u80 80),Z2762,Z2762⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4094 u12 12),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1286 93),Z5067,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2165,(R Z6310 u80 80),Z2165,Z2165⟩,⟨(R Z2942 u125 125),(R Z7506 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z547,Z4336,Z547,Z547⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5283,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2319 109),Z6591,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u127 Z3255 127),Z7695,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4599,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5602,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z7082,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z953,Z4659,Z953,Z953⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5676,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7199 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),(R Z4986 u12 12),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1973 u104 104),(R Z6070 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2785,(R (R Z7428 u80 80) u88 88),Z2785,Z2785⟩⟩,⟨⟨Z477,Z4140,Z477,Z477⟩,⟨Z1348,(R Z5140 u103 103),Z1348,Z1348⟩,⟨Z2211,Z6386,Z2211,Z2211⟩,⟨(R Z2996 u124 124),Z7532,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z606,Z4404,Z606,Z606⟩,⟨(R u93 Z1484 93),Z5459,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R Z6790 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z995 20),(R Z4904 u12 12),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1755,(R Z5726 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2613 113),Z7275,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3873,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1173,(R Z5010 u12 12),Z1173,Z1173⟩,⟨Z2044,Z6182,Z2044,Z2044⟩,⟨(R Z2836 u103 103),(R Z7454 u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z500,Z4176,Z500,Z500⟩,⟨Z1384,Z5183,Z1384,Z1384⟩,⟨Z2243,(R Z6466 u88 88),Z2243,Z2243⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7553,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z671,Z4462,Z671,Z671⟩,⟨(R u29 Z1505 29),Z5519,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6819 u88 88),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1014 20),(R Z4925 u12 12),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u100 Z1853 100),Z5798,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2731 u125 125),Z7313,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z320,(R Z4068 u12 12),Z320,Z320⟩,⟨(R u20 Z1206 20),(R Z5042 u12 12),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2145,(R Z6263 u104 104),Z2145,Z2145⟩,⟨(R (R Z2888 u88 88) u128 128),Z7492,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z531,Z4236,Z531,Z531⟩,⟨Z1408,Z5247,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6542,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7586,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z750,Z4534,Z750,Z750⟩,⟨Z1552,Z5567,Z1552,Z1552⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R Z6976 u88 88),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3724,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,(R Z4964 u12 12),Z1111,Z1111⟩,⟨(R u109 Z1906 109),Z5853,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,(R Z7404 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R Z4100 u12 12),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1304,Z5091,Z1304,Z1304⟩,⟨Z2178,(R Z6315 u80 80),Z2178,Z2178⟩,⟨Z2952,(R Z7510 u88 88),Z2952,Z2952⟩⟩,⟨⟨Z555,Z4350,Z555,Z555⟩,⟨Z1445,Z5293,Z1445,Z1445⟩,⟨(R u109 Z2326 109),(R Z6617 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7725,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4607,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5620,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2517 113),Z7086,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,Z4676,Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5689,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,Z7206,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z3821,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,(R Z4993 u12 12),Z1148,Z1148⟩,⟨Z1978,Z6086,Z1978,Z1978⟩,⟨Z2803,(R Z7434 u80 80),Z2803,Z2803⟩⟩,⟨⟨(R Z483 u12 12),Z4155,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1353,Z5144,Z1353,Z1353⟩,⟨Z2218,Z6410,Z2218,Z2218⟩,⟨(R u60 Z3007 60),Z7537,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4427,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),Z5477,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z6798 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z999 20),(R Z4909 u12 12),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1782,Z5732,Z1782,Z1782⟩,⟨(R u113 Z2617 113),(R Z7294 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3877,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1190,(R Z5024 u12 12),Z1190,Z1190⟩,⟨(R (R Z2055 u8 8) u36 36),Z6195,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2846,(R (R Z7463 u80 80) u104 104),Z2846,Z2846⟩⟩,⟨⟨Z504,Z4195,Z504,Z504⟩,⟨Z1389,Z5211,Z1389,Z1389⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6482 u88 88),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u60 Z3061 60),Z7562,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z695,Z4495,Z695,Z695⟩,⟨(R u29 Z1509 29),Z5530,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6829,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R Z4930 u12 12),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1860 100),Z5807,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2748,Z7318,Z2748,Z2748⟩⟩,⟨⟨(R Z325 u8 8),(R Z4077 u12 12),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u20 Z1214 20),(R Z5049 u12 12),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2154,Z6278,Z2154,Z2154⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z7496,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z536 u12 12),Z4314,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1414,(R Z5260 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2307 45),Z6550,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3183,(R Z7633 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R Z774 u80 80),Z4539,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1556 29),Z5579,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),(R Z7013 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1118,(R (R Z4971 u12 12) u103 103),Z1118,Z1118⟩,⟨Z1936,Z5974,Z1936,Z1936⟩,⟨Z2773,(R Z7408 u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z420 1),(R Z4106 u12 12),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1328,Z5110,Z1328,Z1328⟩,⟨Z2184,(R Z6330 u80 80),Z2184,Z2184⟩,⟨(R u60 Z2962 60),Z7515,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z560,Z4362,Z560,Z560⟩,⟨(R (R Z1463 u84 84) u124 124),Z5305,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2331 45),Z6658,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7738,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z900,Z4616,Z900,Z900⟩,⟨Z1623,Z5641,Z1623,Z1623⟩,⟨Z2522,Z7090,Z2522,Z2522⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z930 u84 84),(R Z4636 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5655 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R Z7107 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3741,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1128,(R Z4977 u12 12),Z1128,Z1128⟩,⟨Z1946,Z6030,Z1946,Z1946⟩,⟨Z2778,(R Z7416 u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z447 65),(R Z4116 u12 12),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1333,Z5123,Z1333,Z1333⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,⟨Z2989,Z7520,Z2989,Z2989⟩⟩,⟨⟨Z593,Z4380,Z593,Z593⟩,⟨(R u29 Z1473 29),Z5438,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),Z6734,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3284 64),(R Z7800 u104 104),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z986 u84 84),Z4696,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1730,(R Z5717 u103 103),Z1730,Z1730⟩,⟨(R u49 Z2589 49),(R Z7232 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z255,Z3840,Z255,Z255⟩,⟨Z1155,(R Z5000 u12 12),Z1155,Z1155⟩,⟨Z1998,Z6130,Z1998,Z1998⟩,⟨(R u127 Z2815 127),(R Z7439 u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z491,Z4163,Z491,Z491⟩,⟨Z1358,Z5163,Z1358,Z1358⟩,⟨Z2236,Z6430,Z2236,Z2236⟩,⟨(R u127 Z3042 127),(R Z7543 u104 104),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4442,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),Z5494,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z6807,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1004 20),(R Z4915 u12 12),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1789 u36 36),Z5739,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7305 u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z291,(R Z4051 u12 12),Z291,Z291⟩,⟨(R Z1196 u88 88),(R (R Z5031 u12 12) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2110 109),Z6238,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2856,(R Z7477 u80 80),Z2856,Z2856⟩⟩,⟨⟨Z509,Z4220,Z509,Z509⟩,⟨Z1400,Z5230,Z1400,Z1400⟩,⟨(R u100 Z2277 100),Z6510,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u60 Z3068 60),(R Z7574 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4520,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1530 93),Z5538,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2453,Z6876,Z2453,Z2453⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3713,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1091,(R Z4955 u12 12),Z1091,Z1091⟩,⟨(R u100 Z1868 100),(R Z5826 u103 103),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2754,Z7392,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z334 72),(R Z4088 u12 12),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1260 29),Z5061,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2160,(R Z6305 u80 80),Z2160,Z2160⟩,⟨(R u113 Z2928 113),(R Z7503 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z544,Z4327,Z544,Z544⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5266,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2315 109),Z6579,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7675 u88 88),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z798 u8 8) u12 12),(R Z4590 u103 103),(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨(R u93 Z1581 93),Z5599,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),(R Z7068 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z934,Z4651,Z934,Z934⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5659,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2552 113),(R Z7188 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3763,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1140,(R (R Z4983 u12 12) u103 103),Z1140,Z1140⟩,⟨Z1969,(R Z6054 u88 88),Z1969,Z1969⟩,⟨Z2782,(R (R Z7423 u80 80) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z466,Z4131,Z466,Z466⟩,⟨Z1344,Z5134,Z1344,Z1344⟩,⟨Z2204,(R Z6370 u104 104),Z2204,Z2204⟩,⟨(R Z2993 u124 124),Z7525,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z600,Z4395,Z600,Z600⟩,⟨(R u29 Z1479 29),(R Z5456 u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2356 109),Z6765,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3325,Z7835,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z992 20),Z4714,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1736 u36 36),Z5721,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2604 113),(R Z7265 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3861,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1170,(R Z5006 u12 12),Z1170,Z1170⟩,⟨Z2032,Z6154,Z2032,Z2032⟩,⟨(R u127 Z2822 127),(R Z7444 u80 80),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z497,Z4171,Z497,Z497⟩,⟨Z1381,Z5173,Z1381,Z1381⟩,⟨Z2240,(R Z6454 u88 88),Z2240,Z2240⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7548,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4452,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z5504,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),Z6813,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1008 20),(R Z4922 u12 12),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u100 Z1847 100),Z5748,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2714 113),Z7310,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z315,(R Z4056 u12 12),Z315,Z315⟩,⟨(R u20 Z1202 20),(R Z5037 u12 12),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2122 109),Z6255,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2863,(R Z7489 u88 88),Z2863,Z2863⟩⟩,⟨⟨Z524,Z4231,Z524,Z524⟩,⟨Z1404,Z5242,Z1404,Z1404⟩,⟨(R u100 Z2286 100),Z6535,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u60 Z3072 60),Z7583,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z729,Z4527,Z729,Z729⟩,⟨(R u93 Z1534 93),(R Z5559 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6952,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,(R Z4960 u12 12),Z1105,Z1105⟩,⟨(R u45 Z1873 45),Z5843,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2763,(R Z7401 u80 80),Z2763,Z2763⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R Z4095 u12 12),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u93 Z1287 93),Z5068,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2166,(R Z6311 u80 80),Z2166,Z2166⟩,⟨Z2946,(R Z7507 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z548,(R Z4338 u103 103),Z548,Z548⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5286 u103 103),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2321 109),(R Z6603 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7703,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4602,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5603,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),(R Z7083 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z4666,Z954,Z954⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5682 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7200 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z218,Z3811,Z218,Z218⟩,⟨(R Z1145 u88 88),(R Z4987 u12 12),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1974 u104 104),Z6074,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2786,(R (R Z7429 u80 80) u88 88),Z2786,Z2786⟩⟩,⟨⟨Z478,Z4143,Z478,Z478⟩,⟨Z1349,Z5141,Z1349,Z1349⟩,⟨Z2212,Z6390,Z2212,Z2212⟩,⟨(R Z2998 u124 124),Z7533,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z607,Z4414,Z607,Z607⟩,⟨(R u93 Z1485 93),Z5460,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),(R Z6791 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z996 20),(R Z4906 u12 12),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1756,(R Z5727 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2614 113),Z7285,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z281,Z3874,Z281,Z281⟩,⟨Z1174,(R (R Z5021 u12 12) u103 103),Z1174,Z1174⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z6186 u88 88),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2840,(R Z7458 u80 80),Z2840,Z2840⟩⟩,⟨⟨Z501,Z4182,Z501,Z501⟩,⟨Z1385,Z5185,Z1385,Z1385⟩,⟨(R u60 Z2245 60),(R Z6470 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7554,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z682,Z4463,Z682,Z682⟩,⟨(R u29 Z1506 29),Z5521,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),(R Z6822 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3413⟩⟩,⟨⟨⟨Z87,Z3690,Z87,Z87⟩,⟨(R u20 Z1015 20),(R Z4926 u12 12),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u100 Z1854 100),Z5800,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2734,Z7314,Z2734,Z2734⟩⟩,⟨⟨(R Z321 u8 8),(R Z4070 u12 12),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u20 Z1208 20),(R Z5043 u12 12),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2150,Z6266,Z2150,Z2150⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7493 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z532,Z4246,Z532,Z532⟩,⟨Z1409,Z5253,Z1409,Z1409⟩,⟨(R u45 Z2300 45),Z6543,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7609 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z771 u80 80),Z4535,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1553,Z5572,Z1553,Z1553⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),(R Z6979 u88 88),(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,(R Z4967 u12 12),Z1114,Z1114⟩,⟨(R u109 Z1917 109),Z5855,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,(R Z7405 u80 80),Z2770,Z2770⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R Z4102 u12 12),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1307,Z5097,Z1307,Z1307⟩,⟨Z2181,(R (R Z6318 u80 80) u104 104),Z2181,Z2181⟩,⟨(R u60 Z2958 60),Z7512,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z556,Z4351,Z556,Z556⟩,⟨Z1451,Z5298,Z1451,Z1451⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6618 u104 104),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7727,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4608,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5627 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2518 113),(R Z7087 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,Z4686,Z982,Z982⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5693,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7207 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1149,(R (R Z4994 u12 12) u103 103),Z1149,Z1149⟩,⟨Z1983,Z6106,Z1983,Z1983⟩,⟨Z2806,(R Z7435 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R Z485 u12 12),Z4156,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1354,Z5146,Z1354,Z1354⟩,⟨Z2222,Z6414,Z2222,Z2222⟩,⟨(R u60 Z3009 60),(R Z7539 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4428,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1490 93),Z5479,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z6799,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1000 20),(R Z4910 u12 12),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1783,Z5733,Z1783,Z1783⟩,⟨Z2628,(R (R Z7295 u80 80) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z287 72),Z3878,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1191,(R Z5025 u12 12),Z1191,Z1191⟩,⟨(R (R Z2056 u8 8) u36 36),Z6198,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R u64 Z2848 64),(R (R Z7465 u80 80) u104 104),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z505,Z4209,Z505,Z505⟩,⟨Z1391,Z5217,Z1391,Z1391⟩,⟨(R u100 Z2270 100),(R Z6483 u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u60 Z3062 60),(R Z7567 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z696,Z4496,Z696,Z696⟩,⟨(R u29 Z1510 29),Z5533,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z6833,Z2435,Z2435⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R Z4931 u12 12),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1864 100),Z5809,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2749,(R Z7332 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u72 Z328 72),(R Z4078 u12 12),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1216,(R Z5052 u12 12),Z1216,Z1216⟩,⟨Z2156,Z6282,Z2156,Z2156⟩,⟨Z2893,Z7497,Z2893,Z2893⟩⟩,⟨⟨Z539,Z4316,Z539,Z539⟩,⟨(R u20 Z1415 20),Z5261,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2309 45),Z6554,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3202,(R (R Z7635 u88 88) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z780,Z4540,Z780,Z780⟩,⟨(R u29 Z1564 29),Z5582,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z7028,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1119,(R Z4972 u12 12),Z1119,Z1119⟩,⟨Z1937,Z5978,Z1937,Z1937⟩,⟨Z2774,(R Z7409 u80 80),Z2774,Z2774⟩⟩,⟨⟨Z429,(R Z4107 u12 12),Z429,Z429⟩,⟨Z1329,Z5111,Z1329,Z1329⟩,⟨Z2185,(R Z6334 u80 80),Z2185,Z2185⟩,⟨Z2965,Z7516,Z2965,Z2965⟩⟩,⟨⟨Z561,Z4363,Z561,Z561⟩,⟨(R (R Z1464 u84 84) u124 124),Z5308,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2332 45),Z6666,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3280 64),(R Z7741 u104 104),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z901,(R Z4623 u103 103),Z901,Z901⟩,⟨(R u64 Z1624 64),Z5643,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2525 49),Z7091,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z931 u84 84),(R Z4642 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5656,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2549 113),Z7125,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3756,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1131,(R Z4979 u12 12),Z1131,Z1131⟩,⟨Z1948,(R Z6042 u80 80),Z1948,Z1948⟩,⟨Z2779,(R Z7417 u80 80),Z2779,Z2779⟩⟩,⟨⟨Z455,Z4123,Z455,Z455⟩,⟨Z1335,Z5125,Z1335,Z1335⟩,⟨Z2197,Z6359,Z2197,Z2197⟩,⟨Z2990,Z7522,Z2990,Z2990⟩⟩,⟨⟨Z594,Z4386,Z594,Z594⟩,⟨(R u29 Z1474 29),Z5443,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z6735,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3317,(R Z7809 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z988,Z4702,Z988,Z988⟩,⟨(R Z1733 u36 36),Z5718,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2591 49),(R Z7235 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z256,Z3854,Z256,Z256⟩,⟨Z1158,(R Z5003 u12 12),Z1158,Z1158⟩,⟨Z1999,Z6131,Z1999,Z1999⟩,⟨Z2817,(R Z7440 u80 80),Z2817,Z2817⟩⟩,⟨⟨Z492,Z4164,Z492,Z492⟩,⟨Z1359,(R Z5167 u103 103),Z1359,Z1359⟩,⟨Z2237,Z6434,Z2237,Z2237⟩,⟨(R u127 Z3043 127),(R Z7544 u104 104),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4444,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5497,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2384 45),Z6808,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1005 20),(R Z4916 u12 12),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u100 Z1800 100),Z5741,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2682 49),Z7307,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z293,(R Z4052 u12 12),Z293,Z293⟩,⟨(R Z1197 u88 88),(R (R Z5032 u12 12) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),Z6242,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2857 64),(R Z7481 u80 80),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z510,(R Z4223 u103 103),Z510,Z510⟩,⟨Z1401,Z5231,Z1401,Z1401⟩,⟨(R u100 Z2279 100),Z6521,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7575 u88 88),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4523 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1531 93),Z5540,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u64 Z2454 64),(R Z6944 u80 80),(R u64 Z2454 64),(R u64 Z2454 64)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3715,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R Z4957 u12 12),Z1095,Z1095⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5828 u103 103),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2755,(R Z7398 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4091 u12 12) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1267 29),Z5062,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2161,(R Z6306 u80 80),Z2161,Z2161⟩,⟨(R u113 Z2933 113),(R (R Z7504 u88 88) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z545,Z4328,Z545,Z545⟩,⟨(R u20 Z1424 20),Z5280,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2317 109),Z6582,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3209 u125 125),(R Z7680 u88 88),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R (R Z799 u8 8) u12 12),(R Z4592 u103 103),(R (R Z799 u8 8) u12 12),(R (R Z799 u8 8) u12 12)⟩,⟨(R u93 Z1582 93),(R Z5600 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),(R Z7071 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,Z4655,Z936,Z936⟩,⟨Z1659,Z5661,Z1659,Z1659⟩,⟨(R u113 Z2553 113),(R (R Z7190 u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3767,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1142 u88 88),(R Z4984 u12 12),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1971 u104 104),Z6062,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2783,(R (R (R Z7426 u80 80) u88 88) u104 104),Z2783,Z2783⟩⟩,⟨⟨Z469,Z4134,Z469,Z469⟩,⟨Z1345,Z5136,Z1345,Z1345⟩,⟨Z2209,Z6378,Z2209,Z2209⟩,⟨(R Z2994 u124 124),Z7528,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z601,Z4401,Z601,Z601⟩,⟨(R u29 Z1481 29),Z5457,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2357 109),(R Z6782 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3327,Z7844,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨(R u20 Z993 20),Z4715,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u100 Z1749 100),Z5723,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2605 113),(R Z7267 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3866,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1171,(R Z5007 u12 12),Z1171,Z1171⟩,⟨Z2033,Z6158,Z2033,Z2033⟩,⟨(R u127 Z2828 127),(R (R Z7445 u80 80) u104 104),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z498,Z4172,Z498,Z498⟩,⟨Z1382,Z5178,Z1382,Z1382⟩,⟨Z2241,(R Z6458 u88 88),Z2241,Z2241⟩,⟨(R u60 Z3054 60),Z7549,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4454,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),Z5510,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2397 45),Z6815,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1009 20),(R Z4923 u12 12),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u100 Z1848 100),(R Z5794 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2719 113),Z7311,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z316,(R Z4062 u12 12),Z316,Z316⟩,⟨Z1203,(R Z5038 u12 12),Z1203,Z1203⟩,⟨Z2133,Z6258,Z2133,Z2133⟩,⟨Z2867,Z7490,Z2867,Z2867⟩⟩,⟨⟨Z528,Z4233,Z528,Z528⟩,⟨Z1406,Z5243,Z1406,Z1406⟩,⟨(R Z2291 u124 124),(R Z6538 u104 104),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u60 Z3076 60),Z7584,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z747,Z4531,Z747,Z747⟩,⟨(R u93 Z1535 93),(R Z5560 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6956,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1107,(R Z4961 u12 12),Z1107,Z1107⟩,⟨(R u45 Z1886 45),Z5845,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2764,(R Z7402 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4096 u12 12),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1292 93),Z5069,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2174,(R Z6313 u80 80),Z2174,Z2174⟩,⟨(R u60 Z2949 60),(R Z7508 u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z550,Z4343,Z550,Z550⟩,⟨Z1440,(R Z5287 u103 103),Z1440,Z1440⟩,⟨(R u109 Z2322 109),(R Z6606 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7719,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4603,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5604,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2515 113),Z7084,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,Z4667,Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5685 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z7202,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3816,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,(R Z4989 u12 12),Z1146,Z1146⟩,⟨Z1975,Z6078,Z1975,Z1975⟩,⟨Z2787,(R (R Z7431 u80 80) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z479,Z4147,Z479,Z479⟩,⟨Z1351,Z5142,Z1351,Z1351⟩,⟨Z2213,(R Z6402 u88 88),Z2213,Z2213⟩,⟨Z2999,Z7534,Z2999,Z2999⟩⟩,⟨⟨Z611,Z4415,Z611,Z611⟩,⟨(R u93 Z1486 93),Z5462,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),(R Z6794 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z997 20),(R Z4907 u12 12),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1763,(R Z5728 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2615 113),Z7290,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3875,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1186,(R Z5022 u12 12),Z1186,Z1186⟩,⟨(R (R Z2053 u8 8) u36 36),Z6191,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2843,(R Z7459 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z502,Z4183,Z502,Z502⟩,⟨Z1386,Z5188,Z1386,Z1386⟩,⟨(R u60 Z2248 60),(R Z6474 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7555,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z684,Z4471,Z684,Z684⟩,⟨(R u29 Z1507 29),Z5527,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6823 u88 88),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3417⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨Z1042,(R Z4928 u12 12),Z1042,Z1042⟩,⟨(R u100 Z1858 100),Z5802,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2743,Z7315,Z2743,Z2743⟩⟩,⟨⟨(R Z322 u8 8),(R Z4071 u12 12),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1210,(R Z5045 u12 12),Z1210,Z1210⟩,⟨Z2151,Z6270,Z2151,Z2151⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z7494,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z533 u12 12),Z4247,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1412,Z5254,Z1412,Z1412⟩,⟨(R u45 Z2301 45),Z6546,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3158,(R Z7610 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z772 u80 80),Z4536,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1554 29),Z5575,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),(R Z6984 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1116,(R Z4968 u12 12),Z1116,Z1116⟩,⟨(R Z1920 u103 103),Z5858,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2771,(R Z7406 u80 80),Z2771,Z2771⟩⟩,⟨⟨Z406,(R Z4103 u12 12),Z406,Z406⟩,⟨Z1321,Z5100,Z1321,Z1321⟩,⟨Z2182,(R Z6323 u80 80),Z2182,Z2182⟩,⟨(R u60 Z2959 60),Z7513,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z557,Z4352,Z557,Z557⟩,⟨(R (R Z1461 u84 84) u124 124),Z5301,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2329,(R Z6619 u104 104),Z2329,Z2329⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7734,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z883,Z4614,Z883,Z883⟩,⟨Z1606,Z5633,Z1606,Z1606⟩,⟨(R u113 Z2519 113),Z7088,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z983 u84 84),Z4687,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5698,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),Z7209,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1151,(R Z4995 u12 12),Z1151,Z1151⟩,⟨Z1984,Z6114,Z1984,Z1984⟩,⟨(R Z2808 u63 63),(R (R Z7436 u80 80) u104 104),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z486,(R Z4158 u103 103),Z486,Z486⟩,⟨Z1355,(R Z5157 u103 103),Z1355,Z1355⟩,⟨Z2225,(R Z6418 u104 104),Z2225,Z2225⟩,⟨Z3019,(R Z7540 u104 104),Z3019,Z3019⟩⟩,⟨⟨(R Z616 u80 80),Z4435,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5483 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z6801,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1001 20),(R Z4912 u12 12),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1786 u36 36),Z5734,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z7298 u80 80),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u72 Z288 72),Z3879,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1192,(R Z5027 u12 12),Z1192,Z1192⟩,⟨(R u45 Z2084 45),(R Z6202 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2850,(R (R Z7466 u80 80) u104 104),Z2850,Z2850⟩⟩,⟨⟨Z506,Z4211,Z506,Z506⟩,⟨Z1394,Z5218,Z1394,Z1394⟩,⟨Z2272,(R Z6486 u88 88),Z2272,Z2272⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z7568 u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z714,Z4506,Z714,Z714⟩,⟨(R u93 Z1527 93),Z5535,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u64 Z2445 64),Z6834,(R u64 Z2445 64),(R u64 Z2445 64)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3708,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),(R Z4932 u12 12),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5812,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2750,Z7346,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z329 72),(R Z4079 u12 12),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u20 Z1219 20),Z5058,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2157,(R Z6294 u80 80),Z2157,Z2157⟩,⟨Z2916,Z7498,Z2916,Z2916⟩⟩,⟨⟨Z541,Z4318,Z541,Z541⟩,⟨(R u60 Z1417 60),Z5262,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2312 45),Z6558,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7637 u88 88),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z781,Z4546,Z781,Z781⟩,⟨(R u29 Z1565 29),Z5587,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),Z7029,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3512⟩⟩,⟨⟨⟨Z139,Z3737,Z139,Z139⟩,⟨Z1120,(R Z4973 u12 12),Z1120,Z1120⟩,⟨Z1940,(R Z5982 u88 88),Z1940,Z1940⟩,⟨Z2775,(R (R Z7411 u80 80) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),(R Z4108 u12 12),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,Z5113,Z1330,Z1330⟩,⟨Z2186,(R Z6342 u80 80),Z2186,Z2186⟩,⟨Z2978,Z7517,Z2978,Z2978⟩⟩,⟨⟨Z562,Z4364,Z562,Z562⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5423 u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2333 45),Z6674,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7761,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z926,(R Z4631 u103 103),Z926,Z926⟩,⟨(R u64 Z1625 64),Z5645,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2527 49),Z7093,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z932 u84 84),(R Z4643 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5657,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2550 113),(R Z7149 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3758,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1138,(R Z4980 u12 12),Z1138,Z1138⟩,⟨Z1949,Z6046,Z1949,Z1949⟩,⟨Z2780,(R Z7420 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z459,Z4124,Z459,Z459⟩,⟨Z1337,Z5127,Z1337,Z1337⟩,⟨Z2198,Z6362,Z2198,Z2198⟩,⟨Z2991,(R Z7523 u104 104),Z2991,Z2991⟩⟩,⟨⟨Z595,Z4388,Z595,Z595⟩,⟨(R u29 Z1477 29),Z5449,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),(R Z6736 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3319,(R Z7810 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z990 20),Z4703,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1734 u36 36),Z5719,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2602 113),Z7243,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z264,Z3858,Z264,Z264⟩,⟨Z1167,(R (R Z5004 u12 12) u103 103),Z1167,Z1167⟩,⟨Z2001,Z6146,Z2001,Z2001⟩,⟨(R u127 Z2818 127),(R Z7441 u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z495,Z4167,Z495,Z495⟩,⟨Z1360,(R Z5168 u103 103),Z1360,Z1360⟩,⟨Z2238,Z6438,Z2238,Z2238⟩,⟨(R u127 Z3044 127),Z7546,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4450,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1500,Z5499,Z1500,Z1500⟩,⟨(R u45 Z2386 45),Z6811,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1006 20),(R Z4917 u12 12),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1817 u103 103),Z5743,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),(R Z7308 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z298,(R Z4054 u12 12),Z298,Z298⟩,⟨(R Z1198 u88 88),(R (R Z5034 u12 12) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6246 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2859,(R Z7484 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z511,(R Z4224 u103 103),Z511,Z511⟩,⟨Z1402,Z5233,Z1402,Z1402⟩,⟨Z2281,Z6527,Z2281,Z2281⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7578,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z722,(R Z4524 u103 103),Z722,Z722⟩,⟨(R u93 Z1532 93),Z5554,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u64 Z2455 64),(R Z6947 u88 88),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1096,(R (R Z4958 u12 12) u103 103),Z1096,Z1096⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5830 u103 103),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2757,(R (R Z7399 u80 80) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4092 u12 12) u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1281 93),Z5064,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2162,(R Z6307 u80 80),Z2162,Z2162⟩,⟨(R u113 Z2934 113),(R Z7505 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z546,Z4334,Z546,Z546⟩,⟨(R u60 Z1426 60),Z5281,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2318 109),Z6587,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u127 Z3254 127),(R Z7683 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z802 u8 8) u12 12),Z4595,(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5601,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2512 113),(R Z7080 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z941 20),Z4656,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5675,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7195 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z3773,(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨(R Z1143 u88 88),(R Z4985 u12 12),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1972 u104 104),Z6066,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2784,(R (R Z7427 u80 80) u88 88),Z2784,Z2784⟩⟩,⟨⟨Z476,Z4139,Z476,Z476⟩,⟨Z1347,Z5139,Z1347,Z1347⟩,⟨Z2210,Z6382,Z2210,Z2210⟩,⟨(R Z2995 u124 124),(R Z7531 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z605,Z4403,Z605,Z605⟩,⟨(R u29 Z1483 29),Z5458,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),(R Z6786 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3333,Z7846,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z994 20),Z4716,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u100 Z1753 100),(R Z5725 u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2612 113),(R Z7269 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3868,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1172,(R Z5008 u12 12),Z1172,Z1172⟩,⟨Z2038,Z6170,Z2038,Z2038⟩,⟨(R u127 Z2831 127),(R Z7451 u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z499,Z4175,Z499,Z499⟩,⟨Z1383,Z5181,Z1383,Z1383⟩,⟨Z2242,(R (R Z6462 u88 88) u104 104),Z2242,Z2242⟩,⟨(R u60 Z3055 60),Z7550,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4455,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),Z5516,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),(R Z6818 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1013 20),(R Z4924 u12 12),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u100 Z1852 100),Z5797,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2720 113),(R Z7312 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z319,(R Z4064 u12 12),Z319,Z319⟩,⟨Z1205,(R Z5040 u12 12),Z1205,Z1205⟩,⟨Z2136,(R Z6262 u104 104),Z2136,Z2136⟩,⟨(R (R Z2887 u104 104) u128 128),Z7491,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z529,Z4235,Z529,Z529⟩,⟨Z1407,Z5245,Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R Z6539 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7585,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z748,Z4533,Z748,Z748⟩,⟨(R u93 Z1536 93),(R Z5561 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z6968,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,(R Z4962 u12 12),Z1108,Z1108⟩,⟨(R u109 Z1905 109),Z5848,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,(R (R Z7403 u80 80) u104 104),Z2768,Z2768⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R Z4099 u12 12),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1293 93),Z5071,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,(R Z6314 u80 80),Z2175,Z2175⟩,⟨(R u60 Z2950 60),(R Z7509 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z551,Z4347,Z551,Z551⟩,⟨Z1442,Z5292,Z1442,Z1442⟩,⟨(R u109 Z2324 109),(R Z6610 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7721,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4604,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),Z5606,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),Z7085,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z4675,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5688,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7203 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3818,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1147 u88 88),(R Z4991 u12 12),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1976 u104 104),Z6082,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2797,(R (R Z7432 u80 80) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R Z481 u12 12),Z4148,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1352,Z5143,Z1352,Z1352⟩,⟨Z2215,(R Z6403 u88 88),Z2215,Z2215⟩,⟨(R u60 Z3003 60),Z7535,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4416,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1487 93),Z5476,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),Z6795,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z998 20),(R Z4908 u12 12),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1765,(R Z5730 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R Z7293 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3876,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1187,(R Z5023 u12 12),Z1187,Z1187⟩,⟨(R Z2054 u8 8),Z6194,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2844,(R (R Z7461 u80 80) u104 104),Z2844,Z2844⟩⟩,⟨⟨Z503,Z4184,Z503,Z503⟩,⟨Z1388,Z5208,Z1388,Z1388⟩,⟨(R u60 Z2254 60),(R Z6481 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3060 60),Z7559,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z694,Z4487,Z694,Z694⟩,⟨(R u29 Z1508 29),Z5528,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),(R Z6826 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3692,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R (R Z4929 u12 12) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1859 100),Z5803,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2744,Z7316,Z2744,Z2744⟩⟩,⟨⟨(R Z323 u8 8),(R Z4075 u12 12),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u20 Z1212 20),(R Z5047 u12 12),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2152,Z6274,Z2152,Z2152⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z7495,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z534 u12 12),Z4248,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1413,Z5259,Z1413,Z1413⟩,⟨(R u45 Z2306 45),Z6547,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3169 64),Z7625,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4538,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),Z5577,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2491 49),(R Z7011 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3732,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1117,(R Z4970 u12 12),Z1117,Z1117⟩,⟨Z1924,Z5864,Z1924,Z1924⟩,⟨Z2772,(R Z7407 u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z408 1),(R Z4104 u12 12),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,Z5104,Z1327,Z1327⟩,⟨Z2183,(R Z6326 u80 80),Z2183,Z2183⟩,⟨(R u60 Z2961 60),(R Z7514 u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z559,Z4356,Z559,Z559⟩,⟨(R Z1462 u124 124),Z5303,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2330 45),Z6654,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7735,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R u20 Z894 20),Z4615,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u64 Z1616 64),Z5638,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u113 Z2521 113),Z7089,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z984 u84 84),Z4694,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1712,Z5700,Z1712,Z1712⟩,⟨(R u49 Z2578 49),Z7212,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z244,Z3830,Z244,Z244⟩,⟨Z1152,(R Z4997 u12 12),Z1152,Z1152⟩,⟨Z1987,Z6118,Z1987,Z1987⟩,⟨(R Z2809 u63 63),(R Z7437 u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z488,(R Z4159 u103 103),Z488,Z488⟩,⟨Z1356,Z5160,Z1356,Z1356⟩,⟨Z2231,Z6422,Z2231,Z2231⟩,⟨(R u127 Z3037 127),(R Z7541 u104 104),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z617 u80 80),Z4436,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5486 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2381,Z6803,Z2381,Z2381⟩,Z3361⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1002 20),(R (R Z4913 u12 12) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1787 u36 36),Z5736,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2660 100),(R Z7300 u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R u72 Z289 72),Z3881,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1193,(R (R Z5029 u12 12) u103 103),Z1193,Z1193⟩,⟨(R u45 Z2089 45),Z6214,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2852,(R Z7468 u80 80),Z2852,Z2852⟩⟩,⟨⟨Z507,Z4212,Z507,Z507⟩,⟨Z1395,Z5220,Z1395,Z1395⟩,⟨(R u100 Z2273 100),Z6494,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7571 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4507,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),Z5536,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u64 Z2451 64),Z6837,(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),(R Z4933 u12 12),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5818 u103 103),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2752,(R Z7374 u104 104),Z2752,Z2752⟩⟩,⟨⟨(R u72 Z331 72),(R Z4080 u12 12),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1254,Z5059,Z1254,Z1254⟩,⟨Z2158,(R Z6298 u80 80),Z2158,Z2158⟩,⟨(R u113 Z2921 113),(R Z7501 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,Z4320,Z542,Z542⟩,⟨(R u20 Z1418 20),Z5263,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2313 109),Z6575,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7640 u88 88),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z787,Z4547,Z787,Z787⟩,⟨(R u29 Z1567 29),Z5593,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2508 113),Z7039,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3527⟩⟩,⟨⟨⟨Z141,Z3738,Z141,Z141⟩,⟨Z1121,(R Z4974 u12 12),Z1121,Z1121⟩,⟨Z1943,Z6006,Z1943,Z1943⟩,⟨Z2776,(R Z7412 u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z440 65),(R Z4114 u12 12),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1331,Z5116,Z1331,Z1331⟩,⟨Z2187,Z6350,Z2187,Z2187⟩,⟨Z2979,Z7518,Z2979,Z2979⟩⟩,⟨⟨Z563,Z4378,Z563,Z563⟩,⟨(R u29 Z1470 29),Z5426,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z6682,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7773 u104 104),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨Z927,(R Z4632 u103 103),Z927,Z927⟩,⟨(R u64 Z1626 64),Z5648,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2528 49),(R Z7095 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29275 ok29275)
