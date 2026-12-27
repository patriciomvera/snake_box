import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s21022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109955995164736) (lf 57349) (lf 57349)) (node (lf 12282388627) (lf 6789041405042750504968) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 7305793459875714990136) (lf 134704470319301) (lf 134704470319301)) (lf 1711431637323710524)) (node (node (lf 9740205152082650513412) (lf 7527082313574408159256) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717040857240) (lf 129751768203276) (lf 101717040857240) (lf 101717040857240)) (lf 761931) (lf 3359031)) (node (node (lf 117108525670533) (lf 116553870065704) (lf 117108525670533) (lf 117108525670533)) (node (lf 8412670172895966150788) (lf 6789149498030877360148) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8929278100447367282850) (lf 3285391)) (node (node (lf 19193315342) (lf 963870381587218478) (lf 19193315342) (lf 19193315342)) (node (lf 44535388872717) (lf 127557308317776) (lf 44535388872717) (lf 44535388872717)) (lf 16040960233) (lf 963856087936163868))) (node (node (node (lf 1335435) (lf 1008916280780783688) (lf 1335435) (lf 1335435)) (node (lf 103916265447573) (lf 6125057697579801018376) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 8560226107782356140102) (lf 48934106488855) (lf 48934106488855)) (lf 3350935)) (node (node (lf 42334217674757) (lf 7896125281440327368728) (lf 42334217674757) (lf 42334217674757)) (node (lf 4362575901) (lf 7969930265536739541004) (lf 4362575901) (lf 4362575901)) (lf 761941) (lf 3178821)) (node (node (lf 819738705199775878) (lf 1008918473160097832) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 48933703852103) (lf 6789149499130388987926) (lf 48933703852103) (lf 48933703852103)) (lf 15906676901) (lf 3441021)) (node (node (lf 88255274414891845003001860) (lf 1008923970718318638) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8707854109071898132620) (lf 15838740588) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443662515) (lf 117653516083240))) (node (node (node (lf 11074084997) (lf 702645107706527768) (lf 11074084997) (lf 11074084997)) (node (lf 65424767508503) (lf 8560117987306438590472) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 1071971069114302544) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3424537)) (node (node (lf 9597698182) (lf 1008892084880769052) (lf 9597698182) (lf 9597698182)) (node (lf 516143) (lf 135249460641806) (lf 516143) (lf 516143)) (lf 70925010280529) (lf 3539279)) (node (node (lf 48932092846089) (lf 100059853537324) (lf 48932092846089) (lf 48932092846089)) (node (lf 114912455614661) (lf 134151425392676) (lf 114912455614661) (lf 114912455614661)) (lf 15638257831) (lf 83567380529176)) (node (node (lf 22542605918217) (lf 1008906378532094006) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223433) (lf 828752499980042276) (lf 6510223433) (lf 6510223433)) (lf 13798700558169410289718) (lf 116553870237740))) (node (node (node (lf 4764917767) (lf 83567179038744) (lf 4764917767) (lf 4764917767)) (node (lf 1515577) (lf 936823497874341896) (lf 1515577) (lf 1515577)) (lf 14564384981) (lf 3260709)) (node (node (lf 1220629) (lf 7822239228152575868956) (lf 1220629) (lf 1220629)) (node (lf 1728707) (lf 1062927585975828494) (lf 1728707) (lf 1728707)) (lf 942183) (lf 3539291)) (node (node (lf 7969822186296669536392) (lf 963882476215304236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 128107668971721) (lf 108864805060676) (lf 128107668971721) (lf 128107668971721)) (lf 1908937) (lf 810733699330375708)) (node (node (lf 11068532865973856059428) (lf 963886874261880896) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14295916691) (lf 8560118003799113007142) (lf 14295916691) (lf 14295916691)) (lf 16577798329) (lf 107214463828020)))) (node (node (node (node (lf 548883) (lf 116553870237760) (lf 548883) (lf 548883)) (node (lf 31339638579237) (lf 82472499068936) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771093) (lf 8707908139066776682552) (lf 134704738771093) (lf 134704738771093)) (lf 16510599358)) (node (node (lf 10268778631) (lf 7527091320773662916632) (lf 10268778631) (lf 10268778631)) (node (lf 1414164371881738282) (lf 8707601870102859120652) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1810635) (lf 3211577)) (node (node (lf 7822230218758660702340) (lf 1008905279020367912) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 127008023060679) (lf 90170020102166) (lf 127008023060679) (lf 127008023060679)) (lf 7047258149) (lf 3309941)) (node (node (lf 303139) (lf 116553870213166) (lf 303139) (lf 303139)) (node (lf 100344827939109294114947084) (lf 13959692368) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1958121) (lf 1008913529384468508))) (node (node (node (lf 7158066364012550996100) (lf 963882476215304259) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322458773) (lf 8560027915313891016712) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 8560262136579375169606) (lf 65426781003799) (lf 65426781003799)) (lf 3547567)) (node (node (lf 10537246859) (lf 85764860084252) (lf 10537246859) (lf 10537246859)) (node (lf 499765) (lf 8707908114877520871436) (lf 499765) (lf 499765)) (lf 761885) (lf 3293509)) (node (node (lf 963870386017198214) (lf 98959536537644) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 48933166964745) (lf 7969885235038023893014) (lf 48933166964745) (lf 48933166964745)) (lf 1892455) (lf 3383707)) (node (node (lf 125355399856260) (lf 918833285130879028) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449747527) (lf 16375611508) (lf 7449747527) (lf 7449747527)) (lf 2007157) (lf 10939121708))) (node (node (node (lf 13221601413) (lf 702645109048705048) (lf 13221601413) (lf 13221601413)) (node (lf 93696104703966975552176150) (lf 7305793433487435923464) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106603593) (lf 1098997064925085784) (lf 48934106603593) (lf 48934106603593)) (lf 3473693)) (node (node (lf 14026924169) (lf 900805692213280796) (lf 14026924169) (lf 14026924169)) (node (lf 11806492703664705601592) (lf 8560027918612425900046) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1585337444088905808) (lf 3424597)) (node (node (lf 84122774184073) (lf 963870381587218476) (lf 84122774184073) (lf 84122774184073)) (node (lf 119311039013063) (lf 107763280150566) (lf 119311039013063) (lf 119311039013063)) (lf 16577781927) (lf 918841536568459288)) (node (node (lf 57727112241161) (lf 7822338321638029361206) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432137) (lf 8707745998485074772004) (lf 14027432137) (lf 14027432137)) (lf 16577880247) (lf 98959536537635))) (node (node (node (lf 11208302727) (lf 963853888912719896) (lf 11208302727) (lf 11208302727)) (node (lf 35737953558569) (lf 8707908112678497615880) (lf 35737953558569) (lf 35737953558569)) (lf 123709622509721) (lf 3211559)) (node (node (lf 46732801155093) (lf 963856087936139292) (lf 46732801155093) (lf 46732801155093)) (node (lf 97926090784102505085681668) (lf 90169885884436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1892581) (lf 3440993)) (node (node (lf 1269907) (lf 1008923970718318636) (lf 1269907) (lf 1269907)) (node (lf 8560262142083443769540) (lf 129755526299716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040943787) (lf 85766403784732)) (node (node (lf 61027123585063) (lf 7896125307828606435400) (lf 61027123585063) (lf 61027123585063)) (node (lf 64327403610195) (lf 7674728331454972461094) (lf 64327403610195) (lf 64327403610195)) (lf 16443449529) (lf 954862087988478004)))) (node (node (node (node (lf 1204357) (lf 123151745310784) (lf 1204357) (lf 1204357)) (node (lf 31339638464533) (lf 101164197019656) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 891820486949388356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162371)) (node (node (lf 13490135177) (lf 918817891968090136) (lf 13490135177) (lf 13490135177)) (node (lf 1564851) (lf 7674593209172499939340) (lf 1564851) (lf 1564851)) (lf 1728715) (lf 3506491)) (node (node (lf 47832447000599) (lf 963870381587218472) (lf 47832447000599) (lf 47832447000599)) (node (lf 1035937878814244998) (lf 114359276273686) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7852564549) (lf 3309943)) (node (node (lf 1351843) (lf 954873077803057198) (lf 1351843) (lf 1351843)) (node (lf 112713566560397) (lf 129757942218856) (lf 112713566560397) (lf 112713566560397)) (lf 1941713) (lf 98966985670696))) (node (node (node (lf 4630585349) (lf 1008918479804039244) (lf 4630585349) (lf 4630585349)) (node (lf 9002839869819446395028) (lf 7674593206973476683784) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788950) (lf 1062958372301406278) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3326217)) (node (node (lf 13758603405) (lf 963856087935942684) (lf 13758603405) (lf 13758603405)) (node (lf 12685058205) (lf 8707538820807587446798) (lf 12685058205) (lf 12685058205)) (lf 14832804045) (lf 3260743)) (node (node (lf 31337759301653) (lf 123151745138732) (lf 31337759301653) (lf 31337759301653)) (node (lf 44535120437257) (lf 101166076067876) (lf 44535120437257) (lf 44535120437257)) (lf 7047274535) (lf 878287699444989976)) (node (node (lf 30239724216359) (lf 8265042163909842763828) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449665551) (lf 8560036937906308562980) (lf 7449665551) (lf 7449665551)) (lf 16443662517) (lf 10939269164))) (node (node (node (lf 1105927) (lf 83565971046424) (lf 1105927) (lf 1105927)) (node (lf 101717107859607) (lf 8707745983091911983112) (lf 101717107859607) (lf 101717107859607)) (lf 53332287332425) (lf 3408159)) (node (node (lf 1712269) (lf 1008892084880785436) (lf 1712269) (lf 1712269)) (node (lf 1597507) (lf 7674674275065304383502) (lf 1597507) (lf 1597507)) (lf 1013431976714764496) (lf 3424599)) (node (node (lf 119307280507017) (lf 116553870213164) (lf 119307280507017) (lf 119307280507017)) (node (lf 119310502125705) (lf 129753513033766) (lf 119310502125705) (lf 119310502125705)) (lf 1621353597059760168) (lf 1008889885857701912)) (node (node (lf 57728185999369) (lf 8265105215404137693238) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101206729) (lf 891802894763343908) (lf 15101206729) (lf 15101206729)) (lf 16577781943) (lf 112161125400622))) (node (node (node (lf 13355835527) (lf 83567179055128) (lf 13355835527) (lf 13355835527)) (node (lf 35737953542169) (lf 78074720927756) (lf 35737953542169) (lf 35737953542169)) (lf 15101272277) (lf 3457325)) (node (node (lf 86321931657363) (lf 8265042150715703230492) (lf 86321931657363) (lf 86321931657363)) (node (lf 125907840344261) (lf 118757188632596) (lf 125907840344261) (lf 125907840344261)) (lf 1925351) (lf 3539297)) (node (node (lf 1279072875734867980) (lf 918833285130780718) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8560262142083443769480) (lf 114362497499206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13429720636300764741676) (lf 900827138327379996)) (node (node (lf 11142328842320922066958) (lf 8265105227498765598796) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 64327403610133) (lf 8707800042780114944038) (lf 64327403610133) (lf 64327403610133)) (lf 135256306548920) (lf 1008913530995081268)))) (node (node (node (node (lf 1204359) (lf 954873077803057219) (lf 1204359) (lf 1204359)) (node (lf 93091568025198314593337380) (lf 127552476479496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 8560262135479863541828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260675)) (node (node (lf 9597722763) (lf 7527172385566955733016) (lf 9597722763) (lf 9597722763)) (node (lf 855787295240175770) (lf 8707745985290935238668) (lf 855787295240175770) (lf 855787295240175770)) (lf 6510321741) (lf 3440961)) (node (node (lf 118207768879251) (lf 116553870213160) (lf 118207768879251) (lf 118207768879251)) (node (lf 44535120453701) (lf 134150485868566) (lf 44535120453701) (lf 44535120453701)) (lf 15638241477) (lf 3219847)) (node (node (lf 1351717) (lf 963882476215304238) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 15570305128) (lf 121509793800333) (lf 121509793800333)) (lf 7986913395) (lf 109955995164712))) (node (node (node (lf 2483200005) (lf 1008922877850550356) (lf 2483200005) (lf 2483200005)) (node (lf 31339772796967) (lf 747672313524437000) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 8707836094666878156880) (lf 135804116066455) (lf 135804116066455)) (lf 3277077)) (node (node (lf 3154239499) (lf 85766202294300) (lf 3154239499) (lf 3154239499)) (node (lf 4362592303) (lf 114358739402766) (lf 4362592303) (lf 4362592303)) (lf 15101321431) (lf 3457357)) (node (node (lf 48932092846103) (lf 918833285130780716) (lf 48932092846103) (lf 48932092846103)) (node (lf 57730333810761) (lf 118758262374436) (lf 57730333810761) (lf 57730333810761)) (lf 6912794663) (lf 819738698689306648)) (node (node (lf 126456052375714) (lf 900819985864589366) (lf 126456052375714) (lf 126456052375714)) (node (lf 1504262753647902734) (lf 7969822192339821985828) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 1103514964915290292) (lf 109964249595948))) (node (node (node (lf 4764803079) (lf 900803493189976088) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651925142) (lf 8560181037701221892104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12691760790363645214744) (lf 3522847)) (node (node (lf 10109185075051545919507) (lf 7822230220953321111580) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 680003) (lf 891790800135438350) (lf 680003) (lf 680003)) (lf 123709823844560) (lf 3391835)) (node (node (lf 119309428007061) (lf 954873077803057196) (lf 119309428007061) (lf 119309428007061)) (node (lf 114912455598217) (lf 107764488110136) (lf 114912455598217) (lf 114912455598217)) (lf 1621353596925313064) (lf 107212853018652)) (node (node (lf 59926403964965) (lf 1008916274136809536) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839167571) (lf 1044925282094219300) (lf 5839167571) (lf 5839167571)) (lf 16577650871) (lf 123158389325870))) (node (node (node (lf 7305658333200028598407) (lf 963853888912736280) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107974297) (lf 91268860657676) (lf 101717107974297) (lf 101717107974297)) (lf 15101272265) (lf 3506479)) (node (node (lf 117108525703317) (lf 116553870049320) (lf 117108525703317) (lf 117108525703317)) (node (lf 8412670172896167502018) (lf 135249863294996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1925283) (lf 3211625)) (node (node (lf 990895282651873428) (lf 100059853537326) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13758980235) (lf 134153707094086) (lf 13758980235) (lf 13758980235)) (lf 1957999) (lf 954852741669879836)) (node (node (lf 3691421747) (lf 1269888) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 8707908129171172032550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8658002029) (lf 954863187500105782))))) (node (node (node (node (node (lf 548869) (lf 109964249595968) (lf 548869) (lf 548869)) (node (lf 16308953267) (lf 7969633025762309292040) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319253) (lf 8560181064089500958776) (lf 134704470319253) (lf 134704470319253)) (lf 16577716415)) (node (node (lf 79791760605869319544422404) (lf 7822230218754297856024) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 516157) (lf 130851279847436) (lf 516157) (lf 516157)) (lf 190221686292554) (lf 3408183)) (node (node (lf 117110136348821) (lf 117653515911208) (lf 117110136348821) (lf 117110136348821)) (node (lf 1630279) (lf 8560117993903508357140) (lf 1630279) (lf 1630279)) (lf 7315726437) (lf 3482023)) (node (node (lf 19193643030) (lf 1008906378532012078) (lf 19193643030) (lf 19193643030)) (node (lf 59928820162573) (lf 129756331606096) (lf 59928820162573) (lf 59928820162573)) (lf 16040960209) (lf 963877533110681628))) (node (node (node (lf 1597579) (lf 954875282128011340) (lf 1597579) (lf 1597579)) (node (lf 101716973625493) (lf 6789140484234552836104) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 9002947965552190685254) (lf 65426915254295) (lf 65426915254295)) (lf 3449251)) (node (node (lf 42334217805837) (lf 8265060162915189489688) (lf 42334217805837) (lf 42334217805837)) (node (lf 532541) (lf 8560226075896518934540) (lf 532541) (lf 532541)) (lf 6241820701) (lf 3195205)) (node (node (lf 963853893275631750) (lf 963886874261880872) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 57729796874311) (lf 8560117995003019984918) (lf 57729796874311) (lf 57729796874311)) (lf 16443547845) (lf 3473789)) (node (node (lf 88255274414894044026257412) (lf 819754092523339828) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8707854109071898083468) (lf 135255903092846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577880275) (lf 123151745089571))) (node (node (node (lf 13221568645) (lf 702645107840745496) (lf 13221568645) (lf 13221568645)) (node (lf 30239992635415) (lf 8707691939896383438856) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1098992666878574672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375389)) (node (node (lf 9597722761) (lf 810733698323693596) (lf 9597722761) (lf 9597722761)) (node (lf 1564855) (lf 9530507278) (lf 1564855) (lf 1564855)) (lf 12987084341976316444752) (lf 3244369)) (node (node (lf 10330428896601853558792) (lf 900819985864507436) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 119310502125765) (lf 135250937036836) (lf 119310502125765) (lf 119310502125765)) (lf 16040911047) (lf 107212584779800)) (node (node (lf 57727112241189) (lf 7822320307239519846454) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750395977) (lf 7305793448880598712356) (lf 53331750395977) (lf 53331750395977)) (lf 13798700558169410289718) (lf 123156241842220))) (node (node (node (lf 4765048839) (lf 900803493190008856) (lf 4765048839) (lf 4765048839)) (node (lf 35737953558581) (lf 8560262102494514708488) (lf 35737953558581) (lf 35737953558581)) (lf 119311441764505) (lf 3309861)) (node (node (lf 46731190509587) (lf 900805692213428252) (lf 46731190509587) (lf 46731190509587)) (node (lf 46734412161093) (lf 1071934785230585870) (lf 46734412161093) (lf 46734412161093)) (lf 843843) (lf 3318163)) (node (node (lf 972878684850667656) (lf 1008918473160097836) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 119311039013001) (lf 114362363281476) (lf 119311039013001) (lf 119311039013001)) (lf 7449976939) (lf 819744752848519196)) (node (node (lf 11068532865973856059404) (lf 1008922871206674496) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16309215443) (lf 8707691956389057855526) (lf 16309215443) (lf 16309215443)) (lf 16577667257) (lf 900818886352986164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116561319460928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987412517) (lf 675614719486377992) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 7674737355146901635140) (lf 134705007206597) (lf 134705007206597)) (lf 15973728446)) (node (node (lf 110511187370119) (lf 7822239225953552613400) (lf 110511187370119) (lf 110511187370119)) (node (lf 1564861) (lf 6789149493632830849036) (lf 1564861) (lf 1564861)) (lf 1827027) (lf 3359035)) (node (node (lf 1237015) (lf 100059853537320) (lf 1237015) (lf 1237015)) (node (lf 118210990497927) (lf 91269531746326) (lf 118210990497927) (lf 118210990497927)) (lf 7852630117) (lf 3162487)) (node (node (lf 319523) (lf 117653516058670) (lf 319523) (lf 319523)) (node (lf 100344827939107644646129676) (lf 127557845188696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1958097) (lf 10939105320))) (node (node (node (lf 872488965) (lf 963882483530252364) (lf 872488965) (lf 872488965)) (node (lf 6936804533563976614036) (lf 8707601867903835865096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 8707836089169320017990) (lf 65426780905495) (lf 65426780905495)) (lf 3178761)) (node (node (lf 112710479093899) (lf 85764994301980) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094009373) (lf 1071933685718958092) (lf 4094009373) (lf 4094009373)) (lf 15101305045) (lf 3342661)) (node (node (lf 963870385950048390) (lf 4295344172) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729259986953) (lf 936831194455736342) (lf 57729259986953) (lf 57729259986953)) (lf 7449944167) (lf 702645107102547992)) (node (node (lf 1026919682161262724) (lf 954862082686713908) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436399631) (lf 16509829238) (lf 5436399631) (lf 5436399631)) (lf 7852433461) (lf 98966985670700))) (node (node (node (lf 11074183301) (lf 7379400274593406222360) (lf 11074183301) (lf 11074183301)) (node (lf 93696104730989123407757334) (lf 7674728314962298044424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603545) (lf 1108019657342632052) (lf 48934106603545) (lf 48934106603545)) (lf 3490077)) (node (node (lf 1712271) (lf 918820090991198236) (lf 1712271) (lf 1712271)) (node (lf 1441222253865320508) (lf 8707601871202370748430) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 123710025179345) (lf 3539285)) (node (node (lf 101715094462613) (lf 1008906378532012076) (lf 101715094462613) (lf 101715094462613)) (node (lf 128107132035271) (lf 114360350015526) (lf 128107132035271) (lf 128107132035271)) (lf 15503777959) (lf 954852741401444376)) (node (node (lf 31338833158153) (lf 7896125297933001785398) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101206733) (lf 7969885242734605287460) (lf 15101206733) (lf 15101206733)) (lf 2023655) (lf 4496818222))) (node (node (node (lf 13355786375) (lf 1008889885857513496) (lf 13355786375) (lf 13355786375)) (node (lf 35737953558553) (lf 1044909888931430408) (lf 35737953558553) (lf 35737953558553)) (lf 14564384969) (lf 3309863)) (node (node (lf 46732801187861) (lf 1008892084880932892) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681079912863791333380) (lf 107762072190996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925349) (lf 3473761)) (node (node (lf 1269899) (lf 819754091852234798) (lf 1269899) (lf 1269899)) (node (lf 7969930299079227113608) (lf 134153572876356) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1071986469458493610) (lf 107212853215260)) (node (node (lf 61026049777679) (lf 7896161336625625464904) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158341) (lf 8707745999584586399782) (lf 64327135158341) (lf 64327135158341)) (lf 15638143161) (lf 954862082686738484)))) (node (node (node (node (lf 1335429) (lf 123158389325888) (lf 1335429) (lf 1335429)) (node (lf 64325255864357) (lf 107761266884616) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 7969930296323065118788) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3187075)) (node (node (lf 900803497552822404) (lf 954846689523925016) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1564843) (lf 8707610877302113878028) (lf 1564843) (lf 1564843)) (lf 999920077649821850) (lf 3350935)) (node (node (lf 5838921751) (lf 1008906378532012072) (lf 5838921751) (lf 5838921751)) (node (lf 8486466154191170060422) (lf 118757322850326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7852564517) (lf 3342711)) (node (node (lf 1368227) (lf 963880277192015918) (lf 1368227) (lf 1368227)) (node (lf 121510062301381) (lf 130857453863016) (lf 121510062301381) (lf 121510062301381)) (lf 1908945) (lf 10939269160))) (node (node (node (lf 1409392645) (lf 963886874261880899) (lf 1409392645) (lf 1409392645)) (node (lf 9002857884217955877012) (lf 7969741112153366380552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 1071965571556163654) (lf 119311441748167) (lf 119311441748167)) (lf 3178765)) (node (node (lf 112710479093893) (lf 1008892084880736284) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685050012) (lf 90169483231246) (lf 12685050012) (lf 12685050012)) (lf 14832803997) (lf 3293511)) (node (node (lf 48929945346069) (lf 819754091852234796) (lf 48929945346069) (lf 48929945346069)) (node (lf 57730333745221) (lf 107763145932836) (lf 57730333745221) (lf 57730333745221)) (lf 7986864231) (lf 89620398571544)) (node (node (lf 88859811084653856798556166) (lf 7896125296833490157620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1504262754050588742) (lf 8707610890496253411364) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 16443547861) (lf 4496818220))) (node (node (node (lf 1006706695) (lf 810731499300388888) (lf 1006706695) (lf 1006706695)) (node (lf 135802102669479) (lf 882780302345797640) (lf 135802102669479) (lf 135802102669479)) (lf 53332287332377) (lf 3440927)) (node (node (lf 1712265) (lf 810733699129049116) (lf 1712265) (lf 1712265)) (node (lf 565315) (lf 8560117990604973473806) (lf 565315) (lf 565315)) (lf 123709958095064) (lf 3211609)) (node (node (lf 119309428007063) (lf 117653516058668) (lf 119309428007063) (lf 119309428007063)) (node (lf 128106595147913) (lf 130853024677926) (lf 128106595147913) (lf 128106595147913)) (lf 13282128667113555558440) (lf 1008913529116033048)) (node (node (lf 3154485291) (lf 918844280247222336) (lf 3154485291) (lf 3154485291)) (node (lf 15101206729) (lf 8560262117887677497380) (lf 15101206729) (lf 15101206729)) (lf 16577650871) (lf 116553870237742))) (node (node (node (lf 11208417415) (lf 900803493190025240) (lf 11208417415) (lf 11208417415)) (node (lf 31339638497305) (lf 639588121490604044) (lf 31339638497305) (lf 31339638497305)) (lf 14564368585) (lf 3359023)) (node (node (lf 117108525670547) (lf 7822338307344378200092) (lf 117108525670547) (lf 117108525670547)) (node (lf 117111478853765) (lf 127553281785876) (lf 117111478853765) (lf 117111478853765)) (lf 1892547) (lf 3162467)) (node (node (lf 10478164998020038557708) (lf 954862082686615598) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8560262142083443753096) (lf 118760544075846) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726093) (lf 918823944650850332)) (node (node (lf 11142328850567594852366) (lf 8265105231896812109908) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 936839990548758566) (lf 64327135043605) (lf 64327135043605)) (lf 1108019664322756792) (lf 100066497396790)))) (node (node (node (node (lf 1335431) (lf 954873085252239432) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337364) (lf 134149546344456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834291348) (lf 8781623064364780814404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3285391)) (node (node (lf 11476770955) (lf 7822320290746845429784) (lf 11476770955) (lf 11476770955)) (node (lf 1548349) (lf 8560181039900245147660) (lf 1548349) (lf 1548349)) (lf 794717) (lf 3506497)) (node (node (lf 100615582834823) (lf 117653516058664) (lf 100615582834823) (lf 100615582834823)) (node (lf 48933166964805) (lf 135249997512726) (lf 48933166964805) (lf 48933166964805)) (lf 15638241445) (lf 3375485)) (node (node (lf 29140078370853) (lf 1008918473160097838) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707854109071898132676) (lf 130857722298476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852679219) (lf 112163272884264))) (node (node (node (lf 4630683653) (lf 1008923975214694486) (lf 4630683653) (lf 4630683653)) (node (lf 34638441930791) (lf 7231952413996934955016) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 8781623070961850581072) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293461)) (node (node (lf 3154239499) (lf 918820090991181852) (lf 3154239499) (lf 3154239499)) (node (lf 532543) (lf 118756785979406) (lf 532543) (lf 532543)) (lf 1843423) (lf 3359055)) (node (node (lf 31337759285257) (lf 954862082686615596) (lf 31337759285257) (lf 31337759285257)) (node (lf 48933703852041) (lf 127554355527716) (lf 48933703852041) (lf 48933703852041)) (lf 16040927463) (lf 819744752580083736)) (node (node (lf 126455045701766) (lf 918834384642506806) (lf 126455045701766) (lf 126455045701766)) (node (lf 1712209) (lf 8560118002699601379364) (lf 1712209) (lf 1712209)) (lf 2023543) (lf 112161125400620))) (node (node (node (lf 1543626759) (lf 1008889885857480728) (lf 1543626759) (lf 1543626759)) (node (lf 9076626847213796245654) (lf 891787501600555016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12691792317210304249880) (lf 3178789)) (node (node (lf 10134659219) (lf 7896017197248293535772) (lf 10134659219) (lf 10134659219)) (node (lf 1614019) (lf 7969930266636251168782) (lf 1614019) (lf 1614019)) (lf 843877) (lf 3440987)) (node (node (lf 119309428007049) (lf 963880277192015916) (lf 119309428007049) (lf 119309428007049)) (node (lf 128107668906181) (lf 127555697705016) (lf 128107668906181) (lf 128107668906181)) (lf 1908967) (lf 89620667007004)) (node (node (lf 59926403964941) (lf 954875276826345536) (lf 59926403964941) (lf 59926403964941)) (node (lf 5704933395) (lf 1071946879858491428) (lf 5704933395) (lf 5704933395)) (lf 16577896681) (lf 819754099167117364))) (node (node (node (lf 1122313) (lf 1008889885857529880) (lf 1122313) (lf 1122313)) (node (lf 12416639157) (lf 101164465455116) (lf 12416639157) (lf 12416639157)) (lf 15101272217) (lf 3375413)) (node (node (lf 99516071190661) (lf 123151745122344) (lf 99516071190661) (lf 99516071190661)) (node (lf 7822338331541218279556) (lf 9933160468) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1990851) (lf 3309929)) (node (node (lf 990895282651873420) (lf 900819985864507438) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1053954476615417994) (lf 135253218738246) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7449927727) (lf 954848888547205148)) (node (node (lf 3691405331) (lf 6789032397843495747592) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 1044926381605847078) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8657936477) (lf 954863182198366262))))) (node (node (node (node (node (lf 548871) (lf 112155286855744) (lf 548871) (lf 548871)) (node (lf 8929043885775664726162) (lf 8559928836122088685576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771141) (lf 9002902921859335503928) (lf 134704738771141) (lf 134704738771141)) (lf 16510730462)) (node (node (lf 9740205152083657170950) (lf 819738699360550936) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 516147) (lf 135249326424076) (lf 516147) (lf 516147)) (lf 1827037) (lf 3424567)) (node (node (lf 6641530511650192507012) (lf 123151745138728) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 5839069255) (lf 7969930269934786052116) (lf 5839069255) (lf 5839069255)) (lf 7852597349) (lf 3195253)) (node (node (lf 19193643022) (lf 109955995140142) (lf 19193643022) (lf 19193643022)) (node (lf 59928551661581) (lf 130855843250256) (lf 59928551661581) (lf 59928551661581)) (lf 1958125) (lf 1008895937198424092))) (node (node (node (lf 1335443) (lf 954875276826345539) (lf 1335443) (lf 1335443)) (node (lf 134702591025317) (lf 7305649318299359805448) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 9076734941847163109446) (lf 65426781003847) (lf 65426781003847)) (lf 3482023)) (node (node (lf 9887797112474035109892) (lf 8265096191712208519192) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4094074925) (lf 8707800028486463782924) (lf 4094074925) (lf 4094074925)) (lf 761933) (lf 3227973)) (node (node (lf 963870386017198226) (lf 1008922871206674472) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 44535120453641) (lf 8781478923887937257494) (lf 44535120453641) (lf 44535120453641)) (lf 16443547813) (lf 3506557)) (node (node (lf 98967120789636) (lf 8264961099116549947444) (lf 98967120789636) (lf 98967120789636)) (node (lf 5436432455) (lf 15972958318) (lf 5436432455) (lf 5436432455)) (lf 16577880243) (lf 123156241842216))) (node (node (node (lf 10000375941) (lf 6641530511643681980440) (lf 10000375941) (lf 10000375941)) (node (lf 93694038668630720082395158) (lf 9002839845076273135624) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 8781713147352444665944) (lf 1777753) (lf 1777753)) (lf 3391773)) (node (node (lf 1171597) (lf 819740897712652316) (lf 1171597) (lf 1171597)) (node (lf 1441187619047702584) (lf 6125057700878335901710) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1585320401323098192) (lf 3375445)) (node (node (lf 10330573028832560988180) (lf 918834384642424876) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 128106595147973) (lf 11006902308) (lf 128106595147973) (lf 128106595147973)) (lf 16040911015) (lf 900827138058944536)) (node (node (lf 31338833174537) (lf 7896107283534492270646) (lf 31338833174537) (lf 31338833174537)) (node (lf 1513262256791060552) (lf 7969876235535350530084) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 2023667) (lf 123151745310764))) (node (node (node (lf 9597689991) (lf 918817891967926296) (lf 9597689991) (lf 9597689991)) (node (lf 31339772813353) (lf 8781623031379431981064) (lf 31339772813353) (lf 31339772813353)) (lf 123709622509769) (lf 3326245)) (node (node (lf 29139004497941) (lf 918820090991345692) (lf 29139004497941) (lf 29139004497941)) (node (lf 55531042086981) (lf 82473304375316) (lf 55531042086981) (lf 55531042086981)) (lf 942147) (lf 3375457)) (node (node (lf 972878684850651272) (lf 963886874261880876) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 128107132035209) (lf 118760409858116) (lf 128107132035209) (lf 128107132035209)) (lf 15906726091) (lf 819740898585133084)) (node (node (lf 90673421238057828838834188) (lf 1008923970718318656) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 9002839861568947552294) (lf 14430134419) (lf 14430134419)) (lf 16443580633) (lf 900827139937992756)))) (node (node (node (node (lf 1106053) (lf 117653516083264) (lf 1106053) (lf 1106053)) (node (lf 64324987412501) (lf 90169080578056) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206549) (lf 7969885260326791331908) (lf 134705007206549) (lf 134705007206549)) (lf 135255903944894)) (node (node (lf 10268778629) (lf 8264961083723387158552) (lf 10268778629) (lf 10268778629)) (node (lf 1548467) (lf 7231871351402665394188) (lf 1548467) (lf 1548467)) (lf 1827019) (lf 3391803)) (node (node (lf 3691192343) (lf 900819985864507432) (lf 3691192343) (lf 3691192343)) (node (lf 1035945575462789314) (lf 107762206408726) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7315693637) (lf 3211639)) (node (node (lf 352291) (lf 123151745286190) (lf 352291) (lf 352291)) (node (lf 100344827939109294114897932) (lf 135254426697816) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15906709713) (lf 13086588968))) (node (node (node (lf 1409359877) (lf 1008918477656555596) (lf 1409359877) (lf 1409359877)) (node (lf 9002857885867424759972) (lf 738665114269679624) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788998) (lf 972886379753832518) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3211529)) (node (node (lf 10537246853) (lf 819740897712603164) (lf 10537246853) (lf 10537246853)) (node (lf 499757) (lf 6789077437138304417806) (lf 499757) (lf 499757)) (lf 15101305037) (lf 3162439)) (node (node (lf 1253401) (lf 112155286683692) (lf 1253401) (lf 1253401)) (node (lf 48933703852101) (lf 972859991474765846) (lf 48933703852101) (lf 48933703852101)) (lf 7986815079) (lf 734172511369134104)) (node (node (lf 1026919682161262724) (lf 963869282075672628) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7449747471) (lf 6789149506826970382372) (lf 7449747471) (lf 7449747471)) (lf 13724904574675183108148) (lf 98960543219756))) (node (node (node (lf 13221666949) (lf 7822122132363240767512) (lf 13221666949) (lf 13221666949)) (node (lf 101717107957927) (lf 7969876220142187741192) (lf 101717107957927) (lf 101717107957927)) (lf 53332287348809) (lf 3522845)) (node (node (lf 1155209) (lf 954848888547033116) (lf 1155209) (lf 1155209)) (node (lf 1441222253865320504) (lf 738668412804562958) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 123709890961617) (lf 3359063)) (node (node (lf 119307280507029) (lf 109955995140140) (lf 119307280507029) (lf 119307280507029)) (node (lf 114912455614601) (lf 118758396592166) (lf 114912455614601) (lf 114912455614601)) (lf 1908841) (lf 954846689523949592)) (node (node (lf 57728185999397) (lf 8265060179407863906358) (lf 57728185999397) (lf 57728185999397)) (node (lf 15101206733) (lf 8560181053094384680996) (lf 15101206733) (lf 15101206733)) (lf 2023639) (lf 13086752814))) (node (node (node (lf 10134610055) (lf 810731499300438040) (lf 10134610055) (lf 10134610055)) (node (lf 31339772715033) (lf 1071931486695702536) (lf 31339772715033) (lf 31339772715033)) (lf 14564384921) (lf 3375405)) (node (node (lf 83418980732527781374738436) (lf 7822320292945868685340) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97926681115941660810297348) (lf 108861583835156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1876163) (lf 3490145)) (node (node (lf 1286173) (lf 98960341893166) (lf 1286173) (lf 1286173)) (node (lf 8560226109437932765320) (lf 135253084520516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1941613) (lf 900809546141335580)) (node (node (lf 11142112669538808283150) (lf 8265105225299742343240) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327403610181) (lf 8707755006783841157158) (lf 64327403610181) (lf 64327403610181)) (lf 135256306680024) (lf 963869282075697204)))) (node (node (node (node (lf 1597573) (lf 918844280247222339) (lf 1597573) (lf 1597573)) (node (lf 64325255864341) (lf 108860778528776) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 8560226106682844512324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195139)) (node (node (lf 1138699) (lf 963853888912883736) (lf 1138699) (lf 1138699)) (node (lf 1564827) (lf 7969876222341210996748) (lf 1564827) (lf 1564827)) (lf 1810525) (lf 3375425)) (node (node (lf 84023517546404981246148614) (lf 109955995140136) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1035945575395639430) (lf 127553416003606) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 6778560549) (lf 3449251)) (node (node (lf 1400995) (lf 1008916274136809518) (lf 1400995) (lf 1400995)) (node (lf 130306155323589) (lf 134155988795496) (lf 130306155323589) (lf 130306155323589)) (lf 130857723298000) (lf 13086752808))) (node (node (node (lf 2483134469) (lf 963886881576763476) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424645268) (lf 8560036922513145774088) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 1098987169320435782) (lf 122610110881991) (lf 122610110881991)) (lf 3195149)) (node (node (lf 918820095354028164) (lf 85764994334748) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1564735) (lf 91268994875406) (lf 1564735) (lf 1564735)) (lf 14832738461) (lf 3342663)) (node (node (lf 31337759301641) (lf 98960341893164) (lf 31337759301641) (lf 31337759301641)) (node (lf 48933166948361) (lf 108862657576996) (lf 48933166948361) (lf 48933166948361)) (lf 7449927719) (lf 83567380381720)) (node (node (lf 88859811120682653817520134) (lf 8265060178308352278580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1504246260973486094) (lf 747687706687225892) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 16443547829) (lf 13086752812))) (node (node (node (lf 1543577607) (lf 819738698689347608) (lf 1543577607) (lf 1543577607)) (node (lf 7010591510958326464662) (lf 7674737322161552801800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 48933972287513) (lf 3473695)) (node (node (lf 114358739894408) (lf 7379508363183486566428) (lf 114358739894408) (lf 114358739894408)) (node (lf 581699) (lf 8707691943194918322190) (lf 581699) (lf 581699)) (lf 123709958095056) (lf 3277145)) (node (node (lf 101715094446217) (lf 123151745286188) (lf 101715094446217) (lf 101715094446217)) (node (lf 119311039013061) (lf 135251071254566) (lf 119311039013061) (lf 119311039013061)) (lf 13282128667113555558440) (lf 89620666974236)) (node (node (lf 128654337392778) (lf 954873077803057216) (lf 128654337392778) (lf 128654337392778)) (node (lf 1712329) (lf 972867688056160292) (lf 1712329) (lf 1712329)) (lf 16577880247) (lf 123156241842222))) (node (node (node (lf 13355901063) (lf 918817891967942680) (lf 13355901063) (lf 13355901063)) (node (lf 35737953443865) (lf 6789077436038792790028) (lf 35737953443865) (lf 35737953443865)) (lf 119311307448473) (lf 3408175)) (node (node (lf 86321931657349) (lf 98959536521256) (lf 86321931657349) (lf 86321931657349)) (node (lf 125908377247941) (lf 129752305074196) (lf 125908377247941) (lf 125908377247941)) (lf 1892515) (lf 3195235)) (node (node (lf 846763051944411276) (lf 963869282075574318) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 630859) (lf 127556637229126) (lf 630859) (lf 630859)) (lf 15906676941) (lf 918820090991370268)) (node (node (lf 11142328850567594819598) (lf 15838961772) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762974726248130400632900) (lf 8560262118987189125158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 135255501242552) (lf 100060054945846)))) (node (node (node (node (lf 1597575) (lf 963880284506996808) (lf 1597575) (lf 1597575)) (node (lf 93091568025196665124454420) (lf 135249057988616) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 972885280242204740) (lf 1761367) (lf 1761367)) (lf 3293443)) (node (node (lf 7453250302387237781643) (lf 8265042148516679974936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362575925) (lf 8707754992490189996044) (lf 4362575925) (lf 4362575925)) (lf 6510321693) (lf 3522881)) (node (node (lf 118207768879239) (lf 123151745286184) (lf 118207768879239) (lf 118207768879239)) (node (lf 57729259987013) (lf 10067378198) (lf 57729259987013) (lf 57729259987013)) (lf 16443613413) (lf 3391869)) (node (node (lf 24741763391493) (lf 963886874261880878) (lf 24741763391493) (lf 24741763391493)) (node (lf 8117504253868195217548) (lf 134156257230956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577896691) (lf 116553870237736))) (node (node (node (lf 4630814725) (lf 1008923970718318659) (lf 4630814725) (lf 4630814725)) (node (lf 31339772698647) (lf 7305739390291907379208) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 972891877311971408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162391)) (node (node (lf 3154239495) (lf 954848888547016732) (lf 3154239495) (lf 3154239495)) (node (lf 4228309039) (lf 127552879132686) (lf 4228309039) (lf 4228309039)) (lf 1827031) (lf 3408207)) (node (node (lf 48929945329673) (lf 963869282075574316) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729796874249) (lf 129753378816036) (lf 57729796874249) (lf 57729796874249)) (lf 16577798375) (lf 819738699561877528)) (node (node (lf 1035927981061849222) (lf 954863182198341686) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436448841) (lf 8707691955289546227748) (lf 5436448841) (lf 5436448841)) (lf 1684411689229664342) (lf 112163272884268))) (node (node (node (lf 2617368583) (lf 83565971079192) (lf 2617368583) (lf 2617368583)) (node (lf 9076653869361651826838) (lf 7969930263337716285448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123709622509781) (lf 3195173)) (node (node (lf 12013707411) (lf 819740898383806492) (lf 12013707411) (lf 12013707411)) (node (lf 1630403) (lf 936826796409225230) (lf 1630403) (lf 1630403)) (lf 827459) (lf 3473755)) (node (node (lf 972861642219094152) (lf 1008916274136809516) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 119310502109321) (lf 135252279214136) (lf 119310502109321) (lf 119310502109321)) (lf 15638257865) (lf 89620667023388)) (node (node (lf 59926403915789) (lf 963882476215304256) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430150867) (lf 7305739406784581795878) (lf 14430150867) (lf 14430150867)) (lf 16577896665) (lf 98966985769012))) (node (node (node (lf 40134926082057) (lf 810731500105793560) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639129) (lf 108861046964236) (lf 12416639129) (lf 12416639129)) (lf 14564270233) (lf 3391797)) (node (node (lf 117110136316053) (lf 98959536537640) (lf 117110136316053) (lf 117110136316053)) (node (lf 8412634141899923931268) (lf 6789140490831622602772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1990819) (lf 3342697)) (node (node (lf 8117414155484147122316) (lf 918834384642424878) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1679437) (lf 13288603718) (lf 1679437) (lf 1679437)) (lf 1958123) (lf 954870333855924252)) (node (node (lf 12282405043) (lf 78074452492296) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 1071947979370119206) (lf 119311307530437) (lf 119311307530437)) (lf 1711438234930348092) (lf 1008906378532118582))))) (node (node (node (node (node (lf 286739) (lf 112163272884288) (lf 286739) (lf 286739)) (node (lf 1482805) (lf 666607520231620616) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 936849886153408568) (lf 119311307415701) (lf 119311307415701)) (lf 16510730430)) (node (node (lf 9740205152083657170948) (lf 7379517368183718068248) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 516139) (lf 7231862344203410636812) (lf 516139) (lf 516139)) (lf 1810643) (lf 3178809)) (node (node (lf 7822122132367603810436) (lf 98960341893160) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 98531217821732469624815622) (lf 972858891963138068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7047258181) (lf 3277173)) (node (node (lf 157234323701774) (lf 112155286831150) (lf 157234323701774) (lf 157234323701774)) (node (lf 100344827885064449117683724) (lf 135253889826896) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040927441) (lf 1008892084880957468))) (node (node (node (lf 1597587) (lf 954875284275494988) (lf 1597587) (lf 1597587)) (node (lf 134702591025301) (lf 7969732104954111623176) (lf 134702591025301) (lf 134702591025301)) (node (lf 47834326425623) (lf 936857582734803014) (lf 47834326425623) (lf 47834326425623)) (lf 3514795)) (node (node (lf 9887797121270128132100) (lf 8265105198911463276568) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4094074909) (lf 936825696897597452) (lf 4094074909) (lf 4094074909)) (lf 6241755165) (lf 3260741)) (node (node (lf 7896026202252887867526) (lf 1008923970718318632) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 57730333745223) (lf 7674737329858134196246) (lf 57730333745223) (lf 57730333745223)) (lf 15369543845) (lf 3539325)) (node (node (lf 125356406513826) (lf 900818886352961588) (lf 125356406513826) (lf 125356406513826)) (node (lf 5436432399) (lf 135256305746036) (lf 5436432399) (lf 5436432399)) (lf 1108019665060905138) (lf 123158389325864))) (node (node (node (lf 11074117765) (lf 6715317487938654404632) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407855638) (lf 828737106817253384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 1071975467160813656) (lf 53332287348821) (lf 53332287348821)) (lf 3440925)) (node (node (lf 1171593) (lf 85766202310684) (lf 1171593) (lf 1171593)) (node (lf 11806492703664705601592) (lf 6789140487533087719438) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1585337444088905816) (lf 3391829)) (node (node (lf 10330573028832560971784) (lf 954863182198259756) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 110514274869385) (lf 101166210285606) (lf 110514274869385) (lf 110514274869385)) (lf 16577781959) (lf 918823944382414872)) (node (node (lf 57728185999399) (lf 8265042165009354391606) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027432137) (lf 8560172045895129923620) (lf 14027432137) (lf 14027432137)) (lf 16577880279) (lf 123158389325868))) (node (node (node (lf 10134560903) (lf 954846689523761176) (lf 10134560903) (lf 10134560903)) (node (lf 31339772813337) (lf 972852294893371400) (lf 31339772813337) (lf 31339772813337)) (lf 15101272279) (lf 3162407)) (node (node (lf 46731190542357) (lf 954848888547180572) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926681115943860034904130) (lf 9002686729286012026900) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 106994141370981130044981282) (lf 3408225)) (node (node (lf 1286299) (lf 1008922871206674476) (lf 1286299) (lf 1286299)) (node (lf 128107668906121) (lf 127556503011396) (lf 128107668906121) (lf 128107668906121)) (lf 15906726059) (lf 89620667170844)) (node (node (lf 25841409253391) (lf 7822338331533634011208) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 828753599491670054) (lf 1744981) (lf 1744981)) (lf 16443580601) (lf 918833290969448500)))) (node (node (node (node (lf 1138821) (lf 117660831105088) (lf 1138821) (lf 1138821)) (node (lf 33538930286629) (lf 91268592222216) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470204565) (lf 8560181070686570725444) (lf 134704470204565) (lf 134704470204565)) (lf 8657838145)) (node (node (lf 110511187370117) (lf 900803493190172696) (lf 110511187370117) (lf 110511187370117)) (node (lf 1548459) (lf 7305658327697637818380) (lf 1548459) (lf 1548459)) (lf 1826971) (lf 3440955)) (node (node (lf 5838675991) (lf 954863182198259752) (lf 5838675991) (lf 5838675991)) (node (lf 963880284776317062) (lf 108861718052886) (lf 963880284776317062) (lf 963880284776317062)) (lf 7315693605) (lf 3252619)) (node (node (lf 417827) (lf 918844280247222318) (lf 417827) (lf 417827)) (node (lf 114912724082885) (lf 14496563288) (lf 114912724082885) (lf 114912724082885)) (lf 1941737) (lf 10939121704))) (node (node (node (lf 2483101701) (lf 1008918473160097859) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759956) (lf 6789149491433807593480) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12617969311018801217558) (lf 9003056051943247773766) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3293449)) (node (node (lf 13758472325) (lf 85766202261532) (lf 13758472325) (lf 13758472325)) (node (lf 499741) (lf 7305586271203111387150) (lf 499741) (lf 499741)) (lf 15101304989) (lf 3211591)) (node (node (lf 13745439023113) (lf 116553870065708) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729796874309) (lf 91270471270436) (lf 57729796874309) (lf 57729796874309)) (lf 7047274567) (lf 702645109250031640)) (node (node (lf 1368103) (lf 1008905279020466228) (lf 1368103) (lf 1368103)) (node (lf 7449698319) (lf 7969741127546529169444) (lf 7449698319) (lf 7449698319)) (lf 16443662549) (lf 4295327779))) (node (node (node (lf 13221798021) (lf 83565836828696) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091751) (lf 8560172030501967134728) (lf 105015777091751) (lf 105015777091751)) (lf 53332287348761) (lf 3359007)) (node (node (lf 14026907785) (lf 963856087935991836) (lf 14026907785) (lf 14026907785)) (node (lf 1441222253865304120) (lf 8707610878401625505806) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 1013431976714764496) (lf 3408215)) (node (node (lf 101715094462601) (lf 112155286831148) (lf 101715094462601) (lf 101715094462601)) (node (lf 128107668906183) (lf 127554489745446) (lf 128107668906183) (lf 128107668906183)) (lf 1621353597059760200) (lf 963853888912908312)) (node (node (lf 57727112224777) (lf 8265096208204882935862) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712333) (lf 8707755005684329529380) (lf 1712333) (lf 1712333)) (lf 2023607) (lf 109962102112302))) (node (node (node (lf 11208351879) (lf 819738698689396760) (lf 11208351879) (lf 11208351879)) (node (lf 35737953542185) (lf 1098953084459974664) (lf 35737953542185) (lf 35737953542185)) (lf 123709622493385) (lf 3391789)) (node (node (lf 83418980840614172431630340) (lf 7896107269240841109532) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 117111747322053) (lf 114359142055956) (lf 117111747322053) (lf 117111747322053)) (lf 1876131) (lf 3514795)) (node (node (lf 1279072875734867988) (lf 900818886352863278) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8560262138234951729288) (lf 13154385988) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7315497005) (lf 900805692213452828)) (node (node (lf 11142328850567594852390) (lf 7896161338824648720460) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972254741) (lf 891803994274971686) (lf 48933972254741) (lf 48933972254741)) (lf 135256306679992) (lf 1008905279020490804)))) (node (node (node (node (lf 1138823) (lf 918844288233209928) (lf 1138823) (lf 1138823)) (node (lf 64324987297813) (lf 114358336749576) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 936856483223175236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3219847)) (node (node (lf 1006739467) (lf 1008889885857677336) (lf 1006739467) (lf 1006739467)) (node (lf 1466539) (lf 8560172032700990390284) (lf 1466539) (lf 1466539)) (lf 6510321749) (lf 3408193)) (node (node (lf 100615582834835) (lf 112155286831144) (lf 100615582834835) (lf 100615582834835)) (node (lf 1646665) (lf 129752439291926) (lf 1646665) (lf 1646665)) (lf 16443580645) (lf 3187075)) (node (node (lf 1466531) (lf 954875276826345518) (lf 1466531) (lf 1466531)) (node (lf 114912724033677) (lf 135255500439656) (lf 114912724033677) (lf 114912724033677)) (lf 1990771) (lf 109962102112296))) (node (node (node (lf 4630618117) (lf 1008922871206674499) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 8707610875103090622472) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 8560262142076933308496) (lf 119311441649815) (lf 119311441649815)) (lf 3522835)) (node (node (lf 1171471) (lf 810733698323677212) (lf 1171471) (lf 1171471)) (node (lf 4362592311) (lf 108861181181966) (lf 4362592311) (lf 4362592311)) (lf 1008927826794610844) (lf 3375437)) (node (node (lf 48929945346057) (lf 900818886352863276) (lf 48929945346057) (lf 48929945346057)) (node (lf 57729259970569) (lf 114360215797796) (lf 57729259970569) (lf 57729259970569)) (lf 7986798663) (lf 810737553325326360)) (node (node (lf 100066766635142) (lf 8265105214304626065460) (lf 100066766635142) (lf 100066766635142)) (node (lf 1504262754050588686) (lf 7305739405685070168100) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 16443416757) (lf 109962102112300))) (node (node (node (lf 2617319431) (lf 83567179005976) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651925158) (lf 7969885227341442498568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332287234073) (lf 3490079)) (node (node (lf 1543675923) (lf 7527082315773431414812) (lf 1543675923) (lf 1543675923)) (node (lf 614467) (lf 8707754993589701623822) (lf 614467) (lf 614467)) (lf 123709958062288) (lf 3359067)) (node (node (lf 119307280490633) (lf 918844280247222316) (lf 119307280490633) (lf 119307280490633)) (node (lf 128107132035269) (lf 11141120038) (lf 128107132035269) (lf 128107132035269)) (lf 1621353597059530792) (lf 85766403588124)) (node (node (lf 24741897609229) (lf 963880277192015936) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843409) (lf 8707908128071660404772) (lf 1843409) (lf 1843409)) (lf 16577781943) (lf 123151745310766))) (node (node (node (lf 13356032135) (lf 954846689523777560) (lf 13356032135) (lf 13356032135)) (node (lf 11511025036863824265240) (lf 90169349013516) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 14564368537) (lf 3457327)) (node (node (lf 99516339658901) (lf 100059182366760) (lf 99516339658901) (lf 99516339658901)) (node (lf 117111747289221) (lf 134150351650836) (lf 117111747289221) (lf 117111747289221)) (lf 1925315) (lf 3178857)) (node (node (lf 990878240020267148) (lf 1008905279020367918) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15772262603) (lf 129755660517446) (lf 15772262603) (lf 15772262603)) (lf 130307833233612) (lf 918841536836894748)) (node (node (lf 1466419) (lf 16510050422) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 972868787567788070) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 134155989614776) (lf 107214598045750)))) (node (node (node (node (lf 1204363) (lf 1008916274136809539) (lf 1204363) (lf 1204363)) (node (lf 103916265447589) (lf 9127854088) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 7969930297422576746566) (lf 65426915254343) (lf 65426915254343)) (lf 3318163)) (node (node (lf 1155085) (lf 7822338305145354944536) (lf 1155085) (lf 1155085)) (node (lf 4362575917) (lf 891789700623810572) (lf 4362575917) (lf 4362575917)) (lf 6241820749) (lf 3547567)) (node (node (lf 118209782161559) (lf 1008916274136809512) (lf 118209782161559) (lf 118209782161559)) (node (lf 40136939708425) (lf 6789140491931134230550) (lf 40136939708425) (lf 40136939708425)) (lf 15906676933) (lf 3416479)) (node (node (lf 88255274378863047984037892) (lf 1008922871206674478) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707800064226900869260) (lf 135255768875116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443662547) (lf 116561319460904))) (node (node (node (lf 10000343173) (lf 1008923977362178134) (lf 10000343173) (lf 10000343173)) (node (lf 65424767508519) (lf 7674674271766769500168) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076770979996205891734) (lf 8707908152260916215888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326231)) (node (node (lf 385039) (lf 963856087935975452) (lf 385039) (lf 385039)) (node (lf 516151) (lf 129751902421006) (lf 516151) (lf 516151)) (lf 1843297) (lf 3457359)) (node (node (lf 48932092846101) (lf 1008905279020367916) (lf 48932092846101) (lf 48932092846101)) (node (lf 57730333745161) (lf 130852890460196) (lf 57730333745161) (lf 57730333745161)) (lf 15638257863) (lf 89620398735384)) (node (node (lf 31338833174565) (lf 963870381587300406) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510223437) (lf 9002839860469435924516) (lf 6510223437) (lf 6510223437)) (lf 1684411689229664310) (lf 116559171977260))) (node (node (node (lf 2617434119) (lf 819738698689380376) (lf 2617434119) (lf 2617434119)) (node (lf 9076653868811560468630) (lf 8560226073697495678984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 119311441764553) (lf 3227941)) (node (node (lf 7748434236364146507923) (lf 7379517370382741323804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663171) (lf 972855593428254734) (lf 1663171) (lf 1663171)) (lf 827427) (lf 3490139)) (node (node (lf 972878684850667668) (lf 954875276826345516) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 128106595131529) (lf 12349079608) (lf 128106595131529) (lf 128106595131529)) (lf 1908965) (lf 810737553593761820)) (node (node (lf 11068316684945203691532) (lf 1008918473160097856) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16309199059) (lf 7674674288259443916838) (lf 16309199059) (lf 16309199059)) (lf 16577798361) (lf 98960543318068))) (node (node (node (lf 9740205143286557491204) (lf 7379508360984463310872) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416622745) (lf 118756651761676) (lf 12416622745) (lf 12416622745)) (lf 8265118743802991411352) (lf 3424565)) (node (node (lf 99516339626117) (lf 4295344168) (lf 99516339626117) (lf 99516339626117)) (node (lf 8412670170696942895236) (lf 7969732111551181389844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1597603) (lf 3244397)) (node (node (lf 157234323701774) (lf 954863182198259758) (lf 157234323701774) (lf 157234323701774)) (node (lf 59928820162629) (lf 118761215164496) (lf 59928820162629) (lf 59928820162629)) (lf 1958119) (lf 963859940924637212)) (node (node (lf 16308936883) (lf 6051171642093026263048) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530389) (lf 1098969577134391334) (lf 119311307530389) (lf 119311307530389)) (lf 1711438234393477180) (lf 1008913531129298998))))))
set_option maxRecDepth 524288 in
private def p21022 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6a20dbc193036d0c0616d830086270b741894205832e08120d2c1910349315e1578c5685fb0b6c17e42f985b60be221cc5470871328e0398ca29a9301bc64f4cb7858632da647c2db191d351e1cb82fc9a8b0f7421d41b58a62062c66881b49a17036c6854d3f8a0e1aa469f4d4380d206ea369c3471905116e22086d308b535060358c7c9a77120c1448d3b0dbd33fe1998cfe9a7f00ec67f4d3d8a86320a69dc6ef0d2134e6103810899ef071c67b4d0382ae00fc69b424d849a0a6265ec04306ba0972354cd030d5118fe0e38cbc837b06f431f4d3780d2024a668ccd10aa91b360c9827d0d9934d60c982530a9206e20ddc1930375339625a8ce49a671b9c363c71f0d8d33fe169850719fd34c602b85550dea34aa697cc6b058934a616a8d2898f701dc63d42ed85a60bb2696c18b036933de0c5853119ed349e0c98d269a5700b409e80829a531084183442d885a1b4624186d10e2a1b6a693c2510d99348e0388c7c8e1b141467044d98c6213642a946f589b218c22e0c6a3010514ce0aa8d22869f01d41a7443985ba01d421c831289cf14fc188c2dd00d60c42003c5330ac6170438687130e321a4c37a863f09ce001c08a4d2582ae348e01f809299e714646794d2189761352679c40719e51a2e394868b051134562108d149a3f1a4c31f4d1585aa071429c8d151a3b08f46874d1b85ba14fc1a983109a33064c3664d178ba6096a20dc1490125105e20b848708350bfe16d82fe9a2b0e641834d09896605da31ec7170c7933f626f84db19ef08f40da47118ac615c22e1c0d702290d3e29f82dd069e33da1cccd090d650e461cc8391092514de2e28500837b1a4c38940878a6e0b5467e842b0d66170c3718710810b064c0de4001810a00040434d1385a600c41764c978296325a679c2db19e5334e32286508d47334c3514d1180621102679c04d19e5343e0c585390369328e2a08ca299e70d6c17f4cbd847a085465e8cf29a1b003400e8523080a0bfa685c22702113426371866a9a0f1acc681cd030a9d3416246839a9a071b8c37d444185a614441f682ec887f10fc24584408c9f01dc3274d0187ba10f267fc3ef05d93336291840519991bce16d86f299fb14dc215830699f7338402c8cf98df6020c317c6e30c5d09760a880670125096e12d829104b933060c48cc099e7062c6794cf7886e0c4a67ac00d024533ce298805f03690c3616e830c846b01c41884231846a0a3411846cd80ee1b32678c0f909661052677c2a3055a24d2094c2c30c1104960948019024933b62e7861e8e171c2c6768b3b03962d6a676c1cf03a22cc2385ca191422073450645bf8a5a14142cc854f0dee1c5c38585be99d72ea45a2821715f533a60c880470349339e15d848087a30f4423c84d699cb007c0558c5a99c71c8c338c7030ce13386297855499bf074c0f941ad8a4e06b237ec0db0245136634986fc833f062401a81dd033d135e26c848509ad1a1638a868482f7059c0bd4cdd87be169a382c7190e09336e00d85008e0f0b5403183068e031c043834cd9832615142804cd78d3a18aa66ac0810cbb1974669c7190c59334634e86f68d5b1ab438b862a999f1c84364c7150d91333616d835d00860bfa665c00b0cb61c5c3084cc985720b1a175c2d305d5331e38b86ac998b06240cf4cc385a6141c19782ea8b3f167c2494cc18422142401c81a0997f141c1998554997b09dc333c6670e2e1a1a65dc0db020d120624084c6997312c4177839c996f12f42ec8608996b0afc086818299670b0405f818499330ae464c4cb1855a15bc2ff4caf89921206165838d8dda1bbc34d4387870e12041c64cad886232ae31186529953131c1f8816e8c2f06440208525044a06aa17dc04d05f5185600586170c290c5603a8314994f1714304848b0b4d190638a8640862b0b7421c85470629329628c82f89947064c12881bc994314240cf463b84fa17d230fc2c30c0d102e30f863a880310042058492993f064c2a081ba993b12c41d04c9b809a042264cc2a305951b5664686888c37186c36a8458992f036c0934c9587ba124a649c3450cc932462aa8c8d0df1323e293804f05f9323638c865c99170d2c332c53f190518860258229021105ae3108664813b05ac04e4c898e021b52187c2dd061d320e16e83108c9f0b7464141018202193a643c3b5190b189432a4c838a960c42640c0db0241040639486e481e70404079802882f312cc0bc4c7f8962104a63ec2dd062931ee16e854b06291aee39486ba8c731c0431c46ff8e1e1bfa63cc7190d451b362a581bc8d7f1ca436646258c4a1afa337c71f0cdd31de38e86e68c47188c3684c758d521b8c33146d38d461c643694c738cfe1c543234c718d461c6437c4c6f8cfe1c543904c6d859e1c92635c6970c8b1c7c3224c6998be0b1a33ec6970e3e19f2633c2df05c2124a632c3d90861318e16e854300ea0c42630c4a902dd317e38e869698bb0ac407b82cc98b705ec0bb82b10211316615c82b712f5315e25485fc8de7148c17f469d8e2e199a314c6290d39184e30986f309cd19de38186768ce71ca43394c5581b600a2629c3dd08291c7638f871c8caf1a54325c7290c9d189e3778656859f189c325417982ce03e40bc42cd82ce05e2141c2cf05060b32628c49d054205ba627c2bb0305313613582b70599) (ReplayFast.packedGroup 6 0xe2624c83889c570dcc1b5853f18f938a6059817c9c4f1244246843c9c4b0614711c101098d30862318e0c94bf305452f831f1841388624683a1073a01346f24e1f88ce374a268c4b908ce134270ec3d908960fe270dc29f1c2138665158bd703922eca70bc5cd097a182270ac0f91a11384e2e6843c9c0f0ac47034e1183a6078a707c3d90d21383607c84129c1702c40bb45498a9206e2704c67f0431381e07b81749c0b14840d44dc38556370c2d5864d0e4e37da6d3c1d31b4d16961288073190103762d280dc9c071a2c33681e083e737ec0f94e01817e07b26ffc521034d37f62e786089bf7189c33c4df9836207b2690c3cb095a348233dc21b0d1619ea6fbc56f094a1802269c4bb09a532c62528cb09beb0a7c0f1438986ea0e226f9c4af1be312ec1eb84d49bdf16a462b4ded879a0dea6f5c2a90b5617f26f4c47b1ba5379e24683a09bcb147c17f4de3854631a42fe4de1858e377e62f85fe98df0aa463785fc9bbb1a143294ddb8a460bf26ecc5450371375e25d84d08d9719343654dd581ee08ba6e9c3d709ad0ede1ba83b69ba31c9434984c2830f02fc0c34c85990a0eda2a3c5470619373e0898305190e061a6e6c0e502dd31be637821a9b9712ec6e04dc982060b321fac6c907e9371e25c846709a5371610581e495af0c1456b4dc3854a127c05180eb02e5370623884ab09a536fe2a081b89b7b1ae4324437b86f6124a6ddc04b034936e628d81a6861f01d41874db780ae0ca429c80830d5a0c1a6dac1490df936ce28d804103511c361a9870c8dab364410986d4842304ec1088c558cba0002310c06d18a9081629c81b281bb037410245698ad20a62204c4090c41358e284802f0c5a18ac646869d0d3e06846b182a503a614c402b8d631a5a07e415e86758c3219d40f94db189761822695c0711a7917062e0844099ff00b469586a319fd35361f98d4c9b5f189436b4dad80de1c7a6d5c5310aa936a610381a09b4f1a2c33681e29b4b00b419a8d729b33149c6cc4d978096365a69cc5151a71368e0258525045206aa216c3d908593686293804f0601367e297832b005e142421945698ad206526cec0310105136e31784da9b3700ac0298080844b08940d54d99809e0bfa21ac02b0a5610ce26c8080871f0e3c1c984350866124a31cc63903411b8628c83570dc134560268d148dc301243704d838a32360a6cbc51b0447088c0d54d9580ee324a6c8c2131b21364e28a82ea9b1314fc6c44d918a260682638c51518e1363e1bb856a8dab1b5413b46398c7203ba486c5350365096e12d823d1219363603b81ba9b1714d402b81eb0102335c0d94d89869608d26c3c073193d36160dd84e90351360e1a282fc8c67087c0d240a78c66029a108c03b042206826c0c05f047a34b26bdc03d063a35ec0d04d6d9ada1be26bfc4850879053e033814f012535f628d81a89af7323437c8ce09af3122c2684d77807a14546b982111aeb1aac0b581a09ae70fbc1764c758a2a331463a82ec9ae3149c0d446b18266186e03084210c361ac26b7c041034932466528509192135b664681a08aa3323437c85508c7318e43304d6b84c2057a6b4c0f70562359e25a82cc9acb14242aa4d39807a0bb40d083e71a71358e29881c903650e8e02b81c91a550e7e1cf84890745356601d8d589aab2f1c6504d298a0e3552030c0611a5135861ec8d5f898e1a343734d5d8a9206ea6adc20319b9103e2078300813715a404d819499870dfc6614d5987de0ba25e5cbcb1565355e3228c509aa7140c2a74bcb9796354c5594d558d52328267bc05f19ed354e0358b37075a31f42a18b3e9aa31a4432144db8df6136a65fcc790df232fa6a7c5050aa9328601b8ca09a9b14441764d4b82220c1a6a3c97b0226264a68ec4b10d87104c352c49107391566034871e8aaf1b0c35244db8ab2136c2ab4bcb97962cda68ac40f0de533f6035830e8e1b01ac386409d86f20272638c38105d52f361d58ab2978f31c46544bc3978e2f341978bc299f70eac5db4ca98a0e154a650c3811985316e2fb859d0be92f2e1d58b34978f0c8c18c8bc6978b02a40144729895e05da38ac71517960c8c5e9471f8a8a06ea38cc71917960c645e24719865a0c845e147178a061542005c63900151c5619c832117991c3e2a583128e1b14fc1894703893a32a2377c32b19f51bb60b38c5a810f018404346e380c63452370c2db1a8d1b7e193870c8dbb017c67e46db80c6347234fc1891941068e0c481a2834306240d042e785a60b9a174c2d305d10c1e16a83068367062c0d940d98d3e036232cc69f0cb1193634f864c8d1f1bbc34746938dde1bb2318c6930c611876371861c8d671b8c35946b98e061ae233fc7150cfd1a3638f868c8c331c7c30c46918e521a42340c7290d011b0e38786c28c6b1c6431a46118e2e1842241c6e109051b6636d84828daf1b7424146918dae120a347c6df09051a3636c848285131a4414446378d1e0a2230cc68d0511036631b80d88017186400546118c22002a30ec61d001534260b38d089a1f150c1864cc180c6343a11ac2dd046906b60c881ac833f143c0cf4ca5839a330217dc2db05f5075616d8ca481bf05a406f4195832a07520dcc19303710dee16f837a82eb059c0ba417782ce05da0bec16702f906ae0c881aa834f06440d341a98322)) (q (ReplayFast.packedGroup 6 0x76c34546379c1218da2ecc2c30bb13b96787864699bb07e44e04215855e0852143c07b1dc907d610185af19b907c60fa828703e13c962e9811f1a2e363477a4f238ada0e7a759c3c71d652b260e58ac89e4316a42f842158c8a1c74630821518ad3c7e2d985f69e3b0a9c25180eb02dd39fe15b82c89bbb0afc73f467d8226091c6ee818284330b1433e821898e731cc4d2826f138131ce1328269135d086e639821a9dff16cc2804a2f89520abc5178e3296b73bfc5ad4f1b853e078278cc47d06e5216e42d89c1112e09b448e4f179ae20e7a63fc2ef18fd3c566ee82449dab11f476a445f87ba117c25882ef082132562588c52941f12c464a4a0d9432283c0e18a0c9c5312d41588e289e270a7c1654f118ca63c3e3208144905b20b441880289def059c63384b5106137f61618dfc99c716a42fb41e3855a078c671860083bf112c77b41438ca619040a141998332077a786c1d303bd314e2308c52833303840cc4f0b88fa15842fb4f0998be0b2a535c37f1b2528d6258839a945f193453541ed9bf607b2510ca2f1442073451a4f078afe181a76cc57d1db13bbe7778a11168e07245ad4f0598d60b22780c4a31e013c0e25182a11e03039c0b74eff83862d1a77ec015004e041a77dc2af18c13be61f185c70b623a9a77bc3d919593bd6236843e9de70c7452a4ee9813e3ba2535c7270c0128165358a38940327fc50081cd14093bc677881cb038a2cba778ca0f037e2832777ceef038e071450c4eef969e07445074edf88da3b7a776cbe71472072c5da4eeb839a2cba774c2cf1c653b9e0fe85cf04ad15266ec85490c0d3b9622281469dc71d4c13a87a698cb112c6324e8b89663a2a770c4a5070617fa76fc5491a3206dc039843e94d728b40e18a6a90b7216c13a826b1225216e446826910b53b766d682569db70a8c2fe45d98bb2183276cc5731b1d3b5e2db80fd04613b562b083709da73abc1624199833208c2768cc6d1c65379e2428de69d9f125462e42438c9619cc121868a9d9b3adc6304ecb860a2dc2764c6790c4e32ca763c65703053b1623183dd19e13b0e38e85fe9d7b12a41578ebd02dd2cae5f98b2b047a301a714c0ff1c513b060cc822a9d7f0b040c24ebd98da315a75dce1b0ce2192275cc5a90bf93a7e03981ba99b30b0c0fe85611d4233b42e78e9f0bea32dc2be857f04ae096423e8cdb19b2009c0914eb798d60b2a75ac65705953ace177839e9d63195c0c24c9999323abe34a8ead8c9632ca755c113114d3aa614b828f04592746446810f13a13a9e0ff85a69d4b00b409d81d10ddd3a8e116822f009606a2750c1ff0b62329a3ffc7ff04d21e9a74fc5b50bdd3a7623985f69cfb12c41778e7d082107ce65982c103e5090e0f6824302fd2d2e5c08b3703862d2a55ecab51566070c55e4e9b808e35f274bc2b91d2d3a6663582829d2f0adc4c14e9585b60b741b44e93822605fa748c6ff0cbd3a3e21a8cb48b47168c2804d4186e635041b44e8d85de0e6a745c10302f9174623985d09d13315c07085a9082d383623a8e0c9d0f192c742c69505893a0e32c8e669d03011c0d44dc98562372273fc113030539f6248839a9cf703f420b45d185de105a2e4c5c90ba21402732c2b10599373e15f8dce873314e41cc4e31854638c21c4c2ab071138ee02b8e3a99ff0ccc67f4d7b8a2a35ea672c00f19c939062898e4098430f746104dd5856237526e6c2a71b990e8e19f83a29b3f073c6cf4c71806a31c263ac03d18e935ce01d8d728c7f04c431f44a78556129a719c2af1cc9364e01e8d92840b018c1024deb894237aa688c3351a21353601d8d4c8b4b052c2d24db580ce36d26fbc2ad1bed37262598dc8881f148c2074d71809e35c2387c0770e1d06b602781ac894f129c7194e79894e34bc7194e778e4e18a464c4e758942039c157816e825312ec0944e738b6e1052738c0b11c2939be2e782589cdb12742634cad995a060a735c2b102f1002e04b8033001539a608781829ccf0dd424f84829ccb12a40b84e638b9a17c2730c4b502f5397e3048605056a15e464281848a6f172c29b4e5d856e074c1628289047207b2125c0411c09092612582850491060664381809cb700bc28486ee9a7331e46468d38881f0134207435f86be139a72cc03d0a2a0bb2093c06701b60524093439980c20e646c04e41842e068228fc51f1c8138fe66881b2836b08f40da4d758a2a00f46a682171ae9331601e85151989336e00e8cda86af0d5c71f42118a2a084272bc5071b55395628382ea9ca70d0471f4e51808e3812727c04b1c09149606080d4844b149411246398a26085c31c465d8cba329266accd5198939360e080809aab14d419781c31aa9392e00680c08aaf155c1754e49891e0a543054e4789520abc2ff44358cae0b22077c33d0a12073c21a400b801603ba722c6e50989390e2e6843a8dc70ca437142e9826e10846db40e398f2185407182e8860f10741834e4186aa0e5420282f89b3f01646cf430780b20c1a71fc51f072a0bf271ec32f1aa938ee0e28141010538e6278857698ab31540cf4e37869234f22e1c41d046e015409785c28deb1bd46544cd799ae020271ac2bb059136362a58d8c9c67028c0b84dbd8ae615d42804389877e126405181711b7a0e22718c60f09363782717c49d1b9938b616d82df0735) (q (ReplayFast.packedGroup 6 0xfc41f78b6a968f0eac5604b3181ae332a597cb2f17020c9c5b84b2f86720c845ba47d5817e1f52596c2af18d2391a173c2e718f21be46a94441997e1102595c6a9006d2c1e2978d2890a715841b44037806e214a537c5611d29186e09c861a824f08dc20e812694cf0164016813b0105088e025822294b701dc71b4a5380aa04d42ab4a398a0e0cdc6894a2d8a061bba503c02b010121562988d4e90a70e141754557866e3672285c437061d0b9e28583ed06fe0b9a1e2c37f0a1a155c1e245718ac607742b846a589621a9420c47a98a6238fa382ca0d039e0724597417f85760a740fc82c502fe1a5236ec0e71dca3c02344c2bb195d1a1e34b869b0c8a1c7434985db8e06315a2e3c10d196a099c78842ed806214341764399837e0e6220dc067007e106a13bc23d04ee1a1c2e3869d0db9171e34486870e0a1a745984597889a30f229ec1dd03d61ea2270c4e10b5910e629e8597001a06ec2ef8f750b2e171c02680430bb61784027800d0a7a199c2c98a0704620c5c505830308720c4c0b085d310a621546038f73067629bc1098a2c9417282c51c8c2d064a30f251cc3290676309a505ca6714c20c8452d4a079416299c09f8a069417050409d8b068ccf3bb40e281bf1459171e2cb800d0a7a0c5c2ef859319062d1c6138c11065a30b22cbc5df0b2e171c2c9866714a6299c1968a608ccf199c19d8335182d199e60e83311879171e2ef85db1eea165c2e383170cce299c6248c2d1b2a10e45fb8b2d038a04d411e8d7117aa00bc36a4667862e177c7ba85970b8e199c19d81411eea17842ed8593184e310c21c8d951ae22cac5f98e5d166e071436a46679eea176c5378a5b1b2a10e451c8a0b0272017c11e858914da35c429a8a2d042606fc13b86671a59171e2e383210652164c53045c794ce0c947bc45978bbe165c2e38593168f2d1c60e831918792d1e1818321168d1e46058839e8b8f165c2ef85c7182230b41968593168d171e29e83170621165e2af831705fe0bf42588c47019a0f3c2cb858f0b8d165e2ed8c350abe14f417e83cf05fe0b6c7ba8db317a2165c0df8bef00d235722cbc2130a262a7c01a84b107ce364433087010b5a165c3c88ed70126006c66d8dbd06ee0e823c8c79111ea36f40ee8c3097a30d7c5e84c478bbe3ddc2c98c3d0b120ea46234f798b2630f27bbc3210b262e222e3c55f0a7a0e842a3866506ee171c66d4e4d805e39327bac5e116bd1c1e29c8706968f305c18d8c26966316b42708d8094232cc45a381c114213ade75b8c509ee730b421c8d19165a08f45fb4f7189561042518c1bf14611226248848908213dbe7b78a2b148606fc51b4f6f9ede072c0e28bb29edf2ef40e08be29edb12c42084c07966e310c1098c0688b70fb422d4d33892e387469984c49ed7043415f8a40898712a42618c7718ad3c8e37386450e3a38cc723809f1e453da677d8cd303053d9e6e68cd31cd13d9605f8c84958f0a9c0b74a0194022b1a773c27b1dcd336613d8cd89c1b12cc7064e5b839e396a672c16719c93a4e15f8e929c8300e47204e2f854e38ba72ec02f166d19e633c8e5c9ac707246b140e385a6038a216c49708593c161508f049ec72454226891a845b08b468a822a906b20d440e844710353b0e1518ec29ec311f423683129daf09fc76b4835889a114441a4f5f894e2502782cf0502e13d76291830098db31b46584f5b857639a27acc07506253d5e02482fc9eab124424484149ea70aac0b74f5185220a2c1164f4f81ee05927a6c5b708313d2e23e83709d170ac47454f49870a205a614c2a102e1146e28d8c19063e30a2647c51b149a0c7452b451b86560cdc60642f9991e0be417d85230461145e28b851b04593d1e32b8f129d633ac4449844f13c13ac62298447112923ce24e8499092e23ca73cc2ab1cf103fe15880ff009205d250bca1717022dc46cf8b369c730b0447f4e2389d238e25fac2bb05952d6e5ad8b3096a32d445c881c316791836145860c97c30b044c34bd384c20b225ddc11314812ec608081829483388c0c14a2985763ac2510ca29175e29040e181cf14412ebe51481d1038e2882520ca2303922eb2514ca29148206fc0e58a2094832f840e08a4094532eec5d881c51451289e5e98a270386073c5194a27944e07245d74bd397a6298c0e08bf49e130a8c7848eda9cc302c47304f45899204040c24f43886a061277fc2c11c493aae15d8e2482ff0b040bf45af8b5e3bfa6ddc28b0c1131ce1608e6883df074c0f742459ae237fc0f3cce9073d05fe32586810d1605fc0f38244984307e479949d199d236ec0ba45698ad22742581c4b318412c062fc8b168ad304347554201803e08042b44ad398e6244c484826312392b2625984128b47319c2d18492940328040e88ac8958f2b1c56981cf14012bf65808b0303862bf233ec2bf0cf93d061ec868c816712d407a80b29e7f317c6644f3d83362d120a1c1430305086e0fc821a9e771a5478940b3816605da79cc29d05953cde15185fe9e6b03a470e4f3383a60a9430c460185521802798c9131bba249a797c2631d0d086e153821b1e393c9e2e68f269e5b099c1234c6f8b5612840748c6e9e5715b42d48600843307e413182189e533c746368dea843703ac10d4f2788c23402630c71b0c860a9c630820d18ad3c3e08781449c13) (ReplayFast.packedGroup 6 0x2c140d583f3042e2cca5b9c27f0fe12d964108305107d2c1616e82db16322dac5bc831d08562e542ef8ba695e30c7c5b54aef855231a46f54adb812205923e3c56f0f8d001e16e8b7d000e0c745cc4ac39072039c3a94aa18e62043c3c14a5d85a21dc250fca1f03822d5a508c327065a1f961b788028e333bc450843898ade0e22196cdd3064e0cb438c860f06de2082196c32d064e1f946e987f10c1e126c15182dd05b615841b483bb0d110cb61b78dd3064e0b6c17088210c1e0b441998771065a126c52e881b152b1b9c38e8dea94df09bc1414a5784de38d238cc33305a2374c16d87190f121e0c24d8a570d2e1a6c38e86931db6131c2d484471cf61df238cc27f0666009c00e80f70e32298c2d48dd503fa04ac0af47199ba60c9c38c882094c7126c76d87270c52295a52ec835098d295e1518bf4949b0b0c7734a35888e339a38cc0911e9d1aa61938a6f1005146e0b384af1879130e2dc85f6865b03e456443278e320c9c26182dd06360cb45b844c385ba0b6c1938b6306422d82193c01509da06a416e8b73064e0b6c26180d30a35130e19382db0d521c6406380cd0b12163c6e9839f09861f1c3de83c314991c6606983268d530c9c069832705b61c6406685890b1e28d40ee86a8949b0ec456d4a3595420c6454a471985ba0b6c38c8b368a37146c609831d186d146e19183191831130e61d831918350cce25e8a34864f0b6c28d833306520c6c26183270b26293a199c51b09860ccc16e82db067e0cd42c98c0e86670b7416d851b09862924199859314b1146e5268a5705b60b742c9851a94af0b7416d8c8f14c6164c526c2dd05b62b0c5268a5706322972561c2dd05b62b0c192833118192b0e16e82db18260c7c60f436f85ba0b6c2b0847d01220dba532c3a9174510e62568e2c85a30fbc16e82db14ca001c1688b6116c62d9c19580d314250b461f782d1063a29940038b9885a30b745be400785ba2df460e831705a2007400a831f06362e245c78a1f087217942f58bab17522d7c28885990b0e1634049825d174a2e84064812d163a2b0c02d82410856001a532c9f907dd295616e82db14aa2d841918b6694ab0c641978b7493f30b7416d8b6f06322df23dcc0e715e1130e26182dd05b61ee2418c3371de5209e013801d002a008c1de83c110591ee63dc8a490642292a3dcc32d06362952261c33514c911be63684a687df130c4188c1d104e1044237883907de27e43dc883902da0b74013801505b60dac0488753020e039c58249f98822209c2378831098605b43dc89f915de11f477e49f99072039c23e87528f730f54261446f906211bc4fc8b8888df130c1e984d68823130c208846f0f71214e1ea88528823130c2398827082212145b28a35107d104616d82e108212d9626183d5083a130c27982db0ac2350251ac2dd05c2390a413c8310952132451a882709860b6c37386450e3a38cc723809f0ada0f1c1cf4a35983a28d437386450e3a38cc1c28e46946b20c425484c8904f20c425484c9183a130c16d86e7188e209c2398b649063130c15784a9146a20c460b844508d611e423e8473107e1d4c41c83d91e02039c1fbc6470d920fda60bca35088a12a46158c17189130ae51a8445095231241dd82db0c8a38cc04f871d1c8e15b41cf8a35188639d423e87489063130c51a8c2b077630e46188831095230d4373871d1c8e0b6c3228e33013e15b41cf8c4388e6209a61ac445098d30c651a83bb08de30d44134831907220c42588c309873130c51a8445055e12a40b684ed004e00541f38c470dce30e423e84c7020e1d4c78080e70c9a1c9c72383c5007a06a45744c3988f228d261ac4ad1861305e15786450e3a3b847194b658c8a1c747448efa946b0eec53744c39886208426184a9188a206c5b28c170dce13241dd8a35077e205a208cc35082130ae1c0837f18552d9626182db16ca32fc37386450e3a30e47198e4709623d2265fcc431cda2082622cc431042130c25482db188a2d946238c498dce131a623c6450e3a3bec1f98c56988b0b6c1f78b6e9887130c6e947b985b60b8425587b9186b104c2d480e11d791ee616d82e11ee1130e61a8c4310360f643dc84450986205c23d881b0e8a39d43268e66988711c43dc4c3d8976319a61cc2db05c2191438e8efb18ae03842d484188f731114261881709521ee261ac4450986205c254881d08ce1ee641084c70dce191425387b893f327e461e44c3895230d41dd8c1d13f230f441084c7098630e437384b10c8a206c1f98efa987b132c2668c66987312a416d82e1098e130c37385a90c8a3bec07083f30832206a61ac4a905b630c425688211e46131a618c2df05b638b41ce856d185b027c615ced11c8d0fbe1f683ef1d79307616d8b6e946b0b7c16d82e10962104451a839d0b5215b404f8a2e982f1c7432282db18ae3bec2d480e107e2105c40d4a6585ba0b6c19d83291815280e5328a570762280a354c2dd187231141d48c2a8a5b328419786a8849f14b41998d3e849b093c1264c0780d214ca5fbc053067a02025bfc05516fd2fbe34e8cc71a9634b25c5c059005e33525bfc02f026a072c04140378a1a00da597cb2f17162dfc1918b7297ab2c4c58884c11639108655d8ab909822b0a20fc41f161e108c5bd441f8842107c58d4bd197a22bac1f68af697a3)))) (q (q (ReplayFast.packedGroup 6 0x6a416e82db0f361d643cf878d1b86028c5548a99151235ec54e4385800e033c1eb84ed003a005401185850b121c7c0d480b5166e0e145f88c3f154a070c3cd875901461e321c2c01509da06a459b82db0822109c0ee87bd070a2fa40e18c14884f2a440e18aa288231e6c2b7878c86673a1c7ad42e187020dfc54042d19eb6195c71a428794aa0b7416d8b6316e20c745c0426d89360a8c34440278656292a003c28705c20ccc136800705ba009c00e812305a2126c3c1877d0e622a841ec82bb0d3239a4587865106df0e94346433384da001c1b782dd05b60c9c429833286df09b4003828705c211cc19982d10782126c3c186990e610cce3078a5c85a309b430782d0850f0dbc003826d050e11dc19387710c1e1042143c28706de001c136860f06660f3c16e82d10ee21e0c1e08305184d0cce136860f050e0dbc00382dd05b60b443b887830efa1ddc18282e31821001e13684fb000e0a1e2368332800f0dbc14388350f8e0b7416d82bb0936183c5208b7d16de109c4fc8006884f205c40e8375084e357a375c6b90dd513ee17087c709f51b7618283b289f7126c13684fb077e0a8c30786888d33113c0808f5a89f70aec24d882b0e92113c087860f148110b624d860f1db50e361c682c888330efc264426d88320f54136842d10060c9c230880f060a203c3a182dd004e0074091810f161d10b623b84fa84db10641ea8803064e10641ea88030d321114236826d08320f3c1ea86dd0936201c405880f06ea0f64182842d0d1a16ec35e86070af20eca36ec2c3100e200c40787f70f9a1aa61ba80bf1b9d1a6620c83d5097e1a6419382e108fd1a661ea880289f70c9c40144198d5213ec13682dd0d32106440786dd06de3b2c40146dd8d32203c222849b04da12fc23f8cd9098a1fdc365c6e50c96377227dc6a9088a1f8413684ed05ba13ec20c880b0b7216ac6118699101e0c14401836f0e8603a4699469988da0b8220cc2dd004e0074239847708c2200c3a18123101e0c140878b2687df03a42e3410182021312136c3ef08321f1c13683c110061dac24e82c31c2e0dbc40787430f9a110e1608f6687df10643e3826d040e13cc2768027003a00543b587f707820fbc401812d01ca099c08280850f2a06ac140856115f909b613687f70fc20f0466c880284db09b420c87c70ed509b613683ef8e860f043f2426d8f6a1e5415583bb05ba0b6c13683c110060fbc260856106d211ac239880f1016044436e4419877e201a1fcccb306ea02fc1df8c84865b16dc23b8e7a850f03e423b8a3c828f0ae416241439e3a1b2c1fc40cf8f4e204c15182bb028620e43f881470ea6033c32086990589051e20c8789028620e41968442819f033c16e82db028e20841ea856106da0a1c1b4414788aa01f40a347f188321e240a188390f4e204c1378ee308870dbc22188208833204c15d87a70546033c279801d1df6191434b82c504de1ffc3f881bb1499050e40982bb0546033c20c8ee302861e246978efa8287204c20c8ee30ea60aec3d380cf003a0b6c0b384b318ce12f441f810f028601ec03e882108e60f5471544438fe2033c013801d002a0b6c01187c701ee20b41718aea85c30b74013801d05c232dc25e85cd0242110a196c2071026033c27684fb065a0dbc20c846d104220e42dc883f0b562bdc0a68b048fb3074c0f9c0bf03e51f1e16f82db096a0f3c058839c883311dc196436b81623a2a0a8c10d15c9033e0a88753019e1e2407287f10f4e2b0c00e8015147616dc410809300fa033c3c480e102a22b0c16d841706d60b7450a8a13063a11cc41040cf883212cc1b5854d05ba0b6c06783d515e20db2067c419090a3bdc259883910420b8c0a8875301d21fc415884b506d6038427b84ed05ba0b6c413817516c22d8c19580cf0f8e15dc528441982a21d4c0708a1901c2204c0a88753004e007416d82e1004628f420c8a4508c217a43f8883f04e2048c08787d9018202fc556436b86d6054400e801501262b243c48a3b82a22b0c2398a3a95930dac5648af0961b0f647418f5a95e303840a88753107203a43f882b1019a05d2564c015003a0dac0a8809301c211cc51e4a4585b60b842598f4c943320e40748b0c86d71e9c16e82db14320daa51ec2db05c22b2251dc1510ea6038416d8ac301ca105c2db87f0943328f40a8875301c213b400a8a190bca17ac5228a3b00fa2084239883901d21fc40d48230948b05445d04a3b8bd6179416d8a4516ca28ea50ccaf114312d961f9883908e611845b24af182a21d4c16e82db00fa2bc44104a3d82a21d4c16e82db171228f46078a59027601f460188210bd211cc61783f3107128f60a882dd0bd62e3c51e8ba19dc6204a5c7c5eb0bca05443a982dd05b604ec03e8c05180220841f9847310712e2616e82db06d70c9c41083d506d52c3673287f095e30f541b64a118d921c8476d442b896a382a0a9c1fd058639ba0a8ca1105ba11b423e8477107e208441c815302a210ac52a830501a62dc2215c2dd05b617942ef8b0507e62c345b0842b16d9054e508815308fa208423b88390f4e13cc00e8b8907e62bc42f281bb1ddd2e2616e82db16c2284c195832516ce164c5b1415382a628425b9c31f14312bc616e82db14362bc45bc415396e6081c0a984ed002a0b6c236847d08ee17a441f88211072) (ReplayFast.packedGroup 6 0xaec71c45e39d5a1b9227ecec30d2d133e0898b1c895b0aec7978ddc88730a840758eb6848f006c27a8c7d087108fe0c9819116a62cfc0e18b92846709f47924197889a39b20a8c1511bd212ec0098025032e06446e08dd3020e08fc304828b045708cc2f4822a847f178c2ee8230842f08fc15182470f0a126c30787850e5a004c00d802505761f8427e877f020a2bec65b82170242203a123c72d09ea064c00d8025004205441eb8247095a293425d87630242133c3ae810d08ce11e43bf876d0626030405f8305155d091e1eb8773048e1d7473b8cb10eb513f615d8193149a1d8c12ac26b1d1d091e123872d0036009439f81210976133c24384ab0ef22c34709877e848f1cb423884670ef22c343bf423f847e183c6f48784847f08fc12a8763048e1d8c0c981910eaa09a47ba8b5a848f091c3bc827f09fa1d7a123c5bb056e0a8c0c88ed702a21d7c3c2826303f2183c16386950d02091c2e681130efd08fe12a8763047e064476b81510f0a183c15182b70ebe098c163869703f21d74799875a8efb098c3a5c2b71bc513f615b826315dd08fe3bc84a104aa1d8c15b8191047e16a42d5875f04fe3d443a585f11c2e111423d877f17761e1211fc779094213bc27e823f0b7209fc3be860f0f0a11ec25d87ab8bea1624302477d84aa1d8c15b8de304aa1d8c1348754847f09543b182b7047e098413f81510f0a183c6f1423f847e1d2e30785f108f61e1211fc2550ec60adc0c98de317fe08fc625425584fa1cfc151825502160aec75a81828e7f183c09487848e6f1df41428c6e8e670ae473c45779c4e0e8227cc4530ee1104624d8f08842f104410b874a8823205c3f987e884370f1c74642178e6e03ac39641519bd213e42778013004a13f40c881510436372c2dc8109085615dc20882170e7e15bc39980e90f7d1cfe3a380e91045085e59e82171739104657a8af70b561fdc2b787be843705446f48dcb0f5613e42778013004a13f42dc81090fd210ac3f383010aee15bc2088af482a337a42778013004a13f40828dcb0b72086c0a8875f0fd2039c39f415182a203a43f9c0e50ef1054600d802515ee16ac094812102a21fe2091c01b004a048a10dcde904361d2a3eec5930e0b1c145068b4f03822cea3edc4ab09a51e3615482c48efb37ac62f80ce8e7f086c27784fd07ce16e40128013020a13d400d873f0ebe1d9c15d84a10b561e343bf8467025217343be812110151cfe39f87dd1e06190c3258129196a1f6a39fc5ab1e3a191434b84ef09fa0f9c2dc801b004a04a40908ae7021a0a9c3f982710e770aec162421b8e6e1cb439f85ab043604a439d481781ce03a43af44cb89f200842658dec9027047c68b480f897a3c9a405cc83087d201e0c9819114ee29e40df8a7a90072acc0ee8abe8fff28a414142558326065c16182548fef1f9c2d588228fe3162467645c983f23cb221ac5c90c3d086e131821a84f310d40c1422f83fa09e411747e589421a323f0c10f089e29023e6c4990576183c3e3c56f0f691ef622784c68f6b0a8c6ef82ca8f1b38743c68e688f53192c62747a7897a18123cfc30516511e6e7b28cb28f2b12bc2694143894603ac0a141df821e077a3c6c6c90ca5022e047808b00511e262e9811f1de9167e2978507063a153a04cc099008a001a094c5cf025110062cf84010b711e0e1cf81ad166d1df623c87778ac217b231dc5cf0c751dc624b84c680173bec0058e328ed70f6421744b9897235121e6c4ad079a1352310cbb10989001e00386208b5f001c2d74537800e14da2e4c0070b911d660038dbc81e7001c0794501800e1402014c00700511d4e1988a6a8e9314c402b8509039600bc3a48d2d0ea6020c1338d6d1b551d4e28484d88e9314c428481cb19a11d1602b8d6309e51bf625e85cd0c091b4e03586d289c314142708d4e829b053421b80750df91d0e2038c9a8e6300bc02a80828da318a478946a381b6052401f8d388bbf18a427fc2631cfd13de63886a3140d13ce02b8e4c80bb07ac02e87a889db3ccc34b42d184e20b4214bc297051e08aa266c007015a2f12240ceb1090100460088cf48903278c4f2844b112d10465b483f31739001e2088de9000d0c9e3258f5a85bf0a8424e8480850f355c37340cf853a09c416440158546339a003c411000e0c9c00a84ff09ee13cc27682df0976182c30282950b46177c2668286800f005400380cf1ba611e42338471088a200c3a2881d10360f6415d810f195a16ec34cc4bb0c09146e1d48b8689f70b0c305443995722e141d88b70884f2d545d181eb1581104600380ce87970aac7804385940a07040e78bfa85bb287c5a242db95062cfc0ee8b9a833b29f459a81dd16ed02d653081c117e5008e191833d1491005600380cf0a36005400380cf0796161421c401d8da2319200ac38509da007400a82db004616142c4871f035202d42138411033a0e0c1bf8a97151a070c543419d802a13b40d4801d0e3e162400380cf07ae374c16e82db0f7a06745e1881708ca0db41e2c0c71795067600382dd05b606740ee84fb03862a341e28a8e89f7001c16e82db152e2a6c1e2c3190789109e00a8023016a13b40d48007019e27d461e84ab084e13ec5c882dd05b6070c5f58bed15260c6458344fb85ba0b6c5e18bd717922f3c5838a88884f005401180b509da)) (q (ReplayFast.packedGroup 6 0xe40168d15174e141402b8051025a05645c6833f19f236aa028c02d1a2a15342f6805100ca2874016804d13ee101c17d82ff09d206bc195833d16f62e1c1c78312835f019450e80570a6200bc01c802d1a2a2e9c282843280a3019450e8039005a013400c805116f601d458d8189171a101c3a182fb020e08847304189867e04dc42c40518032015c298802f007200b468a8ba70a0a0cac42c8051170e0624560806d163604dc5f78b8d0cb636a43a141898762162c5d14065805a14cc0328188807300b401c8b5d00f22d0c0e781c3143a301c5aa40798a4e088a01cc02d009a07440e681c7143a2d0c5aa876d0a4e366407e81aa805b01e45cb803916ba00b40e881cd143a20ac5a1402d835e2dec19c8225163608d401c8b5d00f22e5c57c802d174e3a9431f8a1d16aa156429c8ba2805b0ce40d78b7b00722d740168079172e2be46668405143a36641958a670cba2d0a19cc1af16f600e45ae802d00f22e5c57c831706ba0ce450e4225844a08d60168079172e14242828b4310422e9a112c1af16f600e45ae802d00f22e5c57c8ea5197a28720d7c03916ba00b403c8b9715f20d0c0d78b431b1a36645aa8405174e18fc2858b1a835f06bc01c8b5d00f22e5c57c8509194a07342a841af80f2010e0218b9681df36345aa403980f22e5c01c80438a5e14a45bd4039807235c45a1403980722d540168043143a01e45cb81cf01dd010e021835d02b634da077c02d01de17a45d340ef80722d540168079172e2be4720865b0c7a03bc112831706562dec6938d190e1e170c58d40ef95f2390464686f900f235945cb403980f22e5c57c818b1ae22d0c0e181af007228740778ba71c82198c31784f281df17a4016405181de2d1a01ccaf9007200b4021835d199a031c0ad8cbd012603343cc8ba715822c6c0288a851c82025c59841af9ae22d0c0168079172e06bc112ca1d008608920d7c31700f22e5c0e181af005a015c195833d16f62e1c11a800d009238dc54285030cb61a740d980cb084d140e0168af91c82067c5d3851f173d08d67298b9f046a07741d1c0d1150908d67298b9f00f22e5c0e18af9007206bc34f865b0cbe1a7437f81b30b162e8c2138503046a0df427482fc844b0c5c0ad809301a601ac5c3832316f506260698ac1009f01ac405402d80f22e5c57c8b8d0312287419f802d16f60e8c5ae85290dde2d0c02782251b1a2e9c5aa8505039234c2377c079172e00b45bd8529171a062450e833f15f214240e786ef1a622d52377c02d0d6336345bd45298a6214ac5aa8ba300ee1c7a1d1c079172e2e340c48a1d03a200b45bd833f15f236345aa84db074500b657c8b8d0312287403c8b97067e00b45ae833983a2136c533402d80f22e5c2978af9171a062450e813d067e00b419c8b43009e08945d3850507e21bbc35881c916362d540398d84867304f472d4189971a20ac5a1818916f601e45cb852f0672142457c852916ba341c03c8b970a5e010c0308b1b029e0d640638831968e2e1a294c1cd192106265c6882b16862be403c8b9700860ce41a3818916ba073464885290da5062603580cd150a031c56080970126142401c8189029e2c6c06b805b1062070c41ac64f16a920c63cc827d0c2a346437c8dab16a90ce603c8b97067220b60698b869057149c02181a8904f36b453243418b062e7a11ac341046920862028d988e8b193c5bd407980f22eac2c785e5173e17e45d3457187562dea03cc571158201e43a28a1c90272b043a2c35f102501e62b880790b262b045c383ab0e8901e62b88ac100f22c6c03a8812903b1fe440dc587102f0ec45d1407995f22e3409e857100f6042c0ae807b171a1fdc5a1881716aa01e40e0834510b2164c19d8b86902f2b0403b88138b26202e5bd87f987562e1a3fbc07b1d36164c06a47f3973e17e45d545718ae22d0c0278d7c8ae315c46a48b548fd3179c5ae4571818e28740e087e916f60d146958d8917462e1c0628a850ae21efa3f4c35b0fcf164c5c346a38d462d721adc0c7143a070419280c509e60ea4542862d174632342c0819f173d0ba60638a1d038200bc28c800d00da01c458d8b7b05d22e341ad8cf31a1a0bfc57c8ba707ce04bc06b86388f7f163c5cf474599262dea077c0ef018a2a12077c0b7018e287402b833d01de1d12357c3350d4717ac5c6453987520ec45c380c91581049e6ba8d77174e17945c640638a72018c35186690d5e34b409387068f23074450e477f8ab22e8c5ae877f0f0b0d441b1851b16f51dfe0e68b431ae20d365c6854d16da0d340698368869b0c5c1a68b870efe2d5429881c3038e2d0c5ae824b0c2e2e7c1738ba68eff152c6a1477981322be23b9c55f1e3d0e460b384bd07ba0e4458145c180620cd42e0476d808234da2b8c3830a1e067c74885708ed715fc676476388ee33b413e85cf0afa15fc2d785f082670a8434a86970c961914627813302dd08661e78790836b0a7410c405f80be06d210dc4b104351d7e223876a85a30a74168471183a2294a281c5030e211d7619788308e2f14ac38b475b84fa204a25cc45d09711d561b38d0282a709ec0a94243857a090a33cc69b0cf1038e01d80e2840305a41004219856e08620dac1c7036908460e582108e7f09845d742038406169a396c2bb1e250cb676b8d7106590e361c684c68d03) (q (ReplayFast.packedGroup 6 0x25405d8007158100ee0158b55038a015c0008b6d0062145401d804d0c5a18ac63c8c8d0d3a331c6c98e59198a068424f8209041e01445c3805f1b122dec1028cc10e0e074c11d83d906ea34ea02fc00116da1a74015805f0b062e7c036c037074501961ed80d91ccd017e5aa8ba3084e2432028c00116da00ac5aa8057006213dc3a98a85173e16040628ba31b162b02026c02b16aa015c0008b6d007607140188080807700ac5aa81c500022db4018831f066a2dec5c6834f1636179409a823d0daa2e9a015c593005500e623e8164805700ac57c800116da00e450e8b87066201445ae82111686013401d8d491d362b045428053012e0e0403f862d18f218d417580a509be038a028c039143a328c58d805500022db4198804d00562be401d807f0c5a31e46a68050809b00e450e802b15f204ec0978b5d19462c6a01ccd49158201a401c8d1b16f500e61d880358ab22e8a015c035083a00ac50e87550e1a2e346da841e805701345c3800116da00c41988d87163601540158b431b2e368c5ae8ba7026a144403f862d18f20bac1bf8381173e3944542402b9b0e2c6c0268b87005600e45ae402b80022db41988b7f0c5a31e43a98b9f0b022e8c1d6802a809b00d402f8361069601345c64061902e2b0202fc05f171a17945d3858d0fe5017e01a841d0e1e01362a08e9f083d00d601a804d00be28741b28c0680bf00045b68ca31636017c3538c890bd6179c5c68ba7066a04dc1f6845880bf00045b685eb0bce2e346888ba6809b2e1c01a804d143a301c1a98b7b104e2d1a028c5e7174d013601a8d9716862e1c01cc00116da0cc401e8ca3163617ac5d585e7171a13045d3813708b500d66a48ac1006a2e1c6c68570806b3524560803510361d1201ac6b1006a28745ae85410606352474f8ac1163604d43fc836102c610fc05f8878806b01a464f402d970e2d1c5bd402b9a922b02000c02b172e000450e80c7102500ae0008a1d006a0d645c3802b16f60eac0638ac08057000450e835f068e00d45cb400180722e5c0268b1b00022dec03a8c92800300b401c8b9700a22d0c6cb8b5d009a2c6c6c38b55038a036c6798b8d02820644194805f158201b404c8a85005600046db862b083a1a7466082370255017e01c881d172d01360168039172e33cc5c680511686365c5ae804d16f61b8c5aa8c9f00de1fda026c02d00722e5c67980511686365c5c68b5d0282146402683451b2a345417f8b55174e0f9c0e28277040e06b2028c039172e01445bd83451b2a2d5402f82e90cc9017e5608039172e1f9c0168039172e01445bd8d9516aa07040178cf3171a0cec6c585891745014601c8b9700a2070402f405180722e5c028805f96aa352440e8ac080a300b401c8b9719e62e34194804d00a22e1c3708357150a2e7c28781dd1715014601c8b9707560d6c5604039805a00d418b805116aa36345bd852f00be103c5d3806106aa2e3401c8b43039e396c36f8141026e1bdc5ae8b1b198e01cc1288307192d00e6016805f006a01841aa8b8d00a22d546c68b7b0a5e0c5c2938039044636840398b5d07ce186c58d406180ca2e1a02fc05116aa36345bd805f00c22e1a032c05116aa36345bd806187562b04037803880bf00d418b802d06aa0e5c1ca8b8d150a2e7c02f8b43039e3154096813700c22c6a02fc393072e00d41aa82f105de01445aa807b005a013401c8223003201cc0b186ed020d014601a806505e20144016805f04462d0a02fc05f0c5e1bec0e48531006a0c5c6b2406580be18bc37d81c9006a0c5c016840f10aa2e9a02fc035062e017c2798b4280c3036c02682ef072e0e4c3768cba80bf014403c802c80a3072401a8317005a2d743a48b43032201840288a851b462e9c282805f163602640688ac1062e2e1c1d5800116f605041a18b8c80c314c401a8317005a18bc37d8d4f1b462e9a028c057062e281a01cc02d009a00e40e78d85168500e601c871f174500e66c68b7b0a5e00d418b802d009a01445c6803916ba36145a18065163604dc03086ad0e6101962d2802c80a300d41aa851a807300b40a08e5b1686149c7408e4f150a2e7c0158a2c806b00b40268d15174e141401c805100ca00d450e80fd168600bc6c88c8d0df205246f28b9f0e2e2e8c0a68ce116f601dc69e414d867e0cac19e8b8d16f6296c5c3414981fa2d0c028802d1a2a2e9c01c8035143a00bc6c88c8d0df21984380821307ce101c270833f171903f60168d1500a209842a68d99080e17ca01ac065005a013403480351686149c6cc81ab01fa024a01ac149171a01940288039005a34545d3814d005a34545d38d91006a019a0a6cc8d0df21b7c3a2414980ca340c0164065805a34545d380510a0a2d540ac84071b322d0c0a6805f0e922c6c50e814900c905360168159080e36645a18b5500a200e468a8ba703122874195802f16f636440a6865b16361a7467b418996aa00b40ac84071b322d0c0268de5173e014401c815700ca2c6c67b8669191a067c033c0cd1509019602682ff09de036c03380650051056602882610a9a00b468a85f280a300b45ae805100f22d0a028c05116b9019602682fb19ca32ea028c05116aa019450e802d1a2a2e9c02681590312101c6f287f2831300e40168b8d0312169458d4159825a396c13e8d1916f501460328a1d005e) (ReplayFast.packedGroup 6 0x13d400d8c830bd6282c3db83ad0752077454f80c515b101560c881930ac200da029c2b11cc101460c98191016a2cda027cae103ba2b32026c4af02ce12ec009802509aa1e5406884cb0e520ffc376404b853a12b2023c19303222ccc5a481c316cd01160518ebb094d010e10b8766808313d4369403f8cce2f9c5e081c1148d00f60c98191168a2e640e18b568077064c0c88bfd17b607045364037870a28145da81c917b100ae063802a806b183c136403183622b12016c49b1ba237aa015c19303220b7200eceaf0595005e2d784b301e6314a003c0d700b61842000c007172e00045b68017066e2874197882c802f001c5cb801709b6001c000802d003a00dc1b9836d170e2db450e8031002e2e5c5fb8ac100e200ac02b8b550a9600d2015c007003a0004016803706da0dcc50e802b16ba2db45cb8711163610dc0188017170e2fdc5608083140e04b409d8a8502461de2015c007003a0004016803706da2db450e8031002e00f40218007000200ac5b6801719522e5a01bc02d143a00dc5bd8059002e00045b680310102001c5cb803716f614bc0008b6d002e1bd201bc007172e14a401b80cb158100de00e8349171a001c5cb801700022db40168a1d006211045d38507006e28e41f384d9005a287400b8007172e00045b6805319fe2be46cd8557150a04b40a08137008a2d746858b1a806f005c0038b9700022f1c5b6403580aa31f421b8b1a805b005c0008b6d000e2e5c0698b87005a38f4033402d800e2e5c298852b006a2d5200bc017173e00dc0168a1c806f00dc5aa8007172e27dc0e881cf16ba01045a1402d802e2e7c00e802d1746001c5cb80010f0a0d3201bc007006e2e5a016c007172e00b45aa80378392070c01d8a1c805b001c5cb89f7006e01042ac8b43039e287200bc01d0002001c5cb801716aa072450e834d06a20d8c063802c802f00740008b6d000e2e5c283801700562d0c0e78a1d069a03341b18a850a5a2e1a00bc00116da001c5cb8507002e1c7c5d1852b1b0a011c5958a84806f001c5cb8b5d0efe1e4200bc007172e27dc00b800d00d228740e88b5d0c6606a427484eb03720654126401d80022db40038b970a0e27dc00e8a1d006e07440e481cf16ba2d545a1802b007e2e1c0208b9f0a9e1be463c806c8083148470281a7001e003410f81bb09e2065412681b6807f01045bd8007172e00ac0008b6d0062141c296859f150a1be401f8c7919862e7a020c007172e07240774037808200045b6801d143a00c40038b970df618bc01b8a8500962e1c5fb80c51581012e1d18037800e2e5c0008b6d0df231e401b8ca1173e16445c340438df618bc040404180022db40038b970a0e33842aa8b7b000e2e5c2988834807f001c5cb81cf1ca22d0a01ec05700aa2d546938b1a8057001c021401d803a00f45bd401d906a001c5cb800116da14c400e8b43008200ac0e38b5d0c2e092c5d38b9f007a2dec03580d301262e1c0ad82e7171900f606380d3106100ae0158b9f003a00ee1258b42805700045b68007172e14c428385530df231e401b8066803b001c5cb81c300561be400e402b800e2e5c0e1800116da00f4646869f18f23954015856f173d00ae0038b97038600045b685070b0a16445d18b871aaa017454280c3158100760008e5716d9001e0038a1d00962be400e80c7158200ac29980d3009d00ae0038a1d018e2b041b28353101500760258af900762d0c00e8007143a00ac5aa800116da2d740df803f171a01341a98b7b0732018c58d404d80762d0c0158b5516ba06fc0258af9003a001c50e841b009900fe01d8b4300562d545ae81bf000e28740258af9007e00741b3825d009b096c58d404b80562d5401d8b43003a00045b6804b16ba06fc093404b8bce2eac5d385f90f7d00ee0038db3143900760038a1d00022db418b801d171a0c6c2738b7a803b0c5c0038a1d003a2d0c020803b16f601ac29f8f61012500ee0038a1d00022db418c8b870b0e0324030401d8bd62d7418b8007143a00045b6801d16f60c64416401d80022db401e802b16aa06fc0038a1d00d60d3c69285e516362be45d3813101ae0fcc31c400780022db40038b5d0d5e16245d1858f173e158c0008b6d0a1a00ac5aa8535003a001c5ae80570062062c169803b1b2e2d0c0e0804b174e0fb468885c118ea1a8435581370d3a184c0b581b31a5a166c0d081e91e661a0c2e4404b800e1fa201dc01d00022db42c78b9f0a1a2be46d286ab0c6200ac5aa805700022db4018801d027a01fa00ec6a3000f00ac5aa805700022db401881c500762d0c02580070cd219ac63c862f0d6638ec0418b8d025a04ec09a8af91636036c1a7840916f62e9c383851105d6344c1ba849f07d60072025c00116da0cc43f3400780562d540e2805700022db4018800700961aaa003c03b168600045b6800716f6013458d834f00ea2e346458d11170e2e9c6dc822915f2356474d83811509013601d8b4300562d540e2800116da360429a8ba30b022e7c01b8e9b1509001e0158b55038a015c0008b6d0062001c35a804b8c620202003c02b16aa07146608239040a1b6c01d8b430e0e1efc02b800116da00c40c5850d05da0bac1ec849f06ea001c36c862d0c4638ec218400786ea2c6c0c8800116da0b4c1ec82e5093e1b6431184311ae62be4032804b0c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x16004800505b20b5c15d869100ce1a5408a82410591032606484bd09360b4c16c82d71012201425a8d690fbe1a442e685ab0d8a0fec0708dbb0599006e70a80d9100a0e44406844d0036200206cc179053603e424d844505b20b5c30782bb00ce1a44085869517a6057a00dc3c7003503264068447101102661e084c880df1b44378405f8132017c039806f1022203424d82d905aa0b5c37e87cb0af202fc6d783b880df01cc037883d01920304065c07305aa0b5c37e87d70af202fc02386bd0771032670b828b1cc102d679f8cb0814b15fc37e40998ed201cc3c3806f8936026202fc05f0ed2017c037807301321e1a037c05f00e6126c3c3406185a60b5c0378f3680bf029402f80611c2a02d4060c0730936129441740b5813e01cc16982d905ae02d441780bb8f8a15bc34886b7071502d604f82d905ae0264055c6910d6e025a04ac1170236010a030c0a500be01cc16982d905ae018462e8e07092a027c34886b7012e02643e28095105d025e16982d70f6602544024061812e01cc03040a580be01cc25a8e7118ba025c030c83700c21fba04bc49b012e02663078070812f20243ef806185a60b6416b84a10b56018202fc07300be1d4424d80730ea2025c3078740812f01cc3a8807185b20b5c6af405f821e01c402f40958ade0e2a049c49b098d020e24d860f098d01c624d807080bf01cc02f881080bb074c02e407f83620922039c0830942387c039880d07a220042248071022601fa045c2d70d21020e039880908e201cc3ed880880ff04a43fa4069858201a203dc377005101de77d84a91aa101c616c82d500e101ce6f4807f00f6348403983d1102a1dd425d8dc100ee209203dc07f0e5e0b6416b8dd308e201ec251868d0ca232cc39a407f82da01fc04184451ba5020e6e584af07ae13440398083095e0f5c1e880b1085638841e6408380be20a2040c4e9001a0bf2039cdd308f637cc233844508e2129404088330e9e01cc3c04081897637f422282bb00be1cf4089806680ff37cc397407b888a01ec23d874c80f7017c233883280bf017c6558f5a80f30a841388d2f1b9901a605f806880ef1154039c2d305b2128c07383f71e05016617780590b5239f4244856d185a32e2038c0470d9e10ba037c7230d720e2a036c5a90bfe15b473e406985aa0b5c643818480cf0b6416b84830cb2060a032c09102b9018e15a8e6880c30fd436c405f85b20b54087842e80bb0af46fc404785ae0b64346401b85de11d425880f91c1a006c36183e107be00bc05580470aba0dca02cc4b11d7a315c07087251dd21b0a02bc561078e0dca02acdeb0e4a1a4c27c405185460aec13582431d09005e28e85650051004e0098016809f004c3b1404d802610d2023c0130115010e00984cc8083004c2d1403d802616ba01dc0130a6d00be00987588057004c079402980261402012c0130051008616181b88037086c2488c7e8027008406380d300261e3c3c584f50036009405f87d915720ea401e8c7d156d009600987a50042031c069878f005602fc55c83c1075210843cb8351156d008601285910ada004c3c9878f0f16006c01080c101aa027c70d8ead0cd900ae009878f0fb21e2a012c0130f261e3c15c878b053e064c00d81910042030405f80250f4a010c3ec8ab3156a27f40c280d10af600bc02b8627157219e41e08cd71a5900966f981508027006c01080c10056004c2c880248027004c01d403f9c3200fc5fc81c114d100fe0e781c3146d00ee0c9819116a100ae00d80210182004c2c785930b122afc5c183ad173500962c2819303222d2c11f83ad1579004e00980250326064438c85eb0e0900966e98013032606443ee802b0026006c01080c109ea064c01281910e321c142f085890ac2187c37e8c830256091c01d84c1083e20ea01dc01b0322064c38285890042030459c8a0303822d32009c02b0ada064c0c880d3019a00ec009803f09ae15840278b4b00a213040ee8a7e807f004c01d80d3005615b41b3835d0b2a15e401f856d019a034c1cf81930322013c5a5804700a20b840ec81f30fa100fe0098091009a0542009c0130036024c6f4801b0026024c015803b007e056c066856d009e201c0ee8050807f00ac063801b09ea15b401f8c7d019a034c0c880410b12013c2108051033a0ec416d40518c1e1ec2027c0cd018e06443ea87c30087200c538404189ea006c63e819303222af459780bf0f9d00fe27a8013003612f42e6803f1906024c2368ef5029e1eaa01fc4f50dfa034c01e8e170516173465b84bd018e16240668193003600940c8809108d604843d585ed087e203c21e8281044e1b4c243817d073e010c55e804716961f5417084c110461ee43a3403b818e034c27a801b03222f2c01d86fd0b1212f465b85cd007e320c369809108d61eac2f68281044e000459d80471672093c574403f83222cd201ec0130036135c2348465012500ee06980c703222f3459b402b805600ec2c4803c807715b40c88bdb0076034c06380cd18822b8c55581dd07061eec1d5839f008230ca015c1930056034c06380cd007e013c56e8aa70a7a2fca027c0d3018e03342b68191075a29cc02783830f760ea41cf804115b100fe0c88b37075a2b32015c193032200dc2c98051007e0eb40158acc807f06440c98037007e164c02880550b26) (ReplayFast.packedGroup 6 0x62a10bc0350936085c43884c90dca192c65a8cb712f1086e4488cb51375085e24d81898582062210ac56f055a129c05186490ce23842108cf5f11b9083e15c8f12840b2174253884284070a7c66440b5854602d20fac92b01be261a0f9cef90b6a00a20f4c2a919dd07561578170838b0a8c1c641bd84663b7a039c45300e506ce2be8028835f121468241ab897a17620d4cb37035228fc0e08bde8353072c51841a396b6068c0e38eea83472cec0df8b4e833f194432586450e3a1b942ed419d98b6130a0cac87708a221ca0c9c4570c41064601e816a83170dd405f8e5e831302fc7a2417d817e38920b6c5b50abe17da03ac3dd087601d4680416b88c217342f68561029d05661308e3482a30dd41df83b4829f11841ee84bd0b9a203c0a6c7a718c610ea0a4c49d092e239a0a0c43d0876047469e413d92f6098c4b740f58dce1bc431480f482771944325869501e904de09b813b063a2dca09dcb75066e285209bcb6116ce0cac5094135972a2d045bc8d9f143504be05f8eaa82571e24327875a824304845814127890e35fa091c56b005104866ed8ec482370de4015402794be1d740138c0a822f0f8c2d3401f803e0f941bd4115853a13fa082c11d020904264ed8deb1351041e13185ab0e95041608c8024803300640068108820715e43ec40ff8932114417184c50dd60e1a07ec6f1053a177a07ac2a3042a38d2079c2a702e103be07d829681db0eec1d040df8936132463b8cb0800f037c01240038006001a005c0030015038e001861c81b712842d5860081b332cc4c540cb857e0434064c0e71ed101de177847300ad01b603685fc80e70434310407188f6134a034c49b196231dc20c404785763d1c659400989321062001c0770006002424e8071001201dc001849d05b20b5c03482af09061a3c02386590c9a1c943738c570e0601ca034c00900ee000c24e82d905ae1a3c39280691bde000c157800305ae0b64004849d0d1e1c9403b80c90ada391a064c0030012127416b82d9090619340b8809f088a3d5403b80470dce13241dd868f0e4a327472380030012127416b82d9090619340b88077008e1b9c2648383100a000c16b82d900121274241862900ee2fd2034c0e100d103062db845e80ef01dc0018009093a038a05dc5ef0abe080c01440ab807a17bc2af81f50051022e31283b880ef183c004407399661f4a034c00305b20b5c03b406785ee041202fc2a1022609e2004c073000612a416c82d70d1a194465987d680070b5c16c80730006002441b8067107a1f94328805f08961d44224881f088a158431d8ddd0ff9019e0398003001220dc25080ca8013000c039878700121d440348e148013000c03980670182204415d800880cf019c001807308561e1a034c09f00e6000c3c382d305b20b5c058882f018202ea033c0730006204415d807300061e1c07c875102061fbc13882a91da61f5a004c0730196002441e401b89fa033a004c10f00cd000e24d80090006183c3b440098006006c1df877507821dbc004809100d21e0402f844505a60b642b080570ed20bbc3bd808b023e09f42e981610be603842d48a1107f5022e001801b07821dbc1df87750012024402f844500ae0bbc3bd83bb0ac20dc404583f10eae346404b827f01b61d8204bcd711441022e00187690eca1d5c134874a80d3000c02f8445088e1dec030c2ef00ad006e26480470dcd0026001805f0e5e006c3b4400585de0f24244839c8007017c00180090936139427180610e821d34151860f088e1d3c2e680010b7a06f4002406188a6202400dc60f09360b6416b82bb0d22019c34a813905050026004860f098201a43e540099b92002424d82d905ae1a4402386950ca2006c3a0874f189e3774211873d0b9e000200dc44f101a1fb413882828013126c407810b00ce0ad470b40038192017c0308dc901ee0ac4045822f0ff6006c1be812d0936000c6d0823110120984151860f1cfe1a6c34984188007081c27282d30012000c26e8aeb16d603b420587090b59022e02f80c900c2372400d85a9011637dc3e0406180360df416980610b52025c404860f16de103c06c409786fa385404f849b05b20b5c36b868f0d721c94216809680c3006c1be849b088a0b6416b80ef01f2385420b809f035a02ac24d860f00c215bc67587ac81df0df416982d50fd620243078b6f16fa368467580f505f6360c1a3863b0f3a346416e40c98192126c071c2d905ae1a343288cb30f95032602f844708a2006c1be849b088a0b4c30780c901c203dc06d87ed0fc617342b08b6f081e17b206dc2d305b216ac6f58ccf07f5032602f801b0c1e0a8c228849b0192022e045871a81b3036c29180d906021674024817502ee0a2c242860881b70b4c5b740d98a460c0407f85b88117126c16c808a81930f9c1be800309c6137416a8cb10bfa37ac2d483f117a22bb46d08ae90346323437c854f15e60d140ea401b8036032424d844505b20b5c06c882501b620cc226881901c61a4438d40e38c1e0a8c24d82d31e6e17f42b685a9078e15845b785950bda0bc42be803a81b7183c151849b088a0b6416b868d0d221a5c38d85cd050617f41308f2081b3006c064860f088e03644148d690fda37ac393862914de1e8206cc01b0192183c223849b09ca138c2e680010b7a1c4c68f82a3025a)) (q (ReplayFast.packedGroup 6 0x29a00bc5851c92163c711819d01f20acc02784770bea17dc62d80dd081a00f420180170ace124c3018298833b37fc71183170c0e0a5c28e85dd03390a5e67685f715a606e40ab829714420aec48e43179bfe388c15a82c300422b4c14b85f70a3a067214bc0e102ae288447d8909120a249417485ab055a0a5a053c8fb121224844598dc31249000e00180a683cf06b40f343079ade0f120a3c697028d0bf6138890885f702fc48242f7817e2802176c1d312120ba405f82a50ce90ba648481f91225047e13e811e84cf0ae413342e7888a15da16ece931bf6337a16cc931129604340bf42d786ea383a123c2d71965007615d801c840b066c4da411f823e11b40b1409588ee385407c809502bd07ee23b8ada804b0224012418f812211f47a74039812200e20c6c18d031e1a2a0d0c113108d050e1ba83bd0db9045e0e9824681170ae404540e38b56050a05ec57909f5022e13482c4808b0b64022889110ca21d4659812905ce2222022cdf30252011442e8205108621bc2b786430146192c5178ddd0b5221e410d84671c2e1734052857d052217b408b82dc808b37cc17481291be612ec022885f017a21a410d84670b9a371c2bc848706ea32cc05f843b0caa0c0c04540bd85460ae46ee864b0d2a0b14134884e808b15bc022872b108e32cc050c2e10ade074c15182b90ca2192c313866f0e3a186434a82271bea3c6c6fb81fb028e02f405c80a10a26038c134866303410ba6174886085d70ef46e742e9842a212211fc1f91e6608fa16cc2d91145088e252822285b3225c43d82d910d6223465982e7817e189c11342e18572098c0fc84ed028d0b66252887b19da32dc2e785790afe15f4453837519661e6c32883bd0d1a22741ec8561054e229202fc26300bd099e1318ed281af0494267400b81ae002a111c2b90f8d086e2e6869881d303a40a281f5041a099c22782db021e086c32886530c96188c372822305b2372424d82e1098a0b961ec836f0ebd0b762af8028844707d410680e904460afc0a28267043619440fc860f04730aa430c898703a6253a111c60f137503a60a281f5041a099c25f8dfd059233b42e7848b090a0b642bf857d093608e432586e50d2a194c32086510d8e113c26282dd04ae0384074822305c3183c4ed4223807a1054239821f0576088a16ec26104e202ac13c89da85b708340fa82db0c1e239216dc2db028a049410681f504ce113c087821b0ca20b74322860f1cea276a10dcf5b04350b765898473093a192c37284c50c1e087a16dc20d03ea051425f8267059208e432886451c5e0b6630789a884cf183c4ee424f84ce03960728dcc841b08340a2812503ea093c169c10f1639093e4e5810d16390836127820c84733d6c5f08e68841b07d40a2823909361ef4372864b041908e64ee89b309360a8c15d823904e20e344f784570b9e33b44f4857d0afe0b4a127c145049d08367ad81ab130d082e2d4820d0416105c0d68afe85ab0b5432142d78cae051e14f814683eb07d4307819285ab1afc632423d99da293411e815281cb03947724277929a129c471424f897e0b220c9c145032609dc0c985cf19da15e42be857f089e12640878375077e0fe412784c50dca1aec35f83b318ca0c144c4898505a700f42398776854f00f4166424f89320dd41df84c50dca1aec127419389320a9c092819284ef113c24c83bf098a1b943258cb504ed064e4df810d057e064c4eb83d5077e2c42166c4730bd90b260fe82c30b9e33b466c827b0afa15fc055847f04990a9e676857907f2262a14bc1d30cf509e62d58f3484b716dc74e41f5828a07d412d8499052e313415182bb04f20b2413084990b9e37f4676848b0afa15fc05d85a91db6096612c8724852f113c26383270dc90a1e1ba8d60850737744a041f5850612641df81ab03e90a0e0a2806912a509e624c898103130efc0c44277996625e2136c5e30011097605f8efe84b71a6c12cc6930011095e2278f0e849f0ecc2128690849b17d412c8d8704ad06ae16087e0827f085c78941338b5210b2098c2a1093a0aec09984c7071a04c452041398af206aa07ec0fd001104ce150813f026638d432181390f5109261518254827f31441508133027e38d20f7c2bd036207ba016c4510059091e156856f094e028c3218649145e1a2c3388dc4848715e41fc424188a60fba11fc6511965064e1e18192847b151474f4195832a115c2298990826304c4143405f857e017a002c4b1000908ee307841082671274099423984e21cda11ac3bf076d06460528190845f111c3b842298a4610020bfc26302fd089e14f8678844b0aec13c4217855e1a1a0a2c1450c1e089410b8227078222644c78cb30c961b940a784f913cd071624d81c4844f158423584bd0b9a18142f685f5196e02942be81f30501051610b8145043f0efc1e089d2828b085c10f846b0ac20efc4c38cb30ca6190411384c1196e173437e80a5137617d42f6857d021a09840c881f3028a276c07489a8844f32cc32586e509f2276c110c2210df908961df8216843f0efc4484217842e183c10f898710e2126465b86fd1c2e02944bc857d056a04340c8862108a6262210fc2170c1e087a111c2710f19087e24d821f097a173437e8cb30316192c37284c508a602942be819113b50886052857d0321087e44884bd0b9a) (q (ReplayFast.packedGroup 6 0x6e45d640178b0a33b437e89a5136e06c405f81ed1d25003e007890511f6005c025891d05722b4c17484ed0405003e00b8001001e25544c6819b03a60b040268001079e079c4c68051058632dc18380bf159a03146f3860b0b1236b401b405195a60142026c2a50ada16142ba85731c06013466e403f873e327417a807a801f00fc00b8079001e3264498400f996e0b0c00083cf03ce09bc151819b17820c1c00782030d2e19bc786809f1bce182430582530b1200da007c26f13420b44007887a80f300fc13782a3002e01440cd893104ce252a028c001079e079c5e08281004216242bf8dd9006e0244188815b02ee037201fc26f002e0a8c00085750b0a15cc0268e97058e1a5c38e856d15de391c04380d312ce230416c8e7110d5005e00b890511f600fc025c10319d900fe00b891d120a23ec1708912802f00041e780170ada079c01f826115a609bc65b8955131a37f4676819b1bce162418380c505ed00fe00b856d007e17e44c6895503a60a940cd8001058218dc0fc807d1381003e1e78dfd19da09f4007403f802e17e42fd8001079e15b401f809b0572014403c88c10102012a04dc56d079e24c40cd82bb036a01e44c188d1010337f40588de6807f005c2fc856d00020f3c01f805110d6012c6768dfd0b9e09f4027857d0b1215fc2458de7035e02ec2fa80af08fa1bca025c94b0362012c2bc80a71d9207c2028c2b9054600040cd81d300a201f616183cf19da37f42478de70162026c159829903ee18da028c19b00020f3c0f38b3703a60ae4151863703f2040c37e80210b2a0c1c5df8561144617944e3833b177100fe00083cf0ada079c498887b033606d44c18cb719da37f413e8307001f16246f380c5001d005e00083cf007e0984569801704de33b444b89550b1216140cd81e700a100fe00083cf055200fc4aa898d0336074c16081e11c0619b40fc867313820b0c05f8cdf0af2187c30585d70baa1214246802f0742079c09b403f855200041e7807d0102079c06382b9014200fc1628cb70d2a0c9c4b440c79262066c59e40818246021a03ec001079e034409181e7014221ac01f8ced04fa1624040855900f900fe4a581b1007e00842ca8dbf17c500fe2c48dd9014e00fc0638ace8143066c0504137818a2b2a050c001079e0282091c0010b0a15d42b9804d01a6012e4a586fd009625a2069c2a90336074c0f0866f028d034600083cf1262066c04380a183ce2cf2043c58519da260c2c286fd00962682028c08700fa06f402840818102021e04381cd037e2fe2043cbd7038e2eca040cc09177a070c5f1407d80fa02040e581cd14d1020652181cf181101f65de8bd703a228aa007ca211402363414b830e800300040078ce9019a0344062807d0b1e16242b0855b19da1bf406e8ad3037205fc0d4830d04120ef4102808080fb00040078ce9019a0344062809f00fa16542bc857d0afe021c2e78cb7015617bc0eb8d8d0e3e00347ae836d0e16048c48f40878af2376451088fb120a1a04176407d8ada16147118ced0372288447d8909120a1a0417482a91b4d00060078ce9019a034406280a1008a0a042e78ced0af2162411b800103ae06dc0f581a71b1a094450b83bd010e04d42f4837100fa2572043c5bf0b322c540438b748143003c67480cd01a209f405080210af216246ec81d6814316142c78e230dfa06e40504051818e034c5e5401780a20bf448e400f801e16246dc8593033a005c2b0855b19da1bf456980dd03720c3413981c1018e2f2c104819b026d0826053820915a109ce4908913124e0bec1ba82ea838306a47b780810412077454581c113f508261de89628103288c1928bb6801f003c1ea858b01a633b437e8080801f003c0ce801704e6031c2ca85790ab2068c47d890912422414154856f0d020bec0e9867515aa0824565430f99f62cda139c01704e616520cec19d0fe20674187858b19d90c3e187800f834a35bc007800d0a490c3e0ce8ced196e15e41398559018e2f2c0db81eb157a0a5e0cd80a684e715e406a8dad03ad07ae49f87d912ed01f60cd8b3703d601f44ff83ab144907ae3ec8994834f258c3ec899a833b0a040d385890afe162c0f580910112056c641819c83d703540f581a5001e392a0f5cdd90af2075a09bc9b5077a04da0ebc705036f23ec3ec8904834f005c37e802107aa164c069808082ff23ec4908913124e048c2b782fb02260c3c5584137936a25dc4d286a9136d048e47d8921124e15bc17d8ad68103037404080a1035a069c09b84e9061902066c681b9036e020409b40218b2a179c2f0855b0abe181c30282910526122c24685a70245005e00b8e230b0a00840bf812d19da0a02010c0211a6a181a0bfc0450b1e16442c28e23002e09f437e817f012202240ad8313033b2cbc06e417f8b0a011437e801704fa163c6ff80a18e0a23ec48e8921120a1e8c48980a11e6105de38a8b3681bb25744d889c7132a0b844ec405184e609d44d740179c4616142c78dff002e011467686fd10b606e4092856916422c9453a8b1f1646070c47d891d120a244c0eb81eb00a1029e05f8930802f37fc2c78e23002e029c02784770372057c08581a3123a2424482817f1225029e00b85851c4633b40dc80dd051605d425b80a681bb388c2c28ced0372005c3058485014f37fc2c781770346) (ReplayFast.packedGroup 6 0x157c050413f879232e2097c4b11eda12241cd83df005d03fe17783c906d1034628b8ea280ff0aac24e816e80b701fc3078005006a034403f84bf02b603fc24d841d024a372458e811303421ce402d885e81ff12fc0ad849b054604bc2228447089a222c44d8ddd0226158432882250e3a09846718eda80ff0344002841d006a12fc160807f02b603fc44281870226194432285b7093621841568dc9109205bc0b884a701c2027c44883cf033903fe44983d9092e107425f848102b622140c381130ca2194c34686210c4603fa03fc03501a2001420e84bf027e11142268481111e15842db815b110a061c12d85ed0226194c13085bb0d0a01fc42b40d1800a00d40c9860f0326065c22782c1021e03a424d8621077639a43288645083a16dc0688f691c66038404f819d8d4a0bd42db84bf02b604945ea8b1907fa17e458b857300763a9c017857f0c0e0a441458d710455034616084bf1b92126c31083bb02b604945ea847301a1065e25f844f0582043c24d86211cd2195433b819712a2056c4de80bf02d624620cbce690ca6188c328810f07b21d7c1d287e4832b39a432986410ca21b1c0ef85bb083a12fc12b8e1d04c216a42f785f10ac211fa0c9c4bf083a056c09282d2830f377444240a399620ab42b780a2820332cc1e081008143156c2c4858f1b1e00a2039c55b005d001601a800500e605fc050405b8c1e0a8415c820f1e761a5c10b864b0c8a016c627417f8c1e3262050c9dd014205fa051c71b0e461a2c33881f71d820792050c27f065a27840c388e912a6028c2b78a2f014216a478589d6830f09fc7038953013e15bc050818f13ad05fe0c9889482c308344504005806a01cc002860f193200161e782c1097e126c0b08cb30b6e0dac196865111d222540ad86450e3a0abc7198efb137e027c070810d026e001431083c113ad05864f0849b079e0b0405f8cb30ca2195432586450cee1b940bf88e91df639d4070889504fe05844eb83c108a213120b0c56108fa02447a585f5062a05820bfc4bf1ad2056c4a989bf02d6246a0bbccb3028f0abc0cf4073806a051c307808108c201ca0b5c1d31bf101ce24d82c1196e020404d86fd08d615e43ec886112a225344a083c100e505566fd81ee825f126c0974153993200d20a3c03509360204222825c827f126c12e40819df2173405286fd0afa07cc014855f0bd901f613b89d2806b034c4b6860f006901660898620806b034c4b680d312521f2403e812d05760a7c24d8035118611bc79d89710c960f3c6278185027e25d40a38973001611dc02c8645010225ba09fc0d312520aec79d864b189e042c09f880f12e504fe0698929057600d409f88c2806b034c01a8975028e25cc0a987cd12e1054e738807c806b034c01a806912e100d606982bb09360a7c03e8e7112e623f4119896b1e2600d411d8ce704d21a5c1f487ff074e1f9207fc3a50ebd034e03e80ff0936183c196809b1312262c0a98155057e034a0aac3d9088e060c31086510ca61a3431183a5085d054e085811302a625e20a3c2a3093628d207fc07d065a03fc15d82a3093609fc04d8155028e26744bf8113044a09a4480415583fa054c2e782c3021609342228a40828f0a8c24d8a35130209fc5af8269120503fe07f832d131103fe04d898b045e1b943258ddd01a708f44bc40c18ac2012a04dc27f014a026c37e80bb8afa07ca050c3c301fd026e2368e6280b70614005c05b001605ba03ec07d12da183c03e896d057621b424d82a30fc209544ba8cb712d501f605d807d0c1e21c203ec60f097e056c06989790936043465a82bf0ca2191404d88c71ed239d407089890b6e01f42e880a1028e261204dc4bf02b625e465a86530c46194415f810d0936034c6e489890136188406082e51315030677c80a50dfa00bc2be83c1043200a41788984817702ec43884bf02b621bc060809b0b6e05ac06b88788137111404d81950b9a029437e85610afa07cc2f640c1857612fc0e2815b10de09a442840bb841a02ec0aa81310576126c3f088cf002a115c22980c082ab083425f815b02a902ee25f820d1b9238a40ad81550176114c15d824912fd02ee24d82bb0fc23dac4c085cd1c2e029437e81c50afa09840f980ba82ab25e424d82bf1ed61f8422b845302a9056e65b82c88183232406088cc82ab262c4c280c11311051e1e08620826f0bbc7598f2b0d49048e14f849719cd005624d801481bb1c7423a806c81a721c40fa8986800b11142278457000a275a068c3c111c5031e048847d0ac23d2c0b183150be90316223844d13a902ee2f78d7d1ea102be38e8086814f236c22688d48143113c22b89928137026c22784531339026e43b844710f102361e48058810f11cc03640818dce065a03ec5b7192901ee15d8332807f00bc01f40798582061a028c3d51e3101362548f3b165a3824782404b87aa3d2a010c3cf0489001e0468155000d005e59b8dff0f05003e0898f151d2500060078977127e26bc023800f000201346764001801e24244bb89af057224fc0e9801715a6012c0268977121226940d8893f00020f3c2ca80210dfa15842ad89b7136206e40898be317be2c842fc81dd1eb22f945458bdd0bca033419283211465012e4bb8909134a06c400083cf057224fc0e9801703ce012c026c57903d5012e2ca80210ab6)))) (q (q (ReplayFast.packedGroup 6 0xf542b08ed51e3206b447a870b0d9a1c1204ec00b09320aec2268a41022624cc04682871275025600582a3006e0094001893912c205c407b8945011a257a003c0f91606001c68482f301520412003c0f908c60f740bc8d0902be057414680a90112001a01bc069006d020e07c83dd01f6342201bc003012a00dc76285a914c500de012809502a612f401b8dfd13920b844cb40659bd611440418724809303e42318b031a1201240548121020a0192041c6930105026624c819e812b01a40018095004a002c04c89b3011a272c17089988133000c04a8025053e02340a98171193225f204ac06905760094005809513de00cc4d94095804a126c04a8c99132d025614f8a34812729041c6810b1ad5023613e8094809b3634513404781220f542b0804b1a46035201bc2bb006716ac11d40258006002c7388025006624d44a88deb0e36192c659892a8067000c738802509363984147829b051610ac07880e1016602c400583cf003a008405b8033006e3cf448c40378b5637ac38d87210c9619fc0c282850d02066c10e4033935600d41608e25088e385c4d6402580063984147829b085603c405980b10576126c01280b70099009600e83bb195d007604e802501a9000e00e8033006e02340014037803a00cc24e83cf000611dc01b8061029e011c4a64003803a00cc00180b7001607a40498f2912a226241608cb303a6192c3138c610511024e4d58035028e3afa036c0351e3a2622019c01d0066007424d806d11c60524463406d803a002c00188b909360f3c46982a5016e231c1608cb31c4a1944222871d00da37ac473401d800602dc00e82a10576013675a818480630efc49c401d800602dc00582bb030a192c34a872d1e7222da004c2b70099000e0048031003a000c046c49d0016013c046846f031224aa046c9a9130e26ec1608cb303f208e43284003803a1274004803106fa01840a7803712a602340014037879e11dc030804f029e00dc02389851372017e160823e808f05241e08597131500de00580350292269a00ec0090062002c46988b9054a0074019c8e50932024a00ec3cf0936231c0a48cb311c603743284009806200cc01b8009008e0a8400e4047857600d4496804f009a25f201bc033006e12640c480d301be22d201bc8bb008e232a004c03701ea002201bc49d033d00ce018800b03d2018404c80370016053c0278033014e011c4ad805f1285029e09e8d47044900ce24e8149006500de01a849d001611dc0a48047006d026600580f308ee053c0278099014e126c05c40f39932232205cc44d0292233a053c49b0576131c1c686e504c6192c65988c4813300d405380bf15bd01be0858224806700d424e806e8007127426386e70c8a002c3d78935125603cc56382c10066389452080b900050236226894c80df03d404c4037811a24da018c06f024600c44a88989058200dc4f08cb3017e195433b891902d61f6409c89bc82930b0405f83c11e8900de005844d13aa15840488051009606b448c8d8d006d00c60188f2902ed00c6091844708a201bc00588d31172238c474856101220f5476a805106120c2c0d688af0336231c11981bb017e00c446e412380de052426386e50c9606340378149098e1b9c32286e50c96060c78e8122830705240c140938312231a037c09300de065c0d0819d125e04ee09d8cb28343002c0bb893a833f062401a417782ee00d20cbc06f032e0674023849d057603d402684c912fe0f0431d856113210136150804c833b0aec21c4197808e00d2037c00b00de065c45b88bb053a002437888a90c52295a0b8c26302e1065e023819700de23cc0ce80d309910676378862914de22aa0cbc06f0016235c00486f10c52083c01a406f801601bc45b829d032e1a5471a826f1151065e3258cb3116901be0378497032d01be0378197832e1a5410788cc832f192c65988cc80df0aec7a3800b189e32cc085806f098e08bc22888cf1192173425e80910ac2015c70b85ed1c4e049c14a822880df0aec0374183898e1b94325818280ff01fc4a88f1d126901fe253807f13b603ac4d44093888a024c0a484c7031f1b94373864b0c8a048c0c18f1d031b32cc4c441839966231a091ccb30069024e222812305760b7c04986e703061c746f588bc8127111404941838dce1bc438e8629041e37ac46641658586097a091c44505760b7c222800b11b2048c45b4133842226ea07dc47701f212cc67884130b663d5a030c47701220182026c1f904c6013207bca95045d034e1df88ca811f03ec0478164814709fc0c7400b80b6002c767820700b6002c07b82b101a60b0413f80050266074c0c68445089a111c7358e0708563d3c04f80a30122279a099c00b040e016c13f8005031a111422684471cd63d3c04889588017126c10380d30582016c13f800502660634226844700160cb447388ed1e1216a4785400b840e0014223844d01a6016c13f82af065a0b04096818318ae16a40058f0b13a9002e1078c6b001504ce10380d30582016c13f8005083a04b4196825d089a111c0cb8959117a0a8c785818302650636103825d01a5060e38d87250c960b3c0c1400b89360aec79d800b0f51060e0c1800b8c9606140c6800a832f2544223895283270a0c4a9418793ba111c4ed4171822608920b7c60f1129016e103805a8143) (ReplayFast.packedGroup 6 0x25e2008c49b11c626144a689b9055e0b040e98cb30ca2010430c80c503f20cb44d3400f8c1e0034007804f00220cb423b849b00660f542b0809101820dcc18181ad007e130459b8047009201644a789a90336245a024c41d1bba01240c940598ca219543228625094e054405f892a808f22e4469819b115d00fe2628031077e245a019c49b083a087c262844d00de238c1c4894c80231b94373864b0c8a3774099400f8c1e003400783d50ac2024423e80c106e618ec68c8da1002209fc0b6808f0601004620e8033144e111c0c388e7002226aa019c8af120e004448b400f893603140078ced043e15e426286e50dce192c35d864500fa32cc0a1898680231074103807f0c86192c6ee81931b8626f2007c21f013100363078033079e02c4032800f0066003401e849b002100f62b083cf016201dc1778473197203fc035811b1a390086438887d18422182008c41d097e12042b0805b1cc210ac14580e100420a042a4803f03460b0442b8195123100360078033079e12d4058841d097e00f46768dfd0b9e1dac049848d1bce11fc1ce8581005e37942f685a1001a00440dd8164807b00cc1e780b1008e00f4730403f806a25e42e38870807b0a34145828f00963b6401e8ca7007d011e20e84bf001e11fc2408033024a016c730842b051600640258c7d014e043c589400f80660f3c058841d1ce202cc6b48e6108560a34145828f01e2007405b80170096011c307849b001d012e2e58f06801f0314007401784fa33b42e78edc801f005c1e089851372245400789a6802f005c02089410093242c0cd89a280830afc02c40338c1e00cc025804900b621c443e88910082158405f8375011a221467685cf0ed615e42be8235054e1af47a08892811b02fc16081f91d2619447998860808300cc02588710092224444783c3083a02fc1ba83051b9e0ed444286bd0d8233b42e7876b0d1a1964186807908522184612856f068100ce307841d0082024405183d50182031c2b08033060631ec13e81ad0e0a245c47f890b077e0dd405f81130301010610f849b011a02647358040811b023467680c50af21314372864b0d7632cc4c381431309010610f8167083a0264259817908ee03e470a809d051602b4245849107c2182c3048549034a010c2bf857d0b7601042a38089007a157c3b98705026a0984483890b1ec6082c33e40998936031404c8e44815332ac3af40a7883a12fc23f8481110a223c089879e813b03ec70a40998c9637744dd82d71379005600a8085093606ac01a4087813e024a042c2a90936005422784c70dce1c742fe85a90dd21904103802d004233ac5a280e10426095a02fc8431082017c42340158006016c01683cf002a21f404280bf0069021615d82a30936000c02d802d030a3aac328844d088e1c7443f808711050056001802d079e00544308871054a126c07b8cb30292224c32880af111d00560168003079e0a7400a80b1093603dc0b88085012a33b404985790fb221da04acc9910dd024e6768dfd0b9e1dac2be8de7007a356c0174085805a000c42e885f10ce37f40a4848d027e218a00ac29d005a000c02d83cf056603dc0b88015088a020c033887702762132041c86f0276211a033c4b1058633b46fe876b0afa0804245803d025e019c20a406599da37f42c28de6805b000c016806510e2000c016806504da2242032c003028a00b40328003005a0aec02d808310ea220414e80f702e2227c44485cf19da1dac2be80ab04c202fc7a1408381320a740b88003010a33b42e7876b0afa09b40168049053a020c26480f70de221dc31481590155021601680030109019643c826d00c90216136886e81070efc43a40399e160244019840f007101be4e9844d13b901a62e6846d02821bf2007c1b103f2099415f800e80cb05140b040518252056a00ac60f002901362508278809704b4074404989360112002c207000900b6096820c804b0df40fa401f825a0b6a003c169003d000e003802d004a253c00589350006012c024895104b237aa025c007004a00b44a7800b126a0aa4001849912a603dc4a880f9011a34240c98ce90ca21c7475c8cea805b01a40164037812200ce2b08050806302442b0804b08fa0132016c00b000e00944d48003005a277407b89db01f234246748f3d122d00b60168233137500b602482bf135207e415281090e361a2c0e98986800f000c01b803300ca00c40168091000e047c03780fd128d01be048849900160f542b08ed51e320c2c18481ad010a1c1408388f6805b00c403284990066000c01b8025010600b44ac85ab0efa04ac4a1402d89320a8c1e184c90de218a471a826f005a23e2018c0650932002c1518037004a00c434440658066000c01b8025001624e424d80650122001c4af85ab0efa047c4a240658016009401b89390006020c4ab806512bd00ce1518003057600dc04a809d012611f403780a700662592037c09101f207ec0ae826100dd029e1518003006e025404e81710126024423e8499057602a413e816302160894520826f088e23e2049c003006e025404e84990126256c1e184c9005a1bc44b28629011a04544a44093800600dc04a809d09320a8c15d8171014e03e423b808d012611344a140a7814e0f0c15184990d1102a607b8946814f03dc4ac409d801624f404e89370122)) (q (ReplayFast.packedGroup 6 0x9c4eb80410976119c2e686fd001e05042438070801f0034020812900ca2754007802b0196223a013c00d008204a403282bf004d00fe16a8f00804f1074007802b0952003402083d71bd2223c04a8f67008a03844d380b113a9003e6f98041001b00346e5800d0252316403284bb07ae37a46f9802b0546003c0138873015e218a013c26b001201ec4f5400f8976119c013800e8037119c040400f8b9a053421e400d8002003411e8064801b003c000800d0136013a006c2a31bba192c34a800d0116006a007c2a3007e003c032826b001a04340558078801f00fc65b8051009e003c03d40b1895611c40138e728057238c01580b102520192058c2a3005637a442584bb016223bc6e384670b9a121c0a68126816309ac03d40af9966189c05f82270fb202f4032c065137202c444380b3138a3d6c32886451be237cc05788de8167387c03240b19bd20192057c4ab1cea270a056c2a3055a00e2055c64b0d2a1cea007c03f001e09c4020409593ae025447140a78b6e0b32013c4871af1008e05380270eba008a054c2bb05463b32053c027014e0cc418c8a58814f293c1928c0e813b0aec16080128133055403c4075895612ec10d85cd1bae01d425c83d31a7902560878f68812708c404f8f16811f04940418b1503862c2a046c2a31bc1022603382690039021e6598012810b17142d88ea103fe17bc14580d0808b043c064400380060112041c0030ad101fe001885a80fb000c74b4077800621aa037c003126101b6001887a80d7000c4f940698006260a033c0031399019600189c680c3000c4e0405f8006229202dc003139d016600189e280af000c4cf4055800625a2027c00313d9013600189f08093000c4f240478006225a021c00313bd010600189d8807f000c44e403d8006252a01cc00312a900d600189048067000c47d403180062472016c00311d500ae00188f0804b000c4924021800622ca00ec0031241006e001891e8033000c4cd401580062342009c0031319003e00189b0801b000c4ca400b833205ca004c2a11a5e3c0a000c003000100160018983048e252a001c0050016002401a817f000a0054001800910fa26b424d800d08a608844d5400d858200140be4009801a00240028131000a002402a8013001a09c40078017196e088447088cd05c222f200bc8cf048e22fa006c009025a003465b86fd0442005a007c00505a1002600c8005000602141038013004a32dc37e800f010615f479480090322219a00cc0050006003443886fd02062182009c005005a0074042801904e2006c009803d0576071422b8993048e256a00dc005003200740168085096a02c401085cd00350066002802d010a000c00e80190026009200cc01d000a000c0168085040e0f3c25a80b1057600942e68cb71c2e025414582631ace38c40e28019190215b41734025993221e200dc27109360a7400282bb1c6a089400d81c50d36042c2b684450d26389c07684c88043126c138829d000a0aec067838d0d2a114c3258cb313390076002802d001a0074009c5cd097a059c1ee8a0f08c210ec1bb837900ea004c01585430c1a359a00ec00d000a000c65b86fd002f15e4012400d800a000c042801d1129001e05f805c800b00340028017000e008465b86fd0af215f40c8860f004b00943ec887112f209044c4402590c2250412089508043001c006816f0c1e007601289dd12a600744748e2f003f190c32580d8803b0f3c4c580b105820364328871d1e6607e44df8dfd0126379c4f0856d01b5001e0068005000e005e00b860f0dfa15e401a82c1017e32cc32a867719be24d200bc60f1359001e30780070552003400b8cb70dfa385c2bc857d056a064400e88c712f22624036892b03f203ac2d586430c8e1934345867f0e4e08740ec80da803b32cc32886450fb222e478e8950802f23a44c582c112a6036432886451e663c740fc89e1009e26fa003c60f001a001c05883cf085602cc73080f1051a0a2c1478e17003a007c00b89be800f0034002803108da12f42e680a50dfa385c01081270afa0a2c77a843d000e05ec6c683e313a2010c01480890616157c10f870511fe062c48b4031801a262c4ee8031003e26fa018c24319d9008670b828b097a046408e804302f605d4243814b007201a200fc98b12a6246c154819b03a60af40fc82651c0617e431b401185820b72007c05f10890036007800d0c1e016c25f849b003e0f3c0f480330022113c0878021006200d41608f69196602fc08080e10ca2269c38e847300ee04dc0618aba8063043c7b380310886039415a897904c2012c67685cf0afa02aa010c10f004200d44d582c1019100866e684430c8e2624364804c802321f44388011058232cc32886450042075404388848067016c159849b1092231c46988b9089e0b0465981010ca2238c3638f33009a07e4473803311b9007e00f884910e2016c43e88910582045c4304011883a12040088892806711cc03340318222093a008c3d901c5003e307800f001a126c0088561012211f403080c100ae18ec1818d191ae200fc01884c1031e00ca01fc90b1232044c0548ddc80671314223870512310046008804f19da03142bc849b031e13141e089850fb22532008c011078226144a689b9196602fc32a867700ba2452008c49b0022113408084c50d96) (q (ReplayFast.packedGroup 5 0x9fc322800b03b630a2007c0051932003c00d8048801f020400683d90062018401c84a102260042005c7b505963c242b686970b52024c005400d8036000411e800500020034030805900920cb406b400d813a02b4007832d0106049458e4005800202b4040801b000a0cb404e800d00b2003e02b805b004a022c035400d800a006c04080ad0042009c01b8023006615bc007800d0b222da2006c0810046006c0138005006e02b4019800f001a2d8a011c0270002001413f80850045009e0148001015a020400d8005004209fc042832d1ae200ec1e78041005e3b6401384e90aea16d40b681b90b2a08c40ab85790e7e1f6401a403b80020014196827f007500a600080ad0102006c0028021065a09fc01e80290077019417c40299ae20004002827f010a0cb404083cf008200bc76c802709d216d40b681b90462055c04b8031048e00d2013c27f010a00a401d804b0bea0a44145847d004d00be1498ea9009616d401780290afa1652020c27f0ac2157c05080ef05fd00f6000800504fe021401e8023879e008c2c48073014206bc0224023879e001401b801b008216541cf8d0f019a008a020c3cf000202b4040801b000a0084250827f010a15b42c2802f0b9618142f78485091a16a41ce809f019a39440f1804f1442074c01a403d800a00dc00080ad0102006c13f8033001e2d62019c09d003a010c033801901160132010c09d006600e4037803d01160152002c01b010202b403f8021000a00e402a807b00ed0086040807f003602b403e802100f2017a010c0810036049404180011b9216dc58c8b110bf22c5c2c78b15004215cc2ba803b014e01c403a8a0919fa2c3a010c12501062c5403f8e23004206e40208b0b04960724504407d8102006c092808300fe02b400083cf0b22000c03c85b716022c6203cc05900f601aa002c079015a020403e807f000901e604084a1003600c403080130092011c1ec8111002301e405f80110ca219543468677075e0172045c1131d8e022a043c275048d020611e8000800f19cc003402180660084018801d0e6600d2006c3bd001901d6191800c80e30cf4006401b9c3e000400d807104c209fc13d86fd0af202b403a804700c200c40098039021a026203ac09d000b0b1434a864b000a32cc65a806c80e3385c14582910dfa3be42e680710bde029405d40718a76145c0d94065812200040518561006e03046c68097006600d400e8215004101466698086809f152c2a08022808b0a4c3054041811e2c22015c3050019009e6b8822c80470db4011800c801f0b8c006400b8cde1914005400d801a010401389d7001e117403a400f801a) (ReplayFast.packedGroup 4 0x11b9600046f9800f0006001400d8009116209d400340098002003c00d80050576000c00680090252002a007c003000a006c4a989e111d2007c1e54007801e006c00280070005003e00d8005000600364b28923010e2672005c27504d62442003c2bb0012005a002c0030016003400380011be604a4002400d8006002c151807a800f000c00582a100f6002c001826b04ea00040068f03000e04a4487400d864e190a005c0011ba6001c00180010016003c4a8800d1255003e25d800f1312246463980bf0fb219542bc867709f601744de400f801e0034463400f821e0aac01f83cb0b76190c6d8864b00c5003663986530c46111408783d9085e11e4015400b9be60002003cdcb0001000e000800708f6000a003cdd30001001613a826b1159000e0008d2100050006000823d001e003400580050022010c03080311962001c38d40118022088c0444011855a074c16080b5199200740338695036219cc700400d801e002c0068005006a004c15d801900d21284134856f0119003e00d803905460082005c00100a60034007800b0072011c01680e7094201447a9400f801a0014000800b193200d4009806d04ea003c0298014801f3a64781400b815a0f3c0068005000235a40078015002601bc25082bb01521ed416580e10d2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21022 : (runProg 6 (evenMask 217) (s21022,get4 s21022 0) p21022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h62 h63 h72 h80 h88 h103 h120 h124 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u79 := (R u15 Z724 15)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s21022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4515 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1292 93),Z6737,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,Z7688,Z2170,Z2170⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R Z164 u8 8),Z4982,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R Z6941 u16 16) u80 80),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,(R u45 Z2299 45),Z3572⟩,⟨⟨Z503,(R (R Z5333 u84 84) u87 87),Z503,Z503⟩,⟨Z1763,Z7216,Z1763,Z1763⟩,(R u113 Z2521 113),Z3823⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R Z5526 u87 87),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1937,(R (R Z7462 u16 16) u80 80),Z1937,Z1937⟩,(R u120 Z2867 120),Z4167⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4572,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1345,Z6793,Z1345,Z1345⟩,⟨Z2198,Z7770,Z2198,Z2198⟩,Z3328⟩,⟨⟨Z266,Z5023,Z266,Z266⟩,⟨(R u29 Z1503 29),Z7009,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u62 (R u45 Z2335 45) 62),Z3632⟩,⟨⟨(R Z559 u79 79),(R Z5385 u84 84),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1823,Z7321,Z1823,Z1823⟩,(R u113 Z2555 113),Z3876⟩,⟨⟨Z907,(R Z5572 u87 87),Z907,Z907⟩,⟨Z1974,(R (R (R Z7482 u16 16) u80 80) u128 128),Z1974,Z1974⟩,(R u113 Z2928 113),(R Z4291 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4906 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1370,Z6833,Z1370,Z1370⟩,⟨Z2240,(R Z7814 u128 128),Z2240,Z2240⟩,Z3434⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R Z5097 u86 86),(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z7080 u16 16) u80 80),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,Z2452,Z3688⟩,⟨⟨Z585,(R (R Z5443 u86 86) u96 96),Z585,Z585⟩,⟨Z1845,(R (R Z7408 u16 16) u80 80),Z1845,Z1845⟩,(R u113 Z2605 113),(R Z4079 u96 96)⟩,⟨⟨Z992,(R Z5658 u96 96),Z992,Z992⟩,⟨(R u39 Z2035 39),(R Z7521 u128 128),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R Z3023 u60 60),(R Z4343 u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4955 u86 86) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1413,(R Z6862 u128 128),Z1413,Z1413⟩,(R u124 Z2271 124),Z3493⟩,⟨⟨Z459,Z5131,Z459,Z459⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7166 u128 128),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2496 49),Z3741⟩,⟨⟨Z615,(R Z5475 u86 86),Z615,Z615⟩,⟨Z1861,(R (R Z7444 u16 16) u80 80),Z1861,Z1861⟩,(R u124 (R u120 Z2671 120) 124),Z4139⟩,⟨⟨(R Z1117 u24 24),(R Z5732 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2116 109),Z7582,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3087 124),(R Z4428 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4527 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1309,(R (R Z6764 u16 16) u80 80),Z1309,Z1309⟩,⟨Z2178,Z7718,Z2178,Z2178⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u72 Z172 72),Z4993,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6954,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u109 Z2315 109),Z3582⟩,⟨⟨Z509,(R Z5347 u84 84),Z509,Z509⟩,⟨Z1799,(R (R Z7293 u16 16) u80 80),Z1799,Z1799⟩,(R u49 Z2526 49),Z3848⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5535 u87 87) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1948,(R (R (R Z7467 u16 16) u80 80) u128 128),Z1948,Z1948⟩,(R u120 (R u88 Z2873 88) 120),Z4172⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4599,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1353,Z6800,Z1353,Z1353⟩,⟨Z2205,Z7776,Z2205,Z2205⟩,Z3339⟩,⟨⟨(R u72 Z275 72),(R (R Z5073 u84 84) u86 86),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z7022,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u62 (R u45 Z2339 45) 62),Z3639⟩,⟨⟨(R Z563 u79 79),(R (R Z5418 u86 86) u87 87),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1827,Z7363,Z1827,Z1827⟩,Z2575,Z3881⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5599 u96 96),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u39 Z1983 39),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2946,(R (R Z4314 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4910 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1384,Z6839,Z1384,Z1384⟩,⟨Z2244,(R Z7831 u128 128),Z2244,Z2244⟩,Z3455⟩,⟨⟨(R u72 Z386 72),(R Z5105 u87 87),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1629 u16 16),Z7089,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R (R Z2459 u16 16) u47 47),Z3710⟩,⟨⟨Z593,(R Z5448 u86 86),Z593,Z593⟩,⟨Z1849,(R (R Z7413 u16 16) u80 80),Z1849,Z1849⟩,(R u113 Z2616 113),Z4088⟩,⟨⟨Z999,Z5673,Z999,Z999⟩,⟨(R u72 Z2069 72),Z7526,(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u124 Z3029 124),(R Z4369 u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4960 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1418,Z6869,Z1418,Z1418⟩,Z2275,Z3500⟩,⟨⟨Z475,(R Z5142 u96 96),Z475,Z475⟩,⟨Z1734,(R (R Z7188 u16 16) u80 80),Z1734,Z1734⟩,(R u113 Z2506 113),Z3760⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5494 u86 86),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1865,(R (R Z7448 u16 16) u80 80),Z1865,Z1865⟩,(R u113 Z2720 113),(R Z4147 u96 96)⟩,⟨⟨Z1166,Z5755,Z1166,Z1166⟩,⟨Z2139,Z7589,Z2139,Z2139⟩,(R u124 Z3094 124),Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4535 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1321,(R (R Z6782 u16 16) u80 80),Z1321,Z1321⟩,⟨Z2183,(R Z7740 u128 128),Z2183,Z2183⟩,Z3317⟩,⟨⟨(R u72 Z185 72),(R Z5003 u96 96),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u93 Z1489 93),Z6963,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2322 109),Z3595⟩,⟨⟨Z522,(R Z5357 u84 84),Z522,Z522⟩,⟨(R Z1814 u103 103),(R (R Z7299 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u49 Z2530 49),Z3856⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5544 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1957,(R (R Z7474 u16 16) u80 80),Z1957,Z1957⟩,(R u120 (R u88 Z2882 88) 120),(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4604,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1357,Z6810,Z1357,Z1357⟩,⟨(R Z2212 u47 47),(R Z7790 u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3359⟩,⟨⟨(R u72 Z288 72),(R Z5082 u84 84),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1532 93),Z7063,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2360 109),Z3647⟩,⟨⟨Z568,(R (R Z5426 u86 86) u87 87),Z568,Z568⟩,⟨Z1831,(R (R Z7400 u16 16) u80 80),Z1831,Z1831⟩,(R u49 Z2579 49),Z4052⟩,⟨⟨Z941,Z5612,Z941,Z941⟩,⟨(R u39 Z1996 39),Z7495,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z2976 124),(R (R Z4326 u86 86) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z4938 u84 84) u87 87),Z88,Z88⟩,⟨Z1394,Z6843,Z1394,Z1394⟩,Z2253,Z3462⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z5110 u87 87),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1659,Z7120,Z1659,Z1659⟩,(R Z2483 u80 80),Z3719⟩,⟨⟨Z600,(R (R Z5457 u86 86) u96 96),Z600,Z600⟩,⟨Z1853,(R (R Z7418 u16 16) u80 80),Z1853,Z1853⟩,(R (R Z2650 u56 56) u60 60),Z4103⟩,⟨⟨Z1009,Z5693,Z1009,Z1009⟩,⟨(R u120 Z2073 120),(R Z7538 u128 128),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u124 Z3034 124),(R Z4386 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4968 u87 87) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1425,(R (R Z6886 u16 16) u80 80),Z1425,Z1425⟩,(R u124 Z2280 124),Z3531⟩,⟨⟨Z486,Z5152,Z486,Z486⟩,⟨Z1750,(R (R Z7195 u16 16) u80 80),Z1750,Z1750⟩,(R u113 Z2511 113),Z3764⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z5512 u87 87),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1869,(R (R Z7453 u16 16) u80 80),Z1869,Z1869⟩,(R Z2757 u56 56),Z4152⟩,⟨⟨(R Z1171 u24 24),Z5802,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2152,Z7607,Z2152,Z2152⟩,(R (R u124 Z3101 124) u128 128),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1329,(R (R Z6787 u16 16) u80 80),Z1329,Z1329⟩,⟨Z2187,Z7748,Z2187,Z2187⟩,Z3323⟩,⟨⟨(R u65 Z221 65),Z5012,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6996,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u45 Z2331 45),Z3616⟩,⟨⟨Z542,(R (R Z5366 u84 84) u96 96),Z542,Z542⟩,⟨Z1819,(R (R Z7304 u16 16) u80 80),Z1819,Z1819⟩,(R u113 Z2551 113),Z3868⟩,⟨⟨Z883,(R Z5553 u87 87),Z883,Z883⟩,⟨Z1968,(R (R (R Z7478 u16 16) u80 80) u128 128),Z1968,Z1968⟩,(R u49 Z2895 49),(R Z4275 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4656,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1362,(R Z6817 u128 128),Z1362,Z1362⟩,⟨Z2235,Z7798,Z2235,Z2235⟩,Z3417⟩,⟨⟨(R u15 Z314 15),(R (R Z5091 u86 86) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u29 Z1555 29),(R (R Z7074 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2409 109),Z3675⟩,⟨⟨Z575,(R Z5434 u86 86),Z575,Z575⟩,⟨Z1835,(R (R Z7404 u16 16) u80 80),Z1835,Z1835⟩,(R u49 Z2591 49),Z4073⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z5653 u96 96),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R (R u39 Z2003 39) u47 47),Z7515,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,(R Z2997 u126 126),(R Z4332 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4942 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1409,Z6850,Z1409,Z1409⟩,(R Z2266 u60 60),Z3467⟩,⟨⟨(R Z429 u13 13),Z5120,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7144 u128 128),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2487 u80 80) u128 128),Z3735⟩,⟨⟨Z607,(R Z5466 u86 86),Z607,Z607⟩,⟨Z1857,(R (R Z7434 u16 16) u80 80),Z1857,Z1857⟩,(R (R Z2654 u56 56) u60 60),(R Z4128 u84 84)⟩,⟨⟨Z1102,(R Z5712 u96 96),Z1102,Z1102⟩,⟨(R u45 Z2084 45),(R Z7556 u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 Z3044 127),(R Z4404 u87 87)⟩⟩,⟨⟨⟨Z139,(R Z4973 u87 87),Z139,Z139⟩,⟨Z1442,(R (R Z6933 u16 16) u80 80),Z1442,Z1442⟩,(R u124 Z2285 124),Z3542⟩,⟨⟨Z498,(R (R Z5320 u84 84) u86 86),Z498,Z498⟩,⟨Z1759,(R (R Z7200 u16 16) u80 80),Z1759,Z1759⟩,(R u113 Z2517 113),Z3794⟩,⟨⟨(R Z720 u80 80),(R (R Z5521 u87 87) u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u109 Z1906 109),(R (R Z7458 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2787,Z4162⟩,⟨⟨(R u29 Z1255 29),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,Z7618,Z2159,Z2159⟩,(R u62 Z3169 62),Z4486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4516 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1293 93),Z6741,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2172,Z7699,Z2172,Z2172⟩,(R u127 Z3256 127)⟩,⟨⟨Z165,Z4984,Z165,Z165⟩,⟨(R u29 Z1468 29),(R (R Z6942 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3574⟩,⟨⟨Z504,(R (R Z5334 u84 84) u87 87),Z504,Z504⟩,⟨Z1765,Z7242,Z1765,Z1765⟩,(R u49 Z2523 49),Z3830⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R Z5527 u87 87),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1940,(R (R Z7463 u16 16) u80 80),Z1940,Z1940⟩,(R u120 Z2869 120),Z4168⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4594,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1347,Z6795,Z1347,Z1347⟩,⟨Z2199,Z7773,Z2199,Z2199⟩,Z3333⟩,⟨⟨Z267,Z5024,Z267,Z267⟩,⟨(R u62 (R u29 Z1504 29) 62),Z7010,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u45 Z2336 45),Z3633⟩,⟨⟨(R Z560 u79 79),(R Z5397 u84 84),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1824,Z7347,Z1824,Z1824⟩,(R u113 Z2556 113),Z3877⟩,⟨⟨Z908,(R Z5587 u96 96),Z908,Z908⟩,⟨Z1976,(R (R Z7484 u16 16) u80 80),Z1976,Z1976⟩,(R u113 Z2933 113),(R Z4293 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4907 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1374,Z6834,Z1374,Z1374⟩,⟨Z2241,(R Z7816 u128 128),Z2241,Z2241⟩,Z3451⟩,⟨⟨(R u72 Z380 72),(R Z5102 u87 87),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R Z2456 u47 47),Z3691⟩,⟨⟨(R Z586 u16 16),(R Z5444 u86 86),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1846,(R (R Z7409 u16 16) u80 80),Z1846,Z1846⟩,(R u113 Z2613 113),(R Z4080 u96 96)⟩,⟨⟨Z993,Z5665,Z993,Z993⟩,⟨Z2041,Z7522,Z2041,Z2041⟩,(R Z3025 u63 63),(R Z4350 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4956 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1414,Z6863,Z1414,Z1414⟩,Z2272,Z3495⟩,⟨⟨Z466,(R Z5138 u96 96),Z466,Z466⟩,⟨Z1723,(R Z7169 u128 128),Z1723,Z1723⟩,(R u49 Z2497 49),Z3756⟩,⟨⟨(R Z616 u80 80),(R Z5476 u86 86),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1862,(R (R Z7445 u16 16) u80 80),Z1862,Z1862⟩,(R u49 Z2682 49),Z4142⟩,⟨⟨(R Z1119 u24 24),(R Z5733 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2121 109),Z7583,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3088 124),Z4431⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4528 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1316,(R Z6778 u128 128),Z1316,Z1316⟩,⟨Z2179,Z7733,Z2179,Z2179⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z176,Z4995,Z176,Z176⟩,⟨(R u93 Z1484 93),Z6960,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2318 109),Z3589⟩,⟨⟨Z512,(R (R Z5352 u84 84) u96 96),Z512,Z512⟩,⟨Z1800,(R (R Z7294 u16 16) u80 80),Z1800,Z1800⟩,(R u49 Z2527 49),Z3850⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5536 u87 87) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1949,(R (R Z7468 u16 16) u80 80),Z1949,Z1949⟩,(R u120 (R u88 Z2876 88) 120),(R (R Z4254 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4600,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1354,Z6801,Z1354,Z1354⟩,⟨Z2209,Z7777,Z2209,Z2209⟩,Z3351⟩,⟨⟨Z282,(R (R Z5074 u84 84) u87 87),Z282,Z282⟩,⟨(R u29 Z1508 29),(R Z7033 u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2356 109),Z3641⟩,⟨⟨(R Z564 u79 79),(R (R (R Z5420 u86 86) u87 87) u96 96),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1828,(R Z7376 u128 128),Z1828,Z1828⟩,(R u49 Z2576 49),Z4049⟩,⟨⟨(R Z933 u84 84),(R Z5601 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u39 Z1984 39),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u62 Z2965 62),(R Z4318 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4911,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1385,Z6840,Z1385,Z1385⟩,⟨Z2246,(R Z7852 u128 128),Z2246,Z2246⟩,Z3456⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z5106 u87 87),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R (R Z1630 u16 16) u24 24),Z7090,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,Z2466,Z3715⟩,⟨⟨Z594,(R Z5449 u86 86),Z594,Z594⟩,⟨Z1850,(R (R Z7415 u16 16) u80 80),Z1850,Z1850⟩,(R u113 Z2617 113),Z4094⟩,⟨⟨Z1003,Z5674,Z1003,Z1003⟩,⟨(R u120 Z2070 120),Z7532,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u127 (R u124 Z3030 124) 127),(R (R Z4379 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4961 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1419,(R Z6873 u128 128),Z1419,Z1419⟩,(R u124 Z2276 124),Z3505⟩,⟨⟨Z478,(R Z5143 u96 96),Z478,Z478⟩,⟨Z1735,(R (R Z7192 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2507 113),Z3761⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5509 u87 87),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1866,(R (R Z7450 u16 16) u80 80),Z1866,Z1866⟩,(R Z2731 u125 125),(R Z4148 u96 96)⟩,⟨⟨Z1167,Z5768,Z1167,Z1167⟩,⟨Z2144,Z7592,Z2144,Z2144⟩,(R u124 Z3098 124),Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4536 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1322,(R (R Z6783 u16 16) u80 80),Z1322,Z1322⟩,⟨Z2184,Z7741,Z2184,Z2184⟩,Z3318⟩,⟨⟨(R Z191 u84 84),(R Z5005 u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1490 93),Z6966,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R u109 Z2328 109) u125 125),Z3613⟩,⟨⟨(R u15 Z531 15),(R Z5358 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1815,(R (R Z7300 u16 16) u80 80),Z1815,Z1815⟩,(R u49 Z2531 49),Z3857⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5545 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1961,(R (R Z7475 u16 16) u80 80),Z1961,Z1961⟩,(R u120 (R u88 Z2885 88) 120),(R (R Z4270 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1358,Z6811,Z1358,Z1358⟩,⟨Z2217,(R Z7793 u128 128),Z2217,Z2217⟩,Z3372⟩,⟨⟨Z291,(R Z5083 u84 84),Z291,Z291⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R Z7068 u16 16) u80 80),(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,(R u109 Z2362 109),Z3649⟩,⟨⟨Z569,(R Z5431 u86 86),Z569,Z569⟩,⟨Z1832,(R (R Z7401 u16 16) u80 80),Z1832,Z1832⟩,(R u49 Z2586 49),(R Z4062 u86 86)⟩,⟨⟨Z959,Z5619,Z959,Z959⟩,⟨(R (R u39 Z1998 39) u47 47),Z7496,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u124 Z2986 124),(R (R Z4327 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4939 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1395,(R Z6847 u128 128),Z1395,Z1395⟩,Z2255,Z3463⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z5116 u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7122,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2484 u80 80) u128 128),Z3726⟩,⟨⟨Z601,(R (R Z5458 u86 86) u96 96),Z601,Z601⟩,⟨Z1854,(R (R Z7419 u16 16) u80 80),Z1854,Z1854⟩,(R Z2651 u56 56),Z4104⟩,⟨⟨(R u29 Z1044 29),(R Z5708 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u72 Z2074 72),Z7546,(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u124 Z3035 124),(R Z4395 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4969 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1427,(R Z6900 u128 128),Z1427,Z1427⟩,(R u124 Z2282 124),Z3536⟩,⟨⟨Z492,Z5158,Z492,Z492⟩,⟨Z1753,(R (R Z7196 u16 16) u80 80),Z1753,Z1753⟩,(R u113 Z2513 113),Z3765⟩,⟨⟨(R Z696 u13 13),(R Z5514 u87 87),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1870,(R (R Z7454 u16 16) u80 80),Z1870,Z1870⟩,(R u120 Z2763 120),Z4154⟩,⟨⟨(R Z1172 u24 24),Z5838,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2156,(R Z7611 u128 128),Z2156,Z2156⟩,(R u124 Z3102 124),(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1330,(R (R Z6790 u16 16) u80 80),Z1330,Z1330⟩,⟨Z2188,Z7750,Z2188,Z2188⟩,Z3324⟩,⟨⟨(R u65 Z226 65),Z5014,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1500,Z7003,Z1500,Z1500⟩,(R u62 (R u45 Z2332 45) 62),Z3618⟩,⟨⟨Z546,(R (R Z5367 u84 84) u96 96),Z546,Z546⟩,⟨Z1820,(R (R Z7305 u16 16) u80 80),Z1820,Z1820⟩,(R u113 Z2552 113),Z3873⟩,⟨⟨Z894,(R Z5554 u87 87),Z894,Z894⟩,⟨Z1971,(R (R Z7479 u16 16) u80 80),Z1971,Z1971⟩,(R u49 Z2902 49),(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4674,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1365,Z6829,Z1365,Z1365⟩,⟨Z2236,Z7799,Z2236,Z2236⟩,Z3418⟩,⟨⟨(R u39 Z316 39),(R Z5093 u86 86),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z7075 u16 16) u80 80),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u127 (R u109 Z2411 109) 127),Z3680⟩,⟨⟨Z579,(R Z5436 u86 86),Z579,Z579⟩,⟨Z1836,(R (R Z7405 u16 16) u80 80),Z1836,Z1836⟩,(R u113 Z2602 113),Z4074⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5654 u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2030,Z7516,Z2030,Z2030⟩,Z2999,(R Z4334 u86 86)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4947 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1410,(R Z6855 u128 128),Z1410,Z1410⟩,(R Z2268 u60 60),Z3488⟩,⟨⟨(R u65 Z434 65),Z5121,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7145,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2490 49),Z3737⟩,⟨⟨Z611,(R Z5467 u86 86),Z611,Z611⟩,⟨Z1858,(R (R Z7438 u16 16) u80 80),Z1858,Z1858⟩,(R u124 (R u120 Z2659 120) 124),(R Z4130 u86 86)⟩,⟨⟨Z1105,(R Z5718 u96 96),Z1105,Z1105⟩,⟨(R u45 Z2090 45),(R Z7563 u128 128),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u124 Z3080 124),Z4422⟩⟩,⟨⟨⟨Z141,(R Z4974 u87 87),Z141,Z141⟩,⟨(R u124 Z1443 124),(R (R Z6935 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u124 Z2287 124),Z3563⟩,⟨⟨Z499,(R (R Z5322 u84 84) u86 86),Z499,Z499⟩,⟨Z1760,(R (R (R Z7201 u16 16) u80 80) u128 128),Z1760,Z1760⟩,(R u113 Z2518 113),Z3799⟩,⟨⟨(R Z721 u80 80),(R Z5522 u87 87),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1920 u103 103),(R (R Z7459 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u39 Z2806 39),Z4163⟩,⟨⟨(R u29 Z1266 29),Z6720,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2161,(R Z7622 u128 128),Z2161,Z2161⟩,(R u62 Z3172 62),Z4487⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4519 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1304,Z6742,Z1304,Z1304⟩,⟨Z2176,Z7702,Z2176,Z2176⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R Z166 u8 8),(R Z4991 u96 96),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u29 Z1473 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2313 109),Z3575⟩,⟨⟨Z506,(R (R Z5335 u84 84) u87 87),Z506,Z506⟩,⟨(R u39 Z1770 39),Z7265,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2524 49),Z3843⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R Z5532 u87 87) u96 96),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1943,(R (R Z7464 u16 16) u80 80),Z1943,Z1943⟩,(R u120 (R u88 Z2870 88) 120),Z4170⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4595,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1348,Z6797,Z1348,Z1348⟩,⟨Z2203,Z7774,Z2203,Z2203⟩,Z3335⟩,⟨⟨(R Z269 u8 8),Z5037,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1505 29),Z7011,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u62 (R u45 Z2337 45) 62),Z3635⟩,⟨⟨(R Z561 u79 79),(R Z5398 u84 84),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1825,Z7349,Z1825,Z1825⟩,(R u113 Z2557 113),Z3878⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z5593,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u39 Z1978 39),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u113 Z2934 113),(R Z4294 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4908,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1381,Z6836,Z1381,Z1381⟩,⟨Z2242,Z7823,Z2242,Z2242⟩,Z3452⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z5103 u87 87),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R (R Z1627 u16 16) u24 24),Z7082,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R (R Z2457 u16 16) u47 47),Z3707⟩,⟨⟨(R Z588 u16 16),(R Z5445 u86 86),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1847,(R (R (R Z7410 u16 16) u80 80) u128 128),Z1847,Z1847⟩,(R u113 Z2614 113),Z4084⟩,⟨⟨Z997,Z5666,Z997,Z997⟩,⟨(R (R Z2056 u8 8) u56 56),Z7524,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R u127 (R u124 Z3026 124) 127),(R Z4351 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4957 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1415,Z6865,Z1415,Z1415⟩,Z2273,Z3496⟩,⟨⟨Z471,(R Z5139 u96 96),Z471,Z471⟩,⟨Z1729,(R (R Z7173 u16 16) u80 80),Z1729,Z1729⟩,(R u49 Z2502 49),Z3758⟩,⟨⟨(R Z617 u80 80),(R Z5488 u86 86),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1863,(R (R Z7446 u16 16) u80 80),Z1863,Z1863⟩,(R u113 Z2713 113),Z4143⟩,⟨⟨Z1120,(R Z5738 u96 96),Z1120,Z1120⟩,⟨(R u109 Z2122 109),Z7585,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3092 124),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4531 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1317,(R (R Z6779 u16 16) u80 80),Z1317,Z1317⟩,⟨Z2181,Z7734,Z2181,Z2181⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u72 Z178 72),Z4997,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u93 Z1485 93),Z6961,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2319 109),Z3591⟩,⟨⟨(R u15 Z518 15),(R Z5353 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1812 u103 103),(R (R Z7297 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u49 Z2528 49),Z3852⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5537 u87 87) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1950,(R (R Z7472 u16 16) u80 80),Z1950,Z1950⟩,(R u120 Z2878 120),(R (R Z4256 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4602,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1355,(R Z6805 u128 128),Z1355,Z1355⟩,⟨(R Z2210 u47 47),(R Z7781 u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3352⟩,⟨⟨(R u72 Z284 72),(R Z5076 u84 84),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z7057,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u109 Z2357 109),Z3642⟩,⟨⟨Z565,(R (R Z5422 u86 86) u87 87),Z565,Z565⟩,⟨Z1829,(R Z7382 u128 128),Z1829,Z1829⟩,(R u49 Z2577 49),Z4050⟩,⟨⟨(R Z934 u86 86),(R Z5602 u96 96),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u39 Z1987 39),Z7490,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z2970 u60 60),(R Z4319 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4914,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1388,Z6841,Z1388,Z1388⟩,Z2247,Z3458⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z5108 u87 87),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z7094 u128 128),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,Z2472,Z3716⟩,⟨⟨Z595,(R (R Z5454 u86 86) u96 96),Z595,Z595⟩,⟨Z1851,(R (R Z7416 u16 16) u80 80),Z1851,Z1851⟩,Z2628,Z4095⟩,⟨⟨Z1004,Z5675,Z1004,Z1004⟩,⟨(R u72 Z2071 72),Z7533,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u127 (R u124 Z3031 124) 127),(R (R Z4380 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4966 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1421,(R Z6880 u128 128),Z1421,Z1421⟩,(R u124 Z2278 124),Z3527⟩,⟨⟨Z481,Z5150,Z481,Z481⟩,⟨Z1736,(R (R Z7193 u16 16) u80 80),Z1736,Z1736⟩,(R u113 Z2509 113),Z3762⟩,⟨⟨Z671,(R (R Z5510 u87 87) u96 96),Z671,Z671⟩,⟨Z1867,(R (R Z7451 u16 16) u80 80),Z1867,Z1867⟩,Z2734,Z4150⟩,⟨⟨(R Z1169 u24 24),Z5774,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2150,Z7600,Z2150,Z2150⟩,(R (R u124 Z3099 124) u128 128),Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4555,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1323,(R (R Z6784 u16 16) u80 80),Z1323,Z1323⟩,⟨Z2185,Z7742,Z2185,Z2185⟩,Z3319⟩,⟨⟨Z194,(R Z5006 u96 96),Z194,Z194⟩,⟨(R u93 Z1491 93),Z6994,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2329,Z3614⟩,⟨⟨Z536,(R (R Z5363 u84 84) u96 96),Z536,Z536⟩,⟨(R Z1817 u103 103),(R (R Z7301 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u49 Z2532 49),Z3861⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5546 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1962,(R (R Z7476 u16 16) u80 80),Z1962,Z1962⟩,(R (R u120 Z2887 120) u128 128),(R (R Z4272 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4652,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1359,Z6812,Z1359,Z1359⟩,⟨Z2220,(R Z7795 u128 128),Z2220,Z2220⟩,Z3373⟩,⟨⟨(R Z298 u86 86),(R (R Z5088 u86 86) u87 87),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1553,(R (R Z7069 u16 16) u80 80),Z1553,Z1553⟩,(R u109 Z2364 109),Z3651⟩,⟨⟨Z573,(R (R Z5432 u86 86) u96 96),Z573,Z573⟩,⟨Z1833,(R (R Z7402 u16 16) u80 80),Z1833,Z1833⟩,(R u49 Z2588 49),(R Z4067 u87 87)⟩,⟨⟨Z960,Z5620,Z960,Z960⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z7500 u128 128),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R u124 Z2987 124),(R (R Z4328 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4940 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1407,Z6848,Z1407,Z1407⟩,Z2257,Z3464⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5117,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7123,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2485 u80 80) u128 128),Z3729⟩,⟨⟨Z605,(R (R Z5459 u86 86) u96 96),Z605,Z605⟩,⟨Z1855,(R (R Z7421 u16 16) u80 80),Z1855,Z1855⟩,(R Z2652 u60 60),(R Z4126 u84 84)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z5710 u96 96),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u120 (R u72 Z2075 72) 120),(R Z7551 u128 128),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,(R u127 Z3038 127),(R Z4402 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4970 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1430,Z6921,Z1430,Z1430⟩,Z2283,Z3538⟩,⟨⟨Z496,(R (R Z5314 u84 84) u86 86),Z496,Z496⟩,⟨Z1755,(R (R Z7197 u16 16) u80 80),Z1755,Z1755⟩,(R u113 Z2514 113),Z3767⟩,⟨⟨(R Z718 u80 80),(R Z5515 u87 87),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7455 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u120 Z2772 120),Z4155⟩,⟨⟨(R Z1173 u24 24),(R (R Z6330 u16 16) u80 80),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2157,Z7612,Z2157,Z2157⟩,(R (R u124 Z3103 124) u128 128),(R Z4471 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4568,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1332,(R (R Z6791 u16 16) u80 80),Z1332,Z1332⟩,⟨Z2189,(R Z7753 u128 128),Z2189,Z2189⟩,Z3325⟩,⟨⟨Z244,Z5016,Z244,Z244⟩,⟨(R u29 Z1501 29),Z7004,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2333 45),Z3619⟩,⟨⟨Z547,(R (R Z5368 u84 84) u96 96),Z547,Z547⟩,⟨Z1821,(R (R (R Z7306 u16 16) u80 80) u128 128),Z1821,Z1821⟩,(R u113 Z2553 113),Z3874⟩,⟨⟨Z895,(R Z5566 u87 87),Z895,Z895⟩,⟨Z1972,(R (R Z7480 u16 16) u80 80),Z1972,Z1972⟩,(R u113 Z2921 113),(R Z4287 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1368,Z6830,Z1368,Z1368⟩,⟨Z2238,(R Z7802 u128 128),Z2238,Z2238⟩,Z3422⟩,⟨⟨(R u15 Z317 15),(R Z5095 u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u29 Z1564 29),(R (R Z7076 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u127 (R u109 Z2420 109) 127),Z3682⟩,⟨⟨Z580,(R Z5437 u86 86),Z580,Z580⟩,⟨Z1837,(R (R Z7406 u16 16) u80 80),Z1837,Z1837⟩,(R u113 Z2603 113),Z4075⟩,⟨⟨(R Z986 u84 84),(R Z5656 u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u39 Z2031 39),Z7517,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R (R Z3020 u60 60) u63 63),(R Z4336 u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4952 u86 86) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1411,Z6856,Z1411,Z1411⟩,Z2269,Z3489⟩,⟨⟨(R u65 Z440 65),(R Z5127 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7151 u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2493 49),Z3738⟩,⟨⟨(R Z613 u80 80),(R Z5468 u86 86),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1859,(R (R Z7442 u16 16) u80 80),Z1859,Z1859⟩,(R u120 Z2660 120),(R Z4134 u87 87)⟩,⟨⟨Z1114,(R Z5719 u96 96),Z1114,Z1114⟩,⟨(R u109 Z2110 109),Z7579,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3081 124),(R Z4426 u96 96)⟩⟩,⟨⟨⟨Z161,(R Z4980 u96 96),Z161,Z161⟩,⟨(R u124 Z1449 124),(R (R Z6937 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u124 Z2288 124),Z3564⟩,⟨⟨Z501,(R (R Z5327 u84 84) u87 87),Z501,Z501⟩,⟨Z1761,Z7204,Z1761,Z1761⟩,(R u113 Z2519 113),Z3800⟩,⟨⟨Z722,(R Z5523 u87 87),Z722,Z722⟩,⟨Z1924,(R (R (R Z7460 u16 16) u80 80) u128 128),Z1924,Z1924⟩,(R u127 (R u120 Z2815 120) 127),Z4164⟩,⟨⟨(R u93 Z1281 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2164,(R Z7629 u128 128),Z2164,Z2164⟩,(R u62 (R Z3181 u61 61) 62),Z4495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4520 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1307,(R Z6763 u128 128),Z1307,Z1307⟩,⟨Z2177,(R Z7711 u128 128),Z2177,Z2177⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R Z167 u8 8),Z4992,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u29 Z1474 29),Z6949,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2314 109),Z3581⟩,⟨⟨Z507,(R (R Z5341 u84 84) u96 96),Z507,Z507⟩,⟨Z1789,(R Z7277 u128 128),Z1789,Z1789⟩,(R u49 Z2525 49),Z3847⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R Z5533 u87 87) u96 96),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1947,(R (R Z7466 u16 16) u80 80),Z1947,Z1947⟩,(R u120 Z2872 120),Z4171⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1349,Z6799,Z1349,Z1349⟩,⟨Z2204,(R Z7775 u128 128),Z2204,Z2204⟩,Z3337⟩,⟨⟨(R Z270 u8 8),Z5042,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1506 29),(R Z7015 u128 128),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2338 45),Z3637⟩,⟨⟨Z562,(R Z5403 u84 84),Z562,Z562⟩,⟨Z1826,Z7362,Z1826,Z1826⟩,(R u113 Z2558 113),Z3879⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z5598 u96 96),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u39 Z1981 39),(R (R Z7486 u16 16) u80 80),(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R Z2942 u125 125),(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4909,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1383,(R Z6838 u128 128),Z1383,Z1383⟩,⟨Z2243,(R Z7829 u128 128),Z2243,Z2243⟩,Z3454⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z5104 u87 87) u96 96),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1628 u24 24),Z7084,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R (R Z2458 u16 16) u47 47),Z3708⟩,⟨⟨(R Z591 u16 16),(R Z5447 u86 86),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1848,(R (R Z7412 u16 16) u80 80),Z1848,Z1848⟩,(R u113 Z2615 113),Z4086⟩,⟨⟨Z998,Z5667,Z998,Z998⟩,⟨(R u120 Z2068 120),Z7525,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u124 Z3028 124),(R Z4352 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4959 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1416,(R Z6868 u128 128),Z1416,Z1416⟩,(R u124 Z2274 124),Z3498⟩,⟨⟨Z472,(R Z5141 u96 96),Z472,Z472⟩,⟨Z1733,Z7185,Z1733,Z1733⟩,(R u49 Z2505 49),Z3759⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5489 u86 86),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1864,(R (R Z7447 u16 16) u80 80),Z1864,Z1864⟩,(R u113 Z2714 113),(R Z4146 u96 96)⟩,⟨⟨Z1160,Z5754,Z1160,Z1160⟩,⟨Z2136,(R Z7587 u128 128),Z2136,Z2136⟩,(R u124 Z3093 124),Z4434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4532 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1318,(R (R Z6780 u16 16) u80 80),Z1318,Z1318⟩,⟨Z2182,Z7735,Z2182,Z2182⟩,(R u62 Z3280 62)⟩,⟨⟨Z182,(R Z5002 u96 96),Z182,Z182⟩,⟨(R u93 Z1486 93),Z6962,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2321 109),Z3593⟩,⟨⟨(R u15 Z519 15),(R Z5356 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1813 u103 103),(R (R Z7298 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u49 Z2529 49),Z3854⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5542 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1951,(R (R (R Z7473 u16 16) u80 80) u128 128),Z1951,Z1951⟩,(R u120 (R u88 Z2879 88) 120),(R (R Z4258 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4603,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1356,Z6807,Z1356,Z1356⟩,⟨(R Z2211 u47 47),Z7784,(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3357⟩,⟨⟨(R u72 Z286 72),(R (R Z5077 u84 84) u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z7059,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u109 Z2359 109),Z3644⟩,⟨⟨Z567,(R (R Z5424 u86 86) u87 87),Z567,Z567⟩,⟨Z1830,(R (R Z7398 u16 16) u80 80),Z1830,Z1830⟩,(R u49 Z2578 49),Z4051⟩,⟨⟨Z936,(R Z5603 u96 96),Z936,Z936⟩,⟨(R u39 Z1993 39),Z7494,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u124 Z2975 124),(R (R Z4325 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4937 u84 84) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1391,Z6842,Z1391,Z1391⟩,Z2249,Z3460⟩,⟨⟨(R u72 Z392 72),(R Z5109 u87 87),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1632 u16 16) u24 24),Z7102,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R Z2482 u128 128),Z3718⟩,⟨⟨Z599,(R (R Z5455 u86 86) u96 96),Z599,Z599⟩,⟨Z1852,(R (R Z7417 u16 16) u80 80),Z1852,Z1852⟩,(R (R Z2649 u56 56) u60 60),Z4099⟩,⟨⟨Z1005,Z5688,Z1005,Z1005⟩,⟨(R u120 (R u72 Z2072 72) 120),Z7534,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,(R u127 (R u124 Z3032 124) 127),(R Z4382 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4967 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1424,(R Z6882 u128 128),Z1424,Z1424⟩,Z2279,Z3528⟩,⟨⟨Z483,Z5151,Z483,Z483⟩,⟨Z1749,(R (R Z7194 u16 16) u80 80),Z1749,Z1749⟩,(R u113 Z2510 113),Z3763⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z5511 u87 87),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1868,(R (R (R Z7452 u16 16) u80 80) u128 128),Z1868,Z1868⟩,(R u62 Z2754 62),Z4151⟩,⟨⟨(R Z1170 u24 24),Z5796,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2151,(R Z7604 u128 128),Z2151,Z2151⟩,(R (R u124 Z3100 124) u128 128),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4556,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1327,(R (R Z6785 u16 16) u80 80),Z1327,Z1327⟩,⟨Z2186,(R Z7747 u128 128),Z2186,Z2186⟩,Z3320⟩,⟨⟨(R u1 Z195 1),(R Z5007 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1493 93),Z6995,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2330 45),Z3615⟩,⟨⟨Z541,(R (R Z5364 u84 84) u96 96),Z541,Z541⟩,⟨Z1818,(R (R Z7302 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2550 113),Z3866⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5552 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1963,(R (R Z7477 u16 16) u80 80),Z1963,Z1963⟩,Z2893,(R Z4274 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4655,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1360,Z6813,Z1360,Z1360⟩,⟨Z2224,Z7797,Z2224,Z2224⟩,Z3410⟩,⟨⟨Z300,(R Z5089 u86 86),Z300,Z300⟩,⟨(R u29 Z1554 29),(R (R Z7073 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2381 u126 126),Z3671⟩,⟨⟨Z574,(R Z5433 u86 86),Z574,Z574⟩,⟨Z1834,(R (R Z7403 u16 16) u80 80),Z1834,Z1834⟩,(R u49 Z2589 49),Z4070⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z5638,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R (R u39 Z2001 39) u47 47),Z7513,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R u124 Z2988 124),(R Z4330 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4941 u84 84) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1408,Z6849,Z1408,Z1408⟩,Z2260,Z3465⟩,⟨⟨(R u1 Z408 1),Z5118,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7140,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2486 u80 80) u128 128),Z3733⟩,⟨⟨Z606,(R Z5464 u86 86),Z606,Z606⟩,⟨Z1856,(R (R (R Z7422 u16 16) u80 80) u128 128),Z1856,Z1856⟩,(R (R Z2653 u56 56) u60 60),(R Z4127 u84 84)⟩,⟨⟨Z1101,(R Z5711 u96 96),Z1101,Z1101⟩,⟨(R u120 (R u72 Z2076 72) 120),Z7552,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,(R u127 Z3043 127),(R Z4403 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4972 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1437 u60 60),(R (R Z6932 u16 16) u80 80),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u124 Z2284 124),Z3540⟩,⟨⟨Z497,(R (R Z5315 u84 84) u86 86),Z497,Z497⟩,⟨Z1756,(R (R Z7199 u16 16) u80 80),Z1756,Z1756⟩,(R u113 Z2516 113),Z3793⟩,⟨⟨(R Z719 u80 80),(R Z5516 u87 87),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u109 Z1905 109),(R (R Z7456 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2785 u86 86) u126 126),Z4156⟩,⟨⟨Z1254,(R (R Z6342 u16 16) u80 80),Z1254,Z1254⟩,⟨Z2158,(R Z7617 u128 128),Z2158,Z2158⟩,(R (R u124 Z3104 124) u128 128),(R Z4472 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4571,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1344,(R (R (R Z6792 u16 16) u80 80) u128 128),Z1344,Z1344⟩,⟨Z2197,Z7769,Z2197,Z2197⟩,Z3326⟩,⟨⟨Z247,Z5022,Z247,Z247⟩,⟨(R u29 Z1502 29),(R Z7008 u128 128),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2334 45),Z3620⟩,⟨⟨Z548,(R Z5377 u84 84),Z548,Z548⟩,⟨Z1822,Z7309,Z1822,Z1822⟩,(R u113 Z2554 113),Z3875⟩,⟨⟨Z906,(R Z5567 u87 87),Z906,Z906⟩,⟨Z1973,(R (R Z7481 u16 16) u80 80),Z1973,Z1973⟩,(R u113 Z2927 113),(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4676,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1369,Z6831,Z1369,Z1369⟩,⟨Z2239,Z7803,Z2239,Z2239⟩,Z3430⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z5096 u86 86),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z7077 u16 16) u80 80),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,Z2435,Z3684⟩,⟨⟨Z581,(R Z5438 u86 86),Z581,Z581⟩,⟨Z1838,(R (R Z7407 u16 16) u80 80),Z1838,Z1838⟩,(R u113 Z2604 113),(R Z4078 u96 96)⟩,⟨⟨Z991,(R Z5657 u96 96),Z991,Z991⟩,⟨(R u39 Z2032 39),Z7519,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R (R Z3021 u60 60) u63 63),(R Z4342 u86 86)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4954 u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1412,Z6857,Z1412,Z1412⟩,Z2270,Z3491⟩,⟨⟨Z455,Z5128,Z455,Z455⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7157 u128 128),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2494 49),Z3739⟩,⟨⟨(R Z614 u80 80),(R Z5474 u86 86),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1860,(R (R (R Z7443 u16 16) u80 80) u128 128),Z1860,Z1860⟩,(R u124 (R u120 Z2665 120) 124),Z4138⟩,⟨⟨(R Z1116 u24 24),(R Z5720 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z2115 109),Z7580,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3086 124),(R Z4427 u96 96)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4981,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u124 Z1455 124),(R (R Z6939 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,Z2290,Z3566⟩,⟨⟨Z502,(R (R (R Z5329 u84 84) u87 87) u96 96),Z502,Z502⟩,⟨Z1762,Z7208,Z1762,Z1762⟩,(R u113 Z2520 113),Z3813⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z5525 u87 87),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1936,(R (R Z7461 u16 16) u80 80),Z1936,Z1936⟩,(R u127 (R u120 Z2818 120) 127),Z4166⟩,⟨⟨(R u93 Z1287 93),Z6734,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2166,(R Z7631 u128 128),Z2166,Z2166⟩,(R u62 (R Z3182 u61 61) 62),Z4496⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21022 ok21022)
