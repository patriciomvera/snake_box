import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s33125 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 81367081943060) (lf 57349)) (node (lf 819750800901554310) (lf 864791193677463606) (lf 1071986461069115472) (lf 819750800901554310)) (node (lf 8412670172895966150788) (lf 116560312827956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 1098969578946330662) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731907719) (lf 9664315459) (lf 127550328537120) (lf 9731907719)) (node (lf 91277957943850287122169894) (lf 963865988238589998) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513262256791076940) (lf 14227767374) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 62129722695729) (lf 1062958374113345606) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 79724123619464) (lf 11543273516) (lf 7969885242734605287460) (lf 79724123619464)) (node (lf 93694038668630720082395158) (lf 7527082316872943042590) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272279) (lf 1130494775330652172) (lf 15101272279) (lf 15101272279)) (node (lf 1024123) (lf 1044909887320227848) (lf 1024123) (lf 1024123))) (node (node (lf 12416376969) (lf 963886881576763476) (lf 1062950674377408560) (lf 12416376969)) (node (lf 4362575917) (lf 954857684640317484) (lf 4362575917) (lf 4362575917)) (node (lf 106389051217826615441096736) (lf 828747553654112278) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3424553) (lf 8707691942095406694412) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1204363) (lf 3514795) (lf 6125057705276382412822) (lf 1204363)) (node (lf 3288637449) (lf 963882480107700300) (lf 1153051262549065832) (lf 3288637449)) (node (lf 14564237449) (lf 7896161326730020814902) (lf 14564237449) (lf 14564237449)) (node (lf 68727060930637) (lf 138004279394352) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1207006482449645572) (lf 105563585773603) (lf 1108004263508508704) (lf 1207006482449645572)) (node (lf 62125695688749) (lf 954868684588482624) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610181) (lf 138552693194836) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679251) (lf 138005084799056) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801122323) (lf 963877534721294388) (lf 9002983975657512042532) (lf 46732801122323)) (node (lf 9076626847213796245654) (lf 918821190637289502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 1071941932861472780) (lf 1827037) (lf 1827037)) (node (lf 9445872513899808129212) (lf 7231871349203642138632) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302683) (lf 16107724912) (lf 1062968266563715120) (lf 1302683)) (node (lf 1564735) (lf 131952938975276) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 107760394469408) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506487) (lf 1153055654421626892) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 972859988790083606) (lf 11074084997)) (node (lf 11745452171) (lf 14362476630) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921925) (lf 12885540928) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590605) (lf 138001057972280) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95118293049477) (lf 1597596) (lf 8560036937906308562980) (lf 95118293049477)) (node (lf 16308920467) (lf 1278030) (lf 16308920467) (lf 16308920467)) (node (lf 8117540287063797563540) (lf 738675560167014408) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706483601589) (lf 1108013062084804712) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14295670933) (lf 918839882200645667) (lf 882796790993518630) (lf 14295670933)) (node (lf 12953526453) (lf 9298122870339612098590) (lf 12953526453) (lf 12953526453)) (node (lf 6510321749) (lf 85221681266702) (lf 6510321749) (lf 6510321749)) (node (lf 3260675) (lf 828737103596027912) (lf 3260675) (lf 3260675))) (node (node (lf 855771350710796430) (lf 783713206245113886) (lf 140753998102576) (lf 855771350710796430)) (node (lf 11806208975238779568176) (lf 8855355985369596788782) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 891802896575283236) (lf 1876069) (lf 1876069)) (node (lf 3293509) (lf 738668409583337486) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 1062939679260966944) (lf 2617434119)) (node (lf 130303739125901) (lf 1134993977985957918) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097464460) (lf 7896161338824648720460) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192090799) (lf 138001863278660) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9961593105864873598982) (lf 864785697394393132) (lf 140748494602276) (lf 9961593105864873598982)) (node (lf 134702859460757) (lf 7084324430306089467934) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061571270) (lf 1130531058946473992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805928128694) (lf 140754334679156) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 14429642899) (lf 963882483530252364) (lf 1107976775717748774) (lf 14429642899)) (node (lf 1548459) (lf 98967589650476) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 1130494775867523092) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 1107962482066194444) (lf 3326223) (lf 3326223))) (node (node (lf 55528894341157) (lf 963864887921655852) (lf 140750642348100) (lf 55528894341157)) (node (lf 1614019) (lf 7527136372163099492404) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 828753601303609382) (lf 15369543845) (lf 15369543845)) (node (lf 3490127) (lf 7969822180245194080270) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 90119) (lf 3359067) (lf 738671708118220820) (lf 90119)) (node (lf 8486322024707295297670) (lf 1135007171320184886) (lf 1108016358136594512) (lf 8486322024707295297670)) (node (lf 12027736546106338197510) (lf 131953475846196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145191) (lf 140754334040102) (lf 16175145191) (lf 16175145191))) (node (node (lf 9731907717) (lf 123154966773795) (lf 1044936275599491104) (lf 9731907717)) (node (lf 96218744414351) (lf 1080962877085319220) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890756684) (lf 1080987063388209230) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 13577312605488242360368) (lf 1130537660177088582) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9731932296) (lf 1008901980485607470) (lf 9002902910864219226148) (lf 9731932296)) (node (lf 101717107957927) (lf 98966650126366) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777877) (lf 1130504670935449612) (lf 1777877) (lf 1777877)) (node (lf 2072701) (lf 738665108900970504) (lf 2072701) (lf 2072701))) (node (node (lf 14563844233) (lf 1135023662652096579) (lf 140750642249776) (lf 14563844233)) (node (lf 8389107757) (lf 1135001672419491884) (lf 8389107757) (lf 8389107757)) (node (lf 12986944727638820388896) (lf 1130512368188047382) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3506477) (lf 140746884251660) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1089541) (lf 3309923) (lf 7305649325995941199894) (lf 1089541)) (node (lf 7046733833) (lf 116557896908878) (lf 9076870070726705397868) (lf 7046733833)) (node (lf 118760544960648) (lf 123157516910646) (lf 118760544960648) (lf 118760544960648)) (node (lf 110016824881924623630630988) (lf 138004682096688) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 86321394720907) (lf 10940022862) (lf 1108015258624950304) (lf 86321394720907)) (node (lf 4362477613) (lf 12886179904) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400632900) (lf 138552827412566) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880275) (lf 17181925456) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645083369476) (lf 1135006070465912884) (lf 8781695104366632828964) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 8855355976573503766558) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 140754333827084) (lf 1810587) (lf 1810587)) (node (lf 141304224555201) (lf 8707610875103090622472) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 121506572181645) (lf 86871888756766) (lf 1062977062656868400) (lf 121506572181645)) (node (lf 4228309039) (lf 7896026214343152943150) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 127553751547936) (lf 1876163) (lf 1876163)) (node (lf 3506491) (lf 6051207674188580175886) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 972859988790345750) (lf 13221601413)) (node (lf 26941055131685) (lf 1135039057157390448) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 116561118134336) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167084) (lf 1062950677531951160) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 6346382602072256233604) (lf 86866653634590) (lf 9076545771971115532324) (lf 6346382602072256233604)) (node (lf 93091568025198314593337380) (lf 14228357204) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834291348) (lf 137997836484616) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980628) (lf 1130534364192292972) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7822230220957683957892) (lf 954868679756505152) (lf 1062940778772693030) (lf 7822230220957683957892)) (node (lf 499739) (lf 9298239963929923944478) (lf 499739) (lf 499739)) (node (lf 8389369941) (lf 1062934733740933134) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 882780299124572168) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140077751713934) (lf 86871082909726) (lf 1098979471933440056) (lf 8191210140077751713934)) (node (lf 11806208974138999439392) (lf 1080959575597367342) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7315693637) (lf 972867689868099620) (lf 7315693637) (lf 7315693637)) (node (lf 3227975) (lf 8781388847497343172622) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134560903) (lf 13087506576) (lf 140748494503968) (lf 10134560903)) (node (lf 130304812884109) (lf 864785696924631084) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028331806791) (lf 116561923440716) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080995317913796782) (lf 1062957274601717828) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96216999387271) (lf 918841537910636588) (lf 7969822192339821985828) (lf 96216999387271)) (node (lf 9002857885867424759956) (lf 7895981169550786134046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 1130534357481406472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913369) (lf 9002641686692668473352) (lf 7986913369) (lf 7986913369))) (node (node (lf 12282159239) (lf 13691543628) (lf 9003056034351061729318) (lf 12282159239)) (node (lf 1564843) (lf 100067101294636) (lf 1564843) (lf 1564843)) (node (lf 6376054863) (lf 1130512368053829652) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 7969732107153134878732) (lf 3211543) (lf 3211543))) (node (node (lf 1026919682631049378) (lf 11543904300) (lf 9076861042636729712710) (lf 1026919682631049378)) (node (lf 1613893) (lf 8265006135112823734324) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 891803996086911014) (lf 7047274535) (lf 7047274535)) (node (lf 3244369) (lf 972855590743834638) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 9076536755975767752724) (lf 1138821)) (node (lf 7046750245) (lf 954868683783176256) (lf 9003074076237361938520) (lf 7046750245)) (node (lf 1035945575395639430) (lf 8265006136212335362102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 138001863180336) (lf 7449976939) (lf 7449976939))) (node (node (lf 80396297311661228071944203) (lf 138551552508028) (lf 972886377069330464) (lf 80396297311661228071944203)) (node (lf 131403384938639) (lf 918834390011314230) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 8855401042256591503444) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363561) (lf 127553751547984) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10134659219) (lf 13087653934) (lf 1062939679261327396) (lf 10134659219)) (node (lf 135802102669479) (lf 7527136360068471586846) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 85221547048972) (lf 761931) (lf 761931)) (node (lf 14020088513050138345532) (lf 7969732104954111623176) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118757323341960) (lf 14362001475) (lf 140750776483888) (lf 118757323341960)) (node (lf 16980123837) (lf 9298113870836938735660) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942040) (lf 1062934734277804054) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522863) (lf 9076770938758344933388) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 8707601875600417259542) (lf 4630585349)) (node (lf 7046897673) (lf 138548129792078) (lf 1153056760375722092) (lf 7046897673)) (node (lf 127557845942408) (lf 7822338327135587500096) (lf 127557845942408) (lf 127557845942408)) (node (lf 132507057873069) (lf 138005219033136) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112710479093899) (lf 117660831678550) (lf 140753863868448) (lf 112710479093899)) (node (lf 1466419) (lf 1008918477186793548) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 138554572243056) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 1130534362850115672) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 13087703092) (lf 9003074047650059616292) (lf 99516339626131)) (node (lf 466999) (lf 1080950779504345118) (lf 466999) (lf 466999)) (node (lf 1826971) (lf 85221681004558) (lf 1826971) (lf 1826971)) (node (lf 141304157438144) (lf 882780298319101960) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 990895282651873420) (lf 105563586428992) (lf 1071986461069115440) (lf 990895282651873420)) (node (lf 12953575599) (lf 7822284274044454305838) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 138005219033120) (lf 1892547) (lf 1892547)) (node (lf 3440961) (lf 78068547059726) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 1153055655092715542) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 783713207050420254) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 8855446067257749012544) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007367613317292) (lf 1130537659237564472) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7527046286980775231620) (lf 1134993975838007326) (lf 891802890870849572) (lf 7527046286980775231620)) (node (lf 101716973740197) (lf 1080987066341130336) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 1130511267736879112) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041811574325428) (lf 1130538762238869612) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47830836371463) (lf 12886237248) (lf 140748628820006) (lf 47830836371463)) (node (lf 516123) (lf 783720898397323308) (lf 516123) (lf 516123)) (node (lf 16980386013) (lf 1130534357884059662) (lf 16980386013) (lf 16980386013)) (node (lf 3260681) (lf 1153040260990173192) (lf 3260681) (lf 3260681))) (node (node (lf 319523) (lf 10604380190) (lf 9003056044246666379320) (lf 319523)) (node (lf 1153027620231151800) (lf 116559910174766) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1130533259848810532) (lf 16443580645) (lf 16443580645)) (node (lf 3375437) (lf 747675606690611214) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208351879) (lf 94567664214060) (lf 1044926379994693664) (lf 11208351879)) (node (lf 1062952877763674252) (lf 963864888726962220) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197523471) (lf 8855446073854818779212) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974385) (lf 1130537660042870852) (lf 1974385) (lf 1974385))) (node (node (lf 6420178585566483398790) (lf 963877534184423468) (lf 9002839860469435924516) (lf 6420178585566483398790)) (node (lf 1499191) (lf 7084333437505344225310) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 140747891343368) (lf 5973401685) (lf 5973401685)) (node (lf 7986683961) (lf 639585917098639368) (lf 7986683961) (lf 7986683961))) (node (node (lf 118208171532435) (lf 117660831105102) (lf 9003083055948826001446) (lf 118208171532435)) (node (lf 1466523) (lf 8265006130714777223212) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 1130531059751780372) (lf 15101321375) (lf 15101321375)) (node (lf 3440927) (lf 9002758782482003574796) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 954858788178526254) (lf 1062968266563715152) (lf 1368103)) (node (lf 11953868503918561476612) (lf 7822338320538517733428) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040927463) (lf 972868789379727398) (lf 16040927463) (lf 16040927463)) (node (lf 3424597) (lf 9076770939857856561166) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 738672804677025814) (lf 1138823)) (node (lf 3825524745) (lf 1135012668878323776) (lf 9076897081329353392216) (lf 3825524745)) (node (lf 15638143175) (lf 7822338321638029361206) (lf 15638143175) (lf 15638143175)) (node (lf 9224444023324234301610) (lf 16844980272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 1597584) (lf 135247849717792) (lf 11476787339)) (node (lf 1071961176664260750) (lf 1135007172125491254) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 9298167936022699835476) (lf 1744981) (lf 1744981)) (node (lf 140753663541480) (lf 130852286480464) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161207443) (lf 918833285130903604) (lf 140748494864420) (lf 14161207443)) (node (lf 135801968320663) (lf 8265006123018195828766) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 1044920335097200652) (lf 778315) (lf 778315)) (node (lf 141304224653533) (lf 9076536749378697986056) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 118759605043336) (lf 1135030259721961539) (lf 130849266335792) (lf 118759605043336)) (node (lf 12684992669) (lf 117659287601196) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 90170355646496) (lf 843877) (lf 843877)) (node (lf 3522869) (lf 1153049057351761932) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 747680004737122326) (lf 4630683653)) (node (lf 7181033515) (lf 1135023663994601556) (lf 1153056760912593012) (lf 7181033515)) (node (lf 5302214667) (lf 112163071557696) (lf 5302214667) (lf 5302214667)) (node (lf 132507057823917) (lf 1130511270958104632) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112709673787525) (lf 138551552606332) (lf 7231871364596804927524) (lf 112709673787525)) (node (lf 12282405043) (lf 116558702215246) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771093) (lf 1130481580922486792) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566517) (lf 1130533264412213352) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147990677) (lf 1135007169977540662) (lf 9076897052742051069988) (lf 12147990677)) (node (lf 532537) (lf 8855392005370522796062) (lf 532537) (lf 532537)) (node (lf 2056395) (lf 882790748645785614) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 1062924286098276360) (lf 3162371) (lf 3162371))) (node (node (lf 86441664234464075638292494) (lf 123155772473440) (lf 1108016358136594480) (lf 86441664234464075638292494)) (node (lf 12819226783) (lf 918829986730311726) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 90170355744804) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 738668407435853838) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 891802890870751264) (lf 4764803079)) (node (lf 90673421238059478307651620) (lf 86871888216094) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 138551351017536) (lf 130305886822541) (lf 130305886822541)) (node (lf 61029808201775) (lf 891820486613844036) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 43432789794827) (lf 878297596391964716) (lf 1062939679261065252) (lf 43432789794827)) (node (lf 103916265447573) (lf 16107405424) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151126) (lf 137997836746760) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1130538762373087342) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238822162438) (lf 112163272900684) (lf 1153022670817132582) (lf 10256777044238822162438)) (node (lf 352283) (lf 810742496161595436) (lf 352283) (lf 352283)) (node (lf 14832803997) (lf 140747018821646) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 9076861008551869251592) (lf 3244301) (lf 3244301))) (node (node (lf 1466531) (lf 864785696119324716) (lf 9076870042139403075640) (lf 1466531)) (node (lf 565315) (lf 9298167915131978907694) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1107975678689460260) (lf 15906676933) (lf 15906676933)) (node (lf 3490125) (lf 78070694674446) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13356032135) (lf 105564056191040) (lf 101158828245024) (lf 13356032135)) (node (lf 61026184060967) (lf 819750800162471982) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412365) (lf 138552156323916) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913489) (lf 138001997496390) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 783713206245908614) (lf 1080971124496269356) (lf 882795692287361060) (lf 783713206245908614)) (node (lf 65424767508519) (lf 8264925058224903012382) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509781) (lf 698139315498287116) (lf 123709622509781) (lf 123709622509781)) (node (lf 7047159865) (lf 747672307484590088) (lf 7047159865) (lf 7047159865))) (node (node (lf 7896026205551422750854) (lf 138546787237955) (lf 1153055656166457382) (lf 7896026205551422750854)) (node (lf 2056347) (lf 8265060173910305767468) (lf 2056347) (lf 2056347)) (node (lf 53332690018337) (lf 1130534358286712852) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211553) (lf 972854491231944716) (lf 3211553) (lf 3211553))) (node (node (lf 88859811120685952352403462) (lf 918833289694380084) (lf 1062977062656868432) (lf 88859811120685952352403462)) (node (lf 13758931077) (lf 7896161325630509187124) (lf 13758931077) (lf 13758931077)) (node (lf 16577847527) (lf 1062940781927301158) (lf 16577847527) (lf 16577847527)) (node (lf 3359063) (lf 9076870019049658892302) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90117) (lf 3211609) (lf 1107966880112705556) (lf 90117)) (node (lf 1035927981531652258) (lf 100065222443062) (lf 1099008059235991632) (lf 1035927981531652258)) (node (lf 1630279) (lf 117659824472116) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1130537658029604902) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731907719) (lf 13087408206) (lf 130849266073632) (lf 9731907719)) (node (lf 91277957880799342247591950) (lf 1080959578550435886) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1513271052884099148) (lf 1080981565829988430) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 62129722499121) (lf 1130533262130511942) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 79724123619464) (lf 13087637548) (lf 8560181053094384680996) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 810734799580200990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777879) (lf 85221546786828) (lf 1777879) (lf 1777879)) (node (lf 2072827) (lf 1107960283042938888) (lf 2072827) (lf 2072827))) (node (node (lf 14563860617) (lf 1008922871206674499) (lf 1071957873766367280) (lf 14563860617)) (node (lf 8389140541) (lf 963864884029276204) (lf 8389140541) (lf 8389140541)) (node (lf 12986944728738600517664) (lf 882787998591647766) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391789) (lf 9002839847275296391180) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3539297) (lf 738672805482364950) (lf 1335435)) (node (lf 7046832165) (lf 1080976070419546188) (lf 9076870068527682142312) (lf 7046832165)) (node (lf 15637979273) (lf 116560447045686) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930605) (lf 129752774836272) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887797121270128132100) (lf 105564056289344) (lf 140751984590880) (lf 9887797121270128132100)) (node (lf 4362477615) (lf 963875883843240000) (lf 4362477615) (lf 4362477615)) (node (lf 48933972254741) (lf 123159664394326) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 135250333057104) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801122309) (lf 1008905283517022260) (lf 9076770951952484466724) (lf 46732801122309)) (node (lf 9076653869361651826838) (lf 7822338308443889827870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 1130534357749841932) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 747672310303211528) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269907) (lf 16912769148) (lf 1071975465952673840) (lf 1269907)) (node (lf 4362592311) (lf 138550008840236) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 108859906113568) (lf 1892581) (lf 1892581)) (node (lf 3522871) (lf 1153056753933271052) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 1107967979624464406) (lf 13221568645)) (node (lf 15772016811) (lf 1080987065535823968) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710789) (lf 7896161332227578953792) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590573) (lf 1130522266074546232) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112710479093893) (lf 774706001822973982) (lf 8707610890496253411364) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 963886878959517780) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 747682759421771784) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 1130538761970434152) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516339626117) (lf 918839888039215168) (lf 91264834207782) (lf 99516339626117)) (node (lf 105565532897460) (lf 117658348077086) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321741) (lf 137998239399950) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 8560117987306438590472) (lf 3293443) (lf 3293443))) (node (node (lf 999886538786652302) (lf 819742003264143390) (lf 972878680488017976) (lf 999886538786652302)) (node (lf 11806208975238779568160) (lf 112161863598126) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315726437) (lf 1130512369127571492) (lf 7315726437) (lf 7315726437)) (node (lf 3342661) (lf 7969732108252646506510) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 3539325) (lf 1071946878649925664) (lf 4764917767)) (node (lf 103915460010125) (lf 10604478494) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 8265096220299510841420) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 1130522266879852612) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87420906365067) (lf 864785690951942188) (lf 7231952429390097743908) (lf 87420906365067)) (node (lf 134702322458773) (lf 7527046288075924013086) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 1062934733338279944) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 630578719991365640) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10671546503) (lf 1008918473160097859) (lf 140748629082150) (lf 10671546503)) (node (lf 1548443) (lf 7084369473998944649260) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 85222083657748) (lf 6510338135) (lf 6510338135)) (node (lf 3178773) (lf 738667307924226060) (lf 3178773) (lf 3178773))) (node (node (lf 99517413499013) (lf 1008900884195442732) (lf 9076861041537218084932) (lf 99517413499013)) (node (lf 1630403) (lf 864790089736650804) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 1130504672680280102) (lf 1892455) (lf 1892455)) (node (lf 3539279) (lf 8781478919489890746382) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 8560027921910960783380) (lf 155659)) (node (lf 3288653861) (lf 12214992950) (lf 140753863868496) (lf 3288653861)) (node (lf 12027736550504384708614) (lf 138550545711156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145189) (lf 101165472088112) (lf 16175145189) (lf 16175145189))) (node (node (lf 1122437) (lf 123154966773827) (lf 1107986671322202144) (lf 1122437)) (node (lf 131403384971431) (lf 1135006072613863476) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 15033172046) (lf 5839167571) (lf 5839167571)) (node (lf 13577312604388730732592) (lf 1130538759688732742) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1204243) (lf 1135002774548742190) (lf 9076689887159191650340) (lf 1204243)) (node (lf 101717107957911) (lf 7084369466302363254814) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843417) (lf 882790748511567884) (lf 1843417) (lf 1843417)) (node (lf 14020088513050675347548) (lf 6789140484234552836104) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14564139157) (lf 1135023667417153620) (lf 108857020432432) (lf 14564139157)) (node (lf 12953559221) (lf 11543363628) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490649) (lf 85222218137622) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522861) (lf 8560262104693537964044) (lf 3522861) (lf 3522861)))) (node (node (node (lf 872488965) (lf 3178861) (lf 738672807629848598) (lf 872488965)) (node (lf 3825606665) (lf 117657408553038) (lf 1153052362329145452) (lf 3825606665)) (node (lf 127556637982856) (lf 131953610063926) (lf 127556637982856) (lf 127556637982856)) (node (lf 110016382146554406048989228) (lf 134150821412912) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95117487743115) (lf 13087506510) (lf 140753326932000) (lf 95117487743115)) (node (lf 7583703085) (lf 112160655654988) (lf 7583703085) (lf 7583703085)) (node (lf 102762089264516544363790356) (lf 9298240000213807661152) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 1130531064315183192) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312403) (lf 1135014320561684532) (lf 9003056033251550101540) (lf 10537312403)) (node (lf 3825655861) (lf 9298077834343338311710) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 738675560569667598) (lf 1827027) (lf 1827027)) (node (lf 141303419248833) (lf 9002758780282980319240) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 846763051944411276) (lf 94568470151212) (lf 1071984262045827120) (lf 846763051944411276)) (node (lf 4228309023) (lf 100067235512366) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 138004279394336) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 1153003977508569102) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 1107967979624726550) (lf 11074183301)) (node (lf 24741897609229) (lf 16107307120) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 8855401031261475225664) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 1130533261190987832) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7526974222789667537028) (lf 107212987547678) (lf 1153012775078117412) (lf 7526974222789667537028)) (node (lf 93091568025198314593337364) (lf 1080981568782991446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 828747552714588168) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 1099008061853302892) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 1008911876090257472) (lf 1071947978161651750) (lf 1237015)) (node (lf 1007677) (lf 131951999451166) (lf 1007677) (lf 1007677)) (node (lf 8389369933) (lf 1130533258372415502) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 1044909887320621064) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293663) (lf 954849992085504030) (lf 8560262128882793775160) (lf 53330676293663)) (node (lf 141300197744825) (lf 11677581358) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 1044925283906158628) (lf 7852564549) (lf 7852564549)) (node (lf 3260743) (lf 9002749776382260445198) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 86871082557470) (lf 91262686642208) (lf 11208302727)) (node (lf 846771849111306380) (lf 918828892453175340) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523106831) (lf 8855401037858544992332) (lf 44535523106831) (lf 44535523106831)) (node (lf 131957436268718) (lf 1130533261996294212) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 96217938927759) (lf 94568939372588) (lf 8560118002699601379364) (lf 96217938927759)) (node (lf 9002839869819446395028) (lf 8855211861385427648542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 1130537656016338952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913337) (lf 9076428662987640897544) (lf 7986913337) (lf 7986913337))) (node (node (lf 14429642887) (lf 13690830915) (lf 1153049059096592422) (lf 14429642887)) (node (lf 1564827) (lf 864785691690139692) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 85222083919892) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 8560027917512914272268) (lf 3277079) (lf 3277079))) (node (node (lf 1026915284114751620) (lf 864786795630952494) (lf 9076870049835984470086) (lf 1026915284114751620)) (node (lf 55531042086981) (lf 8855301945472603127860) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 1130512369261789222) (lf 7449927751) (lf 7449927751)) (node (lf 3342673) (lf 1071934784022380558) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 140747420860436) (lf 1204357)) (node (lf 3825606695) (lf 963875883037933632) (lf 9076861052532334362712) (lf 3825606695)) (node (lf 14564253893) (lf 8855301946572114755638) (lf 14564253893) (lf 14564253893)) (node (lf 16040960235) (lf 108862053597232) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 1179683) (lf 1107994367903711264) (lf 9597722763)) (node (lf 855780147877691534) (lf 100066027749430) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916691) (lf 9298122900026426048596) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 138004279394384) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013707411) (lf 864790095440904244) (lf 1071946878650286116) (lf 12013707411)) (node (lf 135802102669463) (lf 864777995108745246) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007709) (lf 137998105182220) (lf 1007709) (lf 1007709)) (node (lf 114852565098911132447113276) (lf 8560027915313891016712) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118759605059732) (lf 14362894422) (lf 118753162035248) (lf 118759605059732)) (node (lf 12685058221) (lf 116559775957036) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668572) (lf 1071941933532561430) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375413) (lf 1153040261258608652) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 8781388851895389683734) (lf 1409392645)) (node (lf 10920940896786848202760) (lf 1179726) (lf 9076897093423981297774) (lf 10920940896786848202760)) (node (lf 5302231115) (lf 7896125303430559924288) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639725) (lf 17181138992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835723) (lf 123156242333792) (lf 140753998102560) (lf 112711552835723)) (node (lf 3691421747) (lf 1080976071224852556) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 698134917183275016) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566579) (lf 1130537661385048152) (lf 8389566579) (lf 8389566579))) (node (node (lf 117108525670547) (lf 864791194952532022) (lf 9076861023945032040484) (lf 117108525670547)) (node (lf 4362543157) (lf 1134993975838097438) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 137998239137806) (lf 1728715) (lf 1728715)) (node (lf 1157563658807279808) (lf 74772159791112) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 8117414155484147122316) (lf 112160656195660) (lf 1108015258624950320) (lf 8117414155484147122316)) (node (lf 12953575583) (lf 8265006131814288850990) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 17181925408) (lf 1892515) (lf 1892515)) (node (lf 3473729) (lf 1071934784021987342) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3187075) (lf 747687700647411744) (lf 1105927)) (node (lf 59926672416781) (lf 810734804814692382) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939107644646129676) (lf 123158187999296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 1130538758749208632) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582788) (lf 10603749406) (lf 90165322580004) (lf 7527046286980976582788)) (node (lf 134702591025331) (lf 1135030261869674592) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426780905495) (lf 891797947497889800) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 140754334613612) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 12885450816) (lf 828753596270444582) (lf 47832447049751)) (node (lf 1007679) (lf 8264925065921484406828) (lf 1007679) (lf 1007679)) (node (lf 15101304989) (lf 1098963530759962638) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 8707908112678497615880) (lf 3326217) (lf 3326217))) (node (node (lf 1351843) (lf 783720902826508332) (lf 9076843020541638803512) (lf 1351843)) (node (lf 140750441922748) (lf 9298122879135705120814) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 1071946881670430756) (lf 15638241477) (lf 15638241477)) (node (lf 3391821) (lf 747675608838094862) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355835527) (lf 107213927612460) (lf 1071947978161569824) (lf 13355835527)) (node (lf 1062952877763625100) (lf 1080958479038808108) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100948774286038799349235726) (lf 9298167931624653324364) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946281) (lf 1130538759554515012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 711647915559436422) (lf 1008900880973979692) (lf 9076626836764408348708) (lf 711647915559436422)) (node (lf 31339772796967) (lf 7527055295275178770462) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288983) (lf 140754333794312) (lf 6510288983) (lf 6510288983)) (node (lf 7852597337) (lf 8559928836122088685576) (lf 7852597337) (lf 7852597337))) (node (node (lf 100615985488007) (lf 123151745400899) (lf 9076870032243798425638) (lf 100615985488007)) (node (lf 2056371) (lf 105564659515436) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 1062934734143586324) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 9076545758776975998988) (lf 3473695) (lf 3473695))) (node (node (lf 3691372583) (lf 1008901983707070510) (lf 1071975465952673872) (lf 3691372583)) (node (lf 11953940561512599404548) (lf 9298077846437966217268) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 1130522264866586662) (lf 16577798375) (lf 16577798375)) (node (lf 3473749) (lf 1153040261392826382) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 82466593570838) (lf 1204359)) (node (lf 7046897703) (lf 12886081600) (lf 1153055659521900632) (lf 7046897703)) (node (lf 14564253833) (lf 112162400469046) (lf 14564253833) (lf 14564253833)) (node (lf 1941613) (lf 118757658394672) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 89620802142238) (lf 17180524576) (lf 13624270987)) (node (lf 1071961176664227982) (lf 12215091254) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972369477) (lf 123159530176596) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753663525096) (lf 138004682096720) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14161436819) (lf 954862087988478004) (lf 8560262117887677497380) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 8855301933377975222302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 1130531059214909452) (lf 680011) (lf 680011)) (node (lf 141304224653501) (lf 1153011673687425032) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 253979) (lf 15033172035) (lf 135247849717808) (lf 253979)) (node (lf 16980091053) (lf 8855446056262632734764) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 91269867290656) (lf 876645) (lf 876645)) (node (lf 3359031) (lf 9076861010750892507148) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 9076545764274534137878) (lf 4630814725)) (node (lf 11745468587) (lf 14228258900) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 954868679756595264) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 891813891691561016) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95118293082253) (lf 1277987) (lf 7305658340891777351716) (lf 95118293082253)) (node (lf 12148170899) (lf 117658213859406) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206549) (lf 698139315229851656) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852433461) (lf 1071984265065775208) (lf 7852433461) (lf 7852433461))) (node (node (lf 14295474325) (lf 12215148598) (lf 1153055656032239652) (lf 14295474325)) (node (lf 106115288719541) (lf 9298113863140357341214) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 882783600545136654) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 1071931485487235080) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614550798358) (lf 138548935262332) (lf 140753461166128) (lf 86441664369572614550798358)) (node (lf 1581121) (lf 7822338317239982850094) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 137999715532836) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 6789140487533087719438) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 90165322481696) (lf 1543626759)) (node (lf 90673421238059478307651596) (lf 954849992890810398) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464516) (lf 963882476215320652) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503521126143666995278) (lf 1130512371275055172) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 43433863667727) (lf 810742501865848876) (lf 1071946878650023972) (lf 43433863667727)) (node (lf 101716973625493) (lf 16912711804) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 972862740790706184) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805995245751) (lf 140754334629998) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10256777044239291965446) (lf 954875276826345539) (lf 9076689888258703278118) (lf 10256777044239291965446)) (node (lf 94905178124558540946620442) (lf 7822230229749414133804) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 140754333843470) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 1153051256106614792) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 918828891647868972) (lf 9076897063737167347768) (lf 1351717)) (node (lf 581699) (lf 123156980039726) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 140748495478820) (lf 15906676901) (lf 15906676901)) (node (lf 3359055) (lf 1071934784022118414) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7305658333200028598407) (lf 112161125957708) (lf 107756703318048) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 864786796436258862) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843434573) (lf 963886874261880910) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 1130522267014070342) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 783713206178758790) (lf 1135001675037114412) (lf 7969876235535350530084) (lf 783713206178758790)) (node (lf 65424767508503) (lf 9297942726354516951070) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564384981) (lf 1130484879725854732) (lf 14564384981) (lf 14564384981)) (node (lf 1693418338862825528) (lf 74770012176392) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10134659209) (lf 138551552344142) (lf 101160438923312) (lf 10134659209)) (node (lf 9224227824150015983770) (lf 8855355984270085161004) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332555800657) (lf 738675561106538518) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244321) (lf 1098955282677366796) (lf 3244321) (lf 3244321))) (node (node (lf 100617059360903) (lf 954862086713409588) (lf 1071984262045827152) (lf 100617059360903)) (node (lf 15369674949) (lf 8265096207105371308084) (lf 15369674949) (lf 15369674949)) (node (lf 16040911047) (lf 1130533259983028262) (lf 16040911047) (lf 16040911047)) (node (lf 3408215) (lf 9076897040647423164430) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 738671705970737172) (lf 155653)) (node (lf 1035923583015338118) (lf 954863186225037366) (lf 1108015258624950352) (lf 1035923583015338118)) (node (lf 12027736550504854511682) (lf 9298167918430513791028) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 1130538757541249062) (lf 1908841) (lf 1908841))) (node (node (lf 1122439) (lf 116557896908867) (lf 135247849455648) (lf 1122439)) (node (lf 91277957943850287122169870) (lf 11678220334) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716473473078771788) (lf 1135024762163740750) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129454063665) (lf 1130534361642156102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731948684) (lf 918841538044854318) (lf 8707755005684329529380) (lf 9731948684)) (node (lf 93696104703966975552176150) (lf 8855247890182446678046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272277) (lf 137998104920076) (lf 15101272277) (lf 15101272277)) (node (lf 2056435) (lf 140746615422984) (lf 2056435) (lf 2056435))) (node (node (lf 14564139159) (lf 1080980466318344259) (lf 1107986671322202160) (lf 14564139159)) (node (lf 4094074925) (lf 1008900880974069804) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600452128) (lf 1130511268676403222) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3440941) (lf 9076626823570268815372) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3162467) (lf 6789140491931134230550) (lf 1597579)) (node (lf 3825508361) (lf 1135019265948090444) (lf 9076897090125446414440) (lf 3825508361)) (node (lf 15638143113) (lf 9298122883533751631926) (lf 15638143113) (lf 15638143113)) (node (lf 62129722466349) (lf 138004547862576) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1207006484530044938) (lf 105563585798208) (lf 1108013059601661984) (lf 1207006484530044938)) (node (lf 7583703087) (lf 1080969474155085888) (lf 7583703087) (lf 7583703087)) (node (lf 64327403610133) (lf 9298239994716249522262) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 138005219033168) (lf 16443662547) (lf 16443662547))) (node (node (lf 1243022085866012676) (lf 1008905279020490804) (lf 1153040262869221412) (lf 1243022085866012676)) (node (lf 9076653868811560468630) (lf 7896125284738862252062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1130537656284774412) (lf 1810635) (lf 1810635)) (node (lf 141304224686305) (lf 7969741112153366380552) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1269899) (lf 16912449603) (lf 1108004263508508720) (lf 1269899)) (node (lf 4362592303) (lf 98967723868206) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 118753161642011) (lf 1925349) (lf 1925349)) (node (lf 3359035) (lf 6051198666989325418510) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 140747555078166) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 1135030261064368224) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 8855392024062220468288) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 1044936279022436408) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835717) (lf 810734798842003486) (lf 8781397866791225835556) (lf 112711552835717)) (node (lf 1482805) (lf 1080980469271363668) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 1130494775062216712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461493) (lf 140754334580840) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108525670533) (lf 918839882200670272) (lf 972868784883105830) (lf 117108525670533)) (node (lf 516157) (lf 8855446048566051340318) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 1044920335231418382) (lf 8389402717) (lf 8389402717)) (node (lf 3449251) (lf 8707691939896383438856) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552459926) (lf 864777999537930270) (lf 1044936275599687736) (lf 999903581552459926)) (node (lf 11806208975238779502624) (lf 954858784151945262) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7047258181) (lf 90170356006948) (lf 7047258181) (lf 7047258181)) (node (lf 3162439) (lf 8560027918612425900046) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 1098968476816801824) (lf 4765048839)) (node (lf 130304812884133) (lf 783720903631814700) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097415308) (lf 8855392030659290234956) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131957436268774) (lf 1044942876092203076) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 96216999387275) (lf 918828887084204067) (lf 7305739405685070168100) (lf 96216999387275)) (node (lf 6936804533563976614036) (lf 774706002561171486) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 1130533257969762312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805122822326) (lf 7969624018563054534664) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 12282224791) (lf 1080976073842098252) (lf 1153040263003439142) (lf 12282224791)) (node (lf 2056381) (lf 7822239236948668891180) (lf 2056381) (lf 2056381)) (node (lf 6510338127) (lf 137998641790996) (lf 6510338127) (lf 6510338127)) (node (lf 3195157) (lf 6789140486433576091660) (lf 3195157) (lf 3195157))) (node (node (lf 125906229502117) (lf 1080958478233501740) (lf 972886377069412422) (lf 125906229502117)) (node (lf 1663171) (lf 7822284277342989189172) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 882796796832153638) (lf 7449944167) (lf 7449944167)) (node (lf 3178833) (lf 9002839848374808018958) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 8781388850795878055956) (lf 77978150488493595035746308)) (node (lf 3825524773) (lf 918839886764146752) (lf 9003056061838852423768) (lf 3825524773)) (node (lf 15503909063) (lf 7527136373262611120182) (lf 15503909063) (lf 15503909063)) (node (lf 131957033582820) (lf 138001057775664) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1187977) (lf 138549405024380) (lf 140749836845088) (lf 1187977)) (node (lf 105015105872015) (lf 12080873524) (lf 105015105872015) (lf 105015105872015)) (node (lf 7718215763) (lf 16107044942) (lf 7718215763) (lf 7718215763)) (node (lf 132507192107241) (lf 140754334302278) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675923) (lf 11678277678) (lf 972867685371740196) (lf 1543675923)) (node (lf 105015777091751) (lf 9297978755151535980574) (lf 105015777091751) (lf 105015777091751)) (node (lf 778333) (lf 1130511268005314572) (lf 778333) (lf 778333)) (node (lf 14020088513050675347516) (lf 7231862342004387381256) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14564139145) (lf 14227767363) (lf 972886377069330480) (lf 14564139145)) (node (lf 12953559213) (lf 7896161321232462676012) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 1044920335768289302) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359023) (lf 8707836057283482812428) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3195245) (lf 7969732112650693017622) (lf 1409359877)) (node (lf 7046897713) (lf 123154966773838) (lf 9076897092324469669996) (lf 7046897713)) (node (lf 1044953874094915720) (lf 138550679928886) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 139104396091627) (lf 138005084799024) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112709673787531) (lf 116558702215235) (lf 1108016358136594464) (lf 112709673787531)) (node (lf 62126769446957) (lf 954875281658249292) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632852) (lf 131956428636256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16309182643) (lf 1062968269717995608) (lf 16309182643) (lf 16309182643))) (node (node (lf 12147925139) (lf 12080930868) (lf 9076843009546522525732) (lf 12147925139)) (node (lf 4362543159) (lf 112160789856286) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 747682759824424974) (lf 1827019) (lf 1827019)) (node (lf 141304157569248) (lf 1153012773199069192) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 990878240020267148) (lf 95667981778990) (lf 1108013059601662000) (lf 990878240020267148)) (node (lf 4228243487) (lf 7527136368864564609070) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 138005084799008) (lf 1925351) (lf 1925351)) (node (lf 3375425) (lf 738668406630514702) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 9076861016248450646038) (lf 13221666949)) (node (lf 59926403964965) (lf 16912613500) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947140) (lf 9298122889031309770816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368015970476) (lf 1071957876786708536) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7527046280383705464964) (lf 954849988058832926) (lf 828752495148138532) (lf 7527046280383705464964)) (node (lf 93091568025196665124454420) (lf 1135024764311535702) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254343) (lf 1130504670667014152) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513849524) (lf 1130537662727225452) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47830836371475) (lf 1135012670153392192) (lf 1098969576328527910) (lf 47830836371475)) (node (lf 516147) (lf 138549069316126) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 1071941932995690510) (lf 15101305045) (lf 15101305045)) (node (lf 3211529) (lf 1062924286098538504) (lf 3211529) (lf 3211529))) (node (node (lf 158333969637406) (lf 1008893187614048286) (lf 9002983986652628320312) (lf 158333969637406)) (node (lf 141300197728441) (lf 7896161322331974303790) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 1130531060825522212) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 9076536752677232869390) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 86871082819614) (lf 828753594659684384) (lf 13355786375)) (node (lf 1062952877763674276) (lf 94568469610540) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028331806735) (lf 9298122895628379537484) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957436235950) (lf 1071964473856475204) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 96217938911371) (lf 107213927071788) (lf 8707691955289546227748) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 9297933719155262193694) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 1107970729612066824) (lf 1777753) (lf 1777753)) (node (lf 7986815065) (lf 6051171642093026263048) (lf 7986815065) (lf 7986815065))) (node (node (lf 14429905047) (lf 13691805772) (lf 9076861025044543668262) (lf 14429905047)) (node (lf 2056383) (lf 7822284272944942678060) (lf 2056383) (lf 2056383)) (node (lf 6375989279) (lf 137998642053140) (lf 6375989279) (lf 6375989279)) (node (lf 3359007) (lf 9002749775282748817420) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682161262724) (lf 918829991159496750) (lf 9076897071433748742214) (lf 1026919682161262724)) (node (lf 46734412128261) (lf 9298023803242437673012) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798663) (lf 91269867634726) (lf 7986798663) (lf 7986798663)) (node (lf 3375445) (lf 8781623034677966864398) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 9076861015148939018260) (lf 1335429)) (node (lf 3288653833) (lf 1008911879311720512) (lf 1153051261475323992) (lf 3288653833)) (node (lf 15637995717) (lf 9298023804341949300790) (lf 15637995717) (lf 15637995717)) (node (lf 15906726091) (lf 138001997414448) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 1335440) (lf 118753162035232) (lf 11476770955)) (node (lf 1071961176664260774) (lf 954863187030343734) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 117661971955796) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990184) (lf 129752774836304) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161191059) (lf 864790088998453300) (lf 1098968476817162276) (lf 14161191059)) (node (lf 135801968418983) (lf 7822284265248361283614) (lf 135801968418983) (lf 135801968418983)) (node (lf 761883) (lf 972862741059141644) (lf 761883) (lf 761883)) (node (lf 141304224719085) (lf 8707601867903835865096) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 972878684649324680) (lf 1080987063388209187) (lf 127550328799280) (lf 972878684649324680)) (node (lf 12685058205) (lf 8855401020266358947884) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668568) (lf 1130534358420930582) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391797) (lf 9003056020057410568204) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 9002749780780306956310) (lf 2483134469)) (node (lf 3154485291) (lf 1008922874427998292) (lf 1153055660998295662) (lf 3154485291)) (node (lf 7181279307) (lf 8855355995265201438784) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091621) (lf 17181925424) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86321394720901) (lf 131951865233475) (lf 747687701318516772) (lf 86321394720901)) (node (lf 3557187603) (lf 1135019266753396812) (lf 3557187603) (lf 3557187603)) (node (lf 119311307530437) (lf 1130480481410842632) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329415253) (lf 1130538760896692312) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117110136283283) (lf 918834384642531382) (lf 1153051257985663012) (lf 117110136283283)) (node (lf 4362543157) (lf 10603839518) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 828747553117241358) (lf 2056403) (lf 2056403)) (node (lf 141303352131776) (lf 972852292208689160) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1302559) (lf 10470162510) (lf 140753326932016) (lf 1302559)) (node (lf 12819292335) (lf 9298023799943902789678) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 747687708499165220) (lf 1990891) (lf 1990891)) (node (lf 3506497) (lf 1107963581577822222) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 90163174998048) (lf 1543577607)) (node (lf 59926403915789) (lf 864778000343236638) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 9298239982621621616704) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856700463) (lf 140749837656120) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1171471) (lf 13087522846) (lf 972867685371478052) (lf 1171471)) (node (lf 134702322573461) (lf 15033663584) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151174) (lf 1130512367248523272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896983) (lf 1099009161364930670) (lf 7986896983) (lf 7986896983))) (node (node (lf 10256632915856606773254) (lf 13087801408) (lf 8560118003799113007142) (lf 10256632915856606773254)) (node (lf 417835) (lf 6715425585324827770924) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 1130537656418992142) (lf 14832804045) (lf 14832804045)) (node (lf 3391755) (lf 9003056017858387312648) (lf 3391755) (lf 3391755))) (node (node (lf 1368227) (lf 810742500590780460) (lf 1153049060304551992) (lf 1368227)) (node (lf 140750441922744) (lf 117659421818926) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 1130534359360454692) (lf 15638241445) (lf 15638241445)) (node (lf 3440973) (lf 8560036925811680657422) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11208417415) (lf 98966986424372) (lf 1107976775717404704) (lf 11208417415)) (node (lf 1433647) (lf 1135001674567352364) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 123158993305676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946257) (lf 140754334285892) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 783705509597364358) (lf 1008913530458210348) (lf 1153022670682914852) (lf 783705509597364358)) (node (lf 31339772796951) (lf 783713201815928862) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510288981) (lf 698136016963354636) (lf 6510288981) (lf 6510288981)) (node (lf 7852597305) (lf 6051198663690790535176) (lf 7852597305) (lf 7852597305))) (node (node (lf 118208171532423) (lf 131948912164899) (lf 1153052357631524902) (lf 118208171532423)) (node (lf 1400987) (lf 7822338316140471222316) (lf 1400987) (lf 1400987)) (node (lf 123160269340830) (lf 1130533258775068692) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490079) (lf 828739301008605196) (lf 3490079) (lf 3490079))) (node (node (lf 3154436103) (lf 1080959577745129518) (lf 1098997064119550032) (lf 3154436103)) (node (lf 11953940565910645915652) (lf 112162266251316) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 1044926383417786406) (lf 15638257863) (lf 15638257863)) (node (lf 3490133) (lf 9076861011850404134926) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 891795194289324054) (lf 1335431)) (node (lf 7046750217) (lf 112159850348620) (lf 8781713156148537688168) (lf 7046750217)) (node (lf 15637995657) (lf 963870381587415094) (lf 15637995657) (lf 15637995657)) (node (lf 68726792478797) (lf 138003205521456) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7453250302387237781643) (lf 107212988186654) (lf 1071975465952673824) (lf 7453250302387237781643)) (node (lf 3288719405) (lf 918839887569453120) (lf 3288719405) (lf 3288719405)) (node (lf 64327135158341) (lf 9298239993616737894484) (lf 64327135158341) (lf 64327135158341)) (node (lf 1990771) (lf 134150821412944) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 954862082686738484) (lf 8707836070477622345764) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 9298023791147809767454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007699) (lf 1062934733606715404) (lf 1007699) (lf 1007699)) (node (lf 9445872513900345131196) (lf 747672308155727880) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 221195) (lf 15033983072) (lf 17180524592) (lf 221195)) (node (lf 16980091037) (lf 9298167914032467279916) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 10402267168) (lf 876647) (lf 876647)) (node (lf 3408183) (lf 1153052355886694412) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 828744798566744086) (lf 9463472261)) (node (lf 11611234443) (lf 1008923973939626070) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 963875879145553984) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091565) (lf 1130512370469748792) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112710479126669) (lf 1335452) (lf 747687703466000420) (lf 112710479126669)) (node (lf 12282388627) (lf 131951865233486) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 698140414741495816) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 1130534363923857512) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147925125) (lf 12214362166) (lf 1153056755543883812) (lf 12147925125)) (node (lf 12416639157) (lf 116558836432926) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956932425629850) (lf 1130511268139532302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 1098953083654111240) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614550798350) (lf 1278096) (lf 1108019656671526960) (lf 86441664369572614550798350)) (node (lf 35737953509409) (lf 7896125293534955274286) (lf 35737953509409) (lf 35737953509409)) (node (lf 1990819) (lf 828752501791981604) (lf 1990819) (lf 1990819)) (node (lf 3195205) (lf 7231862345302922264590) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 3441021) (lf 972867685371379744) (lf 2617368583)) (node (lf 90673421238057828838834188) (lf 963857192145567774) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990904631520952460) (lf 1080976068271784012) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110620845065368920025317422) (lf 107762542051396) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9961448981879698046982) (lf 810742495423397932) (lf 1098968476816900132) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 6420241643651337650206) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 1130522262853320712) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805928259798) (lf 1130538762775740532) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10671546515) (lf 954875284275494988) (lf 1044926379995037734) (lf 10671546515)) (node (lf 1564861) (lf 7896017206044386557996) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 738675560972320788) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 9003083039456151584776) (lf 3244303) (lf 3244303))) (node (node (lf 3557138469) (lf 94567664304172) (lf 1153055657374416952) (lf 3557138469)) (node (lf 614467) (lf 138550143057966) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 91269867372582) (lf 16443547845) (lf 16443547845)) (node (lf 3408207) (lf 1098956382188994574) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1122313) (lf 112159850332227) (lf 108856349163552) (lf 1122313)) (node (lf 61026049777679) (lf 918829991964803118) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192783) (lf 1080980466318344270) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 1044943975603830854) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 79724190736521) (lf 1135001672419401772) (lf 8560172045895129923620) (lf 79724190736521)) (node (lf 65424633258007) (lf 95668115193886) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384981) (lf 738675560435449868) (lf 14564384981) (lf 14564384981)) (node (lf 1693418338862694456) (lf 828737101985218568) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12416376981) (lf 639043) (lf 972878680487821360) (lf 12416376981)) (node (lf 1548349) (lf 9298077842039919706156) (lf 1548349) (lf 1548349)) (node (lf 53332287299617) (lf 747682760361295894) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 7969822179145682452492) (lf 3277089) (lf 3277089))) (node (node (lf 127005875364007) (lf 1135006071808557108) (lf 1099005860212703312) (lf 127005875364007)) (node (lf 14295801989) (lf 8855392017465150701620) (lf 14295801989) (lf 14295801989)) (node (lf 16040911015) (lf 1071947981182058534) (lf 16040911015) (lf 16040911015)) (node (lf 3424599) (lf 6051207677487115059220) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3342681) (lf 7305649324896429572116) (lf 286725)) (node (lf 1035927981061849222) (lf 1008906381753581622) (lf 140753326932048) (lf 1035927981061849222)) (node (lf 12027664488512300269574) (lf 123157382692916) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 925801) (lf 140748629696550) (lf 925801) (lf 925801))) (node (node (lf 9731907717) (lf 117660831580246) (lf 17180262432) (lf 9731907717)) (node (lf 91277957943850287122137102) (lf 98966516121652) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513271053890756686) (lf 14362001486) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577312605488510795824) (lf 1098987171132375110) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731948680) (lf 107214061289518) (lf 8781541981979301953572) (lf 9731948680)) (node (lf 93696104730989123407757334) (lf 9297969747952281223198) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272277) (lf 828747552983023628) (lf 15101272277) (lf 15101272277)) (node (lf 2056427) (lf 6125057697579801018376) (lf 2056427) (lf 2056427))) (node (node (lf 12416360585) (lf 1135023665269669972) (lf 140749836845104) (lf 12416360585)) (node (lf 8389107765) (lf 1080958476085739564) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738332016672) (lf 891797948437413910) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3457325) (lf 972854491232206860) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 7231862349700968775702) (lf 7158066364012550996100)) (node (lf 7046897701) (lf 13691387980) (lf 1153055660595642472) (lf 7046897701)) (node (lf 127557845958852) (lf 117659958689846) (lf 127557845958852) (lf 127557845958852)) (node (lf 68726792233005) (lf 130852286480432) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1207006484530044932) (lf 112163273539660) (lf 140753058463776) (lf 1207006484530044932)) (node (lf 62126769446959) (lf 1135012669683630144) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135043605) (lf 131955757547606) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 17181139024) (lf 16443662515) (lf 16443662515))) (node (node (lf 1243039678052057092) (lf 1135006073083625524) (lf 8707908128071660404772) (lf 1243039678052057092)) (node (lf 1515577) (lf 8265060166213724373022) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 1130538755796418572) (lf 2056413) (lf 2056413)) (node (lf 141304224686273) (lf 8560036922513145774088) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 103914386137229) (lf 16913031292) (lf 140751984590896) (lf 103914386137229)) (node (lf 4362592287) (lf 7822239238048180518958) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 118755510911008) (lf 1990885) (lf 1990885)) (node (lf 3391803) (lf 9002677718788222386190) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 891795194960723990) (lf 11074117765)) (node (lf 1417261) (lf 15033565280) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 9298113881832055013440) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167116) (lf 1130531062167699512) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552966797) (lf 918821190502998046) (lf 9002758795676143108132) (lf 112711552966797)) (node (lf 29140480991253) (lf 1135023664799907924) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 85221278351368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 1071986464089030764) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136348821) (lf 954868685058244672) (lf 1044926379994775590) (lf 117110136348821)) (node (lf 499755) (lf 123155906297886) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 1130531059349127182) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 1153022668803866632) (lf 3482023) (lf 3482023))) (node (node (lf 999903581552459918) (lf 918821195066474526) (lf 1071957873766563896) (lf 999903581552459918)) (node (lf 11806208975238511067168) (lf 963865983540903982) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7852630117) (lf 137999715794980) (lf 7852630117) (lf 7852630117)) (node (lf 3211591) (lf 8707601871202370748430) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 116561319460899) (lf 1107975676205760544) (lf 9597689991)) (node (lf 130303739076749) (lf 819749700650844204) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523139655) (lf 9298113888429124780108) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080995317913796782) (lf 1130531062973005892) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 87420906365063) (lf 918828892922937388) (lf 828752496758816804) (lf 87420906365063)) (node (lf 9002857885867424759972) (lf 7822194193255813709854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 1071941932593037320) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913385) (lf 8559919828922833928200) (lf 7986913385) (lf 7986913385))) (node (node (lf 14429708439) (lf 1135019264605519939) (lf 8707908129171172032550) (lf 14429708439)) (node (lf 1564851) (lf 9297978762848117375020) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 891797948303196180) (lf 6510338079) (lf 6510338079)) (node (lf 3162391) (lf 738667310071709708) (lf 3162391) (lf 3162391))) (node (node (lf 810742502000967812) (lf 1135001673762045996) (lf 1107994367903793222) (lf 810742502000967812)) (node (lf 1728707) (lf 7896071253637961613364) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1130511269750145062) (lf 7047274567) (lf 7047274567)) (node (lf 3211601) (lf 9076626824669780443150) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3473755) (lf 9002749779680795328532) (lf 1106053)) (node (lf 2617548809) (lf 105562780581952) (lf 9076843038133824847960) (lf 2617548809)) (node (lf 14430036103) (lf 7822284278442500816950) (lf 14430036103) (lf 14430036103)) (node (lf 1925227) (lf 107762541953072) (lf 1925227) (lf 1925227))) (node (node (lf 1006739467) (lf 138548129792067) (lf 1107993268392067104) (lf 1006739467)) (node (lf 131404458746023) (lf 864791194482769974) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 16912449614) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363565) (lf 138003205521488) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5570224147) (lf 11677491246) (lf 1044925280483409956) (lf 5570224147)) (node (lf 101717107859607) (lf 100066161770526) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 891797947766325260) (lf 761939) (lf 761939)) (node (lf 14020088513050675216444) (lf 738665111048454152) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 101165137297544) (lf 14228676692) (lf 1107994367903711280) (lf 101165137297544)) (node (lf 12953559197) (lf 8855392013067104190508) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095064) (lf 1130531059885998102) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506479) (lf 9002983962463372509196) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 8560027923010472411158) (lf 2483101701)) (node (lf 7046832137) (lf 131951059927118) (lf 1153055660864077932) (lf 7046832137)) (node (lf 127557845958792) (lf 918839882334961728) (lf 127557845958792) (lf 127557845958792)) (node (lf 132507057873101) (lf 135250333057072) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95118293049483) (lf 116561320050772) (lf 1108019656671526944) (lf 95118293049483)) (node (lf 7583834161) (lf 963882480913006668) (lf 7583834161) (lf 7583834161)) (node (lf 102762974708232082422267924) (lf 138553498501216) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9224480056519836713138) (lf 1130533263338471512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408787) (lf 12080144436) (lf 1153049058962374692) (lf 14295408787)) (node (lf 4362543159) (lf 954849988058923038) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 1130494775464869902) (lf 2056415) (lf 2056415)) (node (lf 141304157569216) (lf 828737101985349640) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 990895282651873428) (lf 100066028290102) (lf 140753058463792) (lf 990895282651873428)) (node (lf 12953575607) (lf 864786791201767470) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 135250333057056) (lf 1990887) (lf 1990887)) (node (lf 3408193) (lf 747675606019473422) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 9076897045045469675542) (lf 13221798021)) (node (lf 26941055082509) (lf 774706007795662878) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 117660629778496) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 1130534360702631992) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046286980976582794) (lf 1008893184392585246) (lf 882795691481890852) (lf 7527046286980976582794)) (node (lf 93091568025198314593222676) (lf 14362574934) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106488855) (lf 882790748243132424) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 1108015261108060268) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650327047) (lf 1135012667535679552) (lf 1107976775717486630) (lf 30238650327047)) (node (lf 516139) (lf 7084333445201925619756) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 1071934784895041550) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 1071931485487497224) (lf 3227913) (lf 3227913))) (node (node (lf 1297089473536073758) (lf 1134993977180651550) (lf 9076770962947600744504) (lf 1297089473536073758)) (node (lf 106115624304824) (lf 8855392014166615818286) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906709733) (lf 1062939682415673380) (lf 15906709733) (lf 15906709733)) (node (lf 3342663) (lf 1153011674090078222) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134610055) (lf 94568939913260) (lf 972868784883023904) (lf 10134610055)) (node (lf 1062944631225090188) (lf 954857689472204844) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197556295) (lf 117661435084876) (lf 61028197556295) (lf 61028197556295)) (node (lf 131407344877742) (lf 1130534361507938372) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938911367) (lf 954857684640227372) (lf 8781478931584518651940) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 94568603549726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 1130538755527983112) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986815033) (lf 6124958618387998687240) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615985488019) (lf 116561319460942) (lf 1153051258119880742) (lf 100615985488019)) (node (lf 1466539) (lf 7896071249239915102252) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 1044920335634071572) (lf 15101321431) (lf 15101321431)) (node (lf 3408159) (lf 8560036924712169029644) (lf 3408159) (lf 3408159))) (node (node (lf 8412526040113556504708) (lf 95667175931950) (lf 1044953867785797712) (lf 8412526040113556504708)) (node (lf 11953940565911115702338) (lf 105565196386356) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6912794663) (lf 137999850012710) (lf 6912794663) (lf 6912794663)) (node (lf 3391829) (lf 9002983963562884136974) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1153051256911921172) (lf 1597573)) (node (lf 7046832167) (lf 1080969473349779520) (lf 9076870059731589120088) (lf 7046832167)) (node (lf 13356277897) (lf 105565330604086) (lf 13356277897) (lf 13356277897)) (node (lf 15906726059) (lf 10402529328) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 1179715) (lf 130849266335776) (lf 13624254603)) (node (lf 1071952929991475342) (lf 963870386285101110) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8929188018558074372242) (lf 8855446078252865290324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753663541484) (lf 138004547862608) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013723795) (lf 918833290969448500) (lf 1107975676206120996) (lf 12013723795)) (node (lf 135802505322663) (lf 7896071241543333707806) (lf 135802505322663) (lf 135802505322663)) (node (lf 778323) (lf 1130522263121756172) (lf 778323) (lf 778323)) (node (lf 141304224719069) (lf 9002749773083725561864) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 118759605059720) (lf 1135030262339436640) (lf 129749620490288) (lf 118759605059720)) (node (lf 16980091061) (lf 9298122878036193493036) (lf 16980091061) (lf 16980091061)) (node (lf 140752589652184) (lf 1130537656955863062) (lf 140752589652184) (lf 140752589652184)) (node (lf 3424565) (lf 9076842996352382992396) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 9076536757075279380502) (lf 4630618117)) (node (lf 3154468875) (lf 1080980468466057300) (lf 1153056760509939822) (lf 3154468875)) (node (lf 5167996939) (lf 9298077853035035983936) (lf 5167996939) (lf 5167996939)) (node (lf 132507057823949) (lf 882806692436803640) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95117487743109) (lf 131954482839664) (lf 6789149506826970382372) (lf 95117487743109)) (node (lf 7717953587) (lf 13691486284) (lf 7717953587) (lf 7717953587)) (node (lf 134704738771141) (lf 698136016694919176) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566549) (lf 1062977065811017832) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537312389) (lf 954863182198366262) (lf 9076870031144286797860) (lf 10537312389)) (node (lf 466997) (lf 7896161313535881281566) (lf 466997) (lf 466997)) (node (lf 1728667) (lf 1130504671069667342) (lf 1728667) (lf 1728667)) (node (lf 1157563658807279808) (lf 1044909887320358920) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 18144022421519) (lf 116558702706772) (lf 1099009158747635760) (lf 18144022421519)) (node (lf 12819292319) (lf 105564793733166) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 1130494776941264932) (lf 1925315) (lf 1925315)) (node (lf 3522881) (lf 6125057700878335901710) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 828752495148040224) (lf 2617319431)) (node (lf 90671650296583557193433100) (lf 918821195871780894) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629957) (lf 131954281152576) (lf 130306960629957) (lf 130306960629957)) (node (lf 61030076637231) (lf 891820488761327684) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 25840603750411) (lf 783720904101576748) (lf 1044925280483147812) (lf 25840603750411)) (node (lf 103916265447589) (lf 1135039057962696816) (lf 103916265447589) (lf 103916265447589)) (node (lf 103366625961301253300994070) (lf 85221278613512) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986798679) (lf 1130537662861443182) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777031044682629126) (lf 112161125417036) (lf 8707691956389057855526) (lf 10256777031044682629126)) (node (lf 1007667) (lf 7527082324569524437036) (lf 1007667) (lf 1007667)) (node (lf 16980353237) (lf 1130538755930636302) (lf 16980353237) (lf 16980353237)) (node (lf 3195149) (lf 1153049057083326472) (lf 3195149) (lf 3195149))) (node (node (lf 1400995) (lf 819749699845537836) (lf 9076861034940148318264) (lf 1400995)) (node (lf 140750441906360) (lf 8855446057362144362542) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 1130537657895387172) (lf 16443613413) (lf 16443613413)) (node (lf 3457357) (lf 828740400520232974) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355901063) (lf 98965710725172) (lf 140748628738080) (lf 13355901063)) (node (lf 26941189316623) (lf 11544002604) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 131955086458956) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946225) (lf 108862053679174) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 783713206245908618) (lf 1080958476085649452) (lf 7305793448880598712356) (lf 783713206245908618)) (node (lf 31339772698647) (lf 7822203200455068467230) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549291054346977364) (lf 1130481581190922252) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 7852466233) (lf 738665108095631368) (lf 7852466233) (lf 7852466233))) (node (node (lf 118209782210711) (lf 131954482479182) (lf 9076897053841562697766) (lf 118209782210711)) (node (lf 2056363) (lf 7896125292435443646508) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 1071941933398343700) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 76971183046668) (lf 3522847) (lf 3522847))) (node (node (lf 6912598055) (lf 11678122030) (lf 1108004263508508752) (lf 6912598055)) (node (lf 14295867589) (lf 12080234548) (lf 14295867589) (lf 14295867589)) (node (lf 15638257831) (lf 1130531060959739942) (lf 15638257831) (lf 15638257831)) (node (lf 3539285) (lf 9003083042754686468110) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1107967979624333334) (lf 1597575)) (node (lf 3825606693) (lf 954875280852942924) (lf 9076861061328427384936) (lf 3825606693)) (node (lf 15638143173) (lf 12214452278) (lf 15638143173) (lf 15638143173)) (node (lf 68726792478765) (lf 127553751547952) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155085) (lf 107214464581684) (lf 1098997064119549984) (lf 1155085)) (node (lf 35737416622125) (lf 105563585888320) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 131955623329876) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913395) (lf 134148673929296) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 954870335466537012) (lf 8781623046772594769956) (lf 1220629)) (node (lf 9076653869361651925142) (lf 105563719991326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 1130533258238197772) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345000124) (lf 6789149491433807593480) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286299) (lf 16107044931) (lf 1044953867785797680) (lf 1286299)) (node (lf 9298023808193998979228) (lf 123156845821996) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 843811) (lf 101165472088096) (lf 843811) (lf 843811)) (node (lf 3424567) (lf 9076897039547911536652) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 891795194289455126) (lf 10000343173)) (node (lf 15772000427) (lf 1080981567977685078) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 1135012667535769664) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 101165472284728) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552868493) (lf 1278019) (lf 7969741127546529169444) (lf 112711552868493)) (node (lf 16308953267) (lf 138548935098446) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406084) (lf 85221278220296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576181) (lf 1130537662458789992) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295408773) (lf 13087719478) (lf 828753594659766310) (lf 14295408773)) (node (lf 12953526455) (lf 8855401012569777553438) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 1130512367651176462) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 140746615554056) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572064459407374) (lf 774706006990356510) (lf 140753863868464) (lf 86441664369572064459407374)) (node (lf 96716463925156082222497824) (lf 8265060175009817395246) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8929278100447367282850) (lf 882795697320525860) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227973) (lf 7305649321597894688782) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764852231) (lf 3473789) (lf 1044925280483049504) (lf 4764852231)) (node (lf 130303739125925) (lf 1080950782457413662) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 13690847308) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503521126143398363182) (lf 107760394567748) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 9961593105863866925062) (lf 819749694678155308) (lf 1107975676205858852) (lf 9961593105863866925062)) (node (lf 134702591025301) (lf 6715389548831227346974) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 1044920334828765192) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928259766) (lf 140753863868443) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12282159251) (lf 963882476215304259) (lf 1071947978161913894) (lf 12282159251)) (node (lf 1548467) (lf 9297969755648862617644) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 747682760227078164) (lf 16980353181) (lf 16980353181)) (node (lf 3260687) (lf 9076897037348888281096) (lf 3260687) (lf 3260687))) (node (node (lf 29140078338053) (lf 954857688666898476) (lf 972885277557784644) (lf 29140078338053)) (node (lf 680003) (lf 100067638165556) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 137999849750566) (lf 16443547813) (lf 16443547813)) (node (lf 3457359) (lf 140747018207246) (lf 3457359) (lf 3457359)))) (node (node (node (lf 145136138895364) (lf 112163273441356) (lf 118753161773088) (lf 145136138895364)) (node (lf 91276186993368266130636814) (lf 95667981238318) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192781) (lf 1135023662652096590) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 1130531063107223622) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724123619464) (lf 11544059948) (lf 891802891542118436) (lf 79724123619464)) (node (lf 65424633159703) (lf 7084360459103108497438) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272279) (lf 747682759690207244) (lf 15101272279) (lf 15101272279)) (node (lf 1693417238545760312) (lf 972852292208558088) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 14563860629) (lf 1597518) (lf 1044936275599491120) (lf 14563860629)) (node (lf 4362575925) (lf 112161729380396) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 85222217875478) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162407) (lf 8560117989505461846028) (lf 3162407) (lf 3162407))) (node (node (lf 127005875298439) (lf 12080775220) (lf 140753058463824) (lf 127005875298439)) (node (lf 117111747289221) (lf 9298113875234985246772) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 1130534359494672422) (lf 16577781959) (lf 16577781959)) (node (lf 3490135) (lf 738671705165398036) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p33125 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18323aac5f7259102463aa8090a6b700c49ad535d8be219ba9adc41f21f14d66889869122314d5e1ed85ed099a102a9aac52d08b54d4e2da866ea6a30f642e584a107e913a69658fc089cf139c29584e8a69f13f424784e4a69b1a8c2ee85bea697128c1fa534786464d1c0ac534987b6102c0ab934785de1f2a191c5ed09a6102a190c32106ce0c8a9a2c03d01fa4c8a9a1c05b036e055a9a0c8450eb90bbe41b876a85d70bbc1af82eaa67f15342b7858e8ff301e43fc533d82ce15cc272533b82761564261533987060dfc1c08b5ea66f4cdc99c905f044a422299cc2290462415a99bcf011dfa089c77b533583a6011c0f346d1874e159c96846cd8a9a14142c746518da2169c366464d8ca2169432653338aa21c942c9533190be1e1e4208786a65f1ae435d8c46a65b1cbc2ca478b90c649643dc878aa65708d414253298bc207ba333c6130ccd4c9e35186caa64b1a8c2ee86caa38b15443974f83876a0c6a7bfd1c51efa3e0c7bf51fd8b4647be2d28666a393176422c8650a38b47147c786f51f15471637c86f71f293e0e3798f82a387470c8fe91ef0dee47128e1d1c923ea1bd48e151c98df21bcc8e4532381260332990c7030e611b9635186ce8dc31b842d786e4a637465c8cc8673232904ce099931aa63f0ec4953531d873209b22cbc3e10a9a153c20045958b2e14842ca479f909a1e7a98dc559078d06c60cf81b0a63315c42c753178126032a98ac1a5033e032a965c09301e5467e965919ea627075c11e8026a6231b9c74e530f8be21992986c27713d54c2e1d883cea61300742df51db8bde10261ed8408a39f476c37a86f3239d476e8ed86f924314c1e1ed806508154c1615c837aa3971bac37491caa60707542fe85bea60317f4035820493fb09dc4f749fba60227f435b89faa6031ae435d8a38a5ff21543a652fda5c21f9297dc7c510a61d2a97cc01b004203ca97bce2d0dce38c297acea125e71b9c75252f184760a4a977c4a925db21743f8c84d0fe11aa62df87050d5214f2975c5f10c194ba61d283c09097217437e87458e8a212a973c3830e194b962a2870aa5c70f641f9440587b61012970c8530f89420684092e120e2082c82f52e18446085c8295081a0aa4204108906aa5bb14a429d845c8e1b1c04386470b8e021c2a927c701070e1c32169c2d30d1e175c38a872d24e6493a96dc70525b5493e28286c885a71a3c2eb87150c92191c397872d071a153c96e858f04c214bc29880f924e6493c93586cb05a60dea96fc3d90b8a0fca96ec72f071a03e4939924f24d608ec36582dd04d54b6e352853ca5b31b1c38f41c98866150c22740d382ce15cc0e440cf819e0044069466d876e19b2968d2d10b054b5e0cd83ad01b606f295fc3a5257d4b561c486270e214b4e2c292d1878a4b3e40f88210f6907160d081c48d0f152c3108686a59b1364962c7fd0ee11c862ad872087af074c02085df05ba07b21eac3d706ba0f5239fc00d0e7e1cf2208c07707c6137c2ff8410a35b137c962519fa33e45fc37891aca5974b2c8be86ef23494b2e37c86ed23094b260ea830f040d4aee39f92baa58f17dc10352c586321b8a961c5d10c194b0615f837aa57f0e0c1e252bd87c2074c027802688af176422b84009067214c4194d4d9aa2353429e52bb8eca04923e0c8150f811b8e35186e2a573044c1bd409d834a0272402c83710094ade2fd860305294abe01081788edb4abc3b647738e8e1dca95ac6130cc94ace300820684130754104523f8aa648fa958c399035d1f6e3ed92af90ca205a956c1450266009a955c12f027e009a954c5b50d954a9e11d8298835f15640d752a58aaa1302951c5ff25430f8c208529fa516161294ec3e30c061042943c19f250d4a6e0ea860304114a661c783d2a52f1efc3acc8450eb14a561c883d2a50b067c942529390ca1f6a417c845105d4a4635186c88f33153c22e47498e921e62947c7030e414a3642a87bc8ff3180c10347df90ca1fe23a3c7470fbd1e0e42d8782a517216440c52898ff2219442b47fd8e8a1ff23ffc7ff10421e8293ec19f24f94a1e2ae9285871e06c2941c55b08c54a061c6926690071ef442a8802a4831574920527d8abe49f293fc1a1034a03ca93ec39d036149ee35c83870e1d49e630381dd21ad49de11d8294a4eb168c36f52738b5e16d433252718b461694332526f8c36499a936c5f90dbd20fe3a3883ea4d70e341e752438682490a934c1d703b20dea933c23b04e14996381839b0c8a1c8a344c6070d11498e1d18824a4c3494c1e1525fa4a60f0292ec7af0f2b216c3ca525b89e2122c25652598c46096a92bc2b904760e4c1bd52558e020cd435c83c10e1a494e42c87aea4a30e5409c83c6904b0acc181477f82820662336c1a102ca0712335c8530efd03e633585ad0cd903de07b801901f11ede3a487b68f231d243c8473b8e7620942d0524f87621cba3c6c8650f1949360888026838f06840e3483d891e130a343c6870e2220f442cc85b10b1492e3d6924990ca1db23bac8210ee9491e04f8270863b0d7c18e52458a2211d2921c38b079d49060cf80c7247f0e640d8523d88fa15942c243c98b6a16941ce855f078e06bc39181390d9d06be0cf813b035d0f1e0cf81ae868b0f241a283c68b13066c2b383a70375161e2c4850d0b0d48ee30c83750a79) (ReplayFast.packedGroup 6 0x202643288088f3721943cd477d906e1df23f4c8450fd11dee422877a8eaf21543ab473990a61ce22d0c8290b41147e409851e901b203428f480b901e147a404c8090a3d1ea6408851e8f4f202c28f435b8f520d6a3a0c7a706b500363a0800c8e731ce400647438e860032994c5ef00ca11ac2045115833e44520abc05f02ad13e627c933ea603074c99452d783aa4c028edc06523b5034e0d080d28e431c0c39052c78ada4b5a935c3b124d5115e1f08456a47f067c91f411d83460472357c7050d5d09160eb8244840b0754102420383aa080a21ec3e5087916260e585888357067c0d541ad833e06b20d9c19f036507be0e981ee83db074c0f641e983a607a20f5c1d303d508060ea820088030f8420046198e0e186238fc7030e3d1c76381871c85870764161449787ce125a0f3c1d303cd070e0d081c2838306840e047238e061c8a18cc07506311d5603a8754a53701e494d52658ab64992959c05f00ca3eda92bc29101f1166e0ae802684e7166c32e426f84de0d84139476b8ed620dc3af511780da4a82869c039258d0a2e1da9256840f01ac0ea93010bfa0a2c1478206a17b01ac7874207840e20d6184837a800b20d485e90d3000944362fc935324d9439e2fc86dca1a7085c8694835a1ce001441a806b1e1e445c8868835031a439a18cc1d506324aca873d0e7000a08b4869535983aa0c443008202a21b1bb48864f0f83aa3c3a9a5c4a9268f20643f7c85b0fdd4b1e1ec85c52695416e1ed905a8dc7180418886e2a22301e494e43f587b20fd2887c39706f543fe18986e0906b20d486950f98bae4d9a815c1d52055416e267840a8ff3075418887f8a0570c3c3fc500980e64a827e0c6a30bba4dd2787c60126d920d641a8f0e9b8b1a8c30086dc906b08bc002482d8aaa130a3d2c85510591d6e429875a8ecf211441a475d84a61724225937c8217008407d40d990ca1e941ad4005821600140368f0f00f24de2002c10b221e43fc002806b217a019c7e090d304ee17bc034902b20b61094005910c800b443c0858005217a4ddc78740058eba014c00e807500e23f0481585f71e1e43fc06c936920563c3c7e080d9221a17dc82d8107000a0bc4101827526b2002a002d02b1f82416c0db8dc5000a445c188820313860ee40e040d9a6b6062c804810d00fe036426584d3222e0c44370475d8eba01ac85e937121cd1d962e7873d8c261a34325459f85e205520abc5eb08e2102206cc74b10a61d9c3a987ab0f9e1d3442a873d07b6102c0ab84070b3e0364006475da1ce4dcc78741278d461b7a085c10b1e1e443c20e812689d307543fc44c983aa4b1a262c4c50a46132225dc38d04d5049e887810b1e1e12ec212842321f20604886810b1e1e43fc81584e90bde133c1ed806308161f1c42a8765030e402408680390946049a274d0ff221a40ac2678063221e042c78783db217a07542fb8207030e0bc41889009222e04349a340dd8ba21a44975400b80be0f6c26781b708164d243e4800b108a1d7406e44bba1ce12ec2e084250846443487c85c909d244429c3c4092707037c88cd3410f9113a63789119222e1a4c7b344bba1ce12ec81584e9270544562ac81aca22717447b3c5f30c1913a6212910d03aa17dc88982068977439c9c190ff00c613a487383db03aa17dc2118207040a43e41788425221a133c9c09009011a44341da85f720b6434c1de90f91ece0cdc37b86f1222a445c88c85d10d4612ec3068693222211942258a0d248627e29c2c60d0b7e090c330829889d3439c2749383a17a4dc610990d289d3439c0ea85f7040e109488684e92056444e18c937089d343fc212910d0bee07541028275040e0bc4873808d099e018c1ed86f7222a44642e8860d0ce21a4c3489111222617ac308840b0f9a1f2c40a883710721dac32e815b08e206d427453598bd64d629c0c039094604341fa81590f764dfe429876689730b7c25c86cea6fb184431553698c1a4d962e984289b8f04340ac41a78b6216cc013410ba21e042c9bc85c103aa17dc103860d05e2069c88b937321ce4b248158dc721f217249b291109b8f107c20a910d000a43fa0d3c5f7034d209e02c93568dcb1a9c1bd410b8216443a002c5ed0009042e08586e50bee4de23e2c855104e1682372c5cf26d10fce0ea820682174de43e2937d07e6445c20a90f9221a17d41f1911103aa081c102937105e20ed487392c9061240ac268810a87e7105487c8031221a0fcc85e80570432439c97f86e48f7b1d3403f43f38bea069e0ea937f040d042e02a8dc71b8a0f64018807f0e9a1d2c42a88530f7a1d9c9a883f307ea056488a844b0932128c0858f672012011416f8027029202540d3837aa6ff0c449bf52ffa5fe01fa9bfd37321cd4df620c87c4a6f71f3432e881510711f1687f937321ce1f149bcd0bd26ef08548695375897a0b7c367400580b20f6c267800508151f1602c83db03aa17dc964820720560bc418891170646134c002c7c50f96214c41b874b0ed601fc0028158a6e708ac86953718de2445a9b7c2790cb94db61888206a6d71a3495a5369a6ca18329b3c6a30e2a1b229b2c69322311b961ec803107ea4d4425186e5222a0b7c804536384860dea97fd2ff0f791c5e01893508dcb00c41fa9351093244542e886e4897712ec38b86c8a6c31a8c36e535f8ce2)) (q (ReplayFast.packedGroup 6 0x14342805d00d6106c30193c320ba4184874902b217a40b4274820522460c3413a86e720b24484892875b0fca120c21f8445223a0b4c2eb87150532090c11d864ea0c31bbc37a912326c244823bdc05d20c23f2c881842309da02343bd86f70de244249cc910a8ef743943aa81870ef5418602e86051f964dd437690bd221540a69c79028a0b3016c9cf5037a06e440c2129100a06f106c20e911a9f933f2482f4fc780ba01ac7e350218df21bb486690bd21bd403622088089f970174035929c9f934f6c37690bd20cd3f1e94e90d080bb01747db8fc71f863ee4212900c9f8f001402e8fb71f7240847df8fc90bde4acc7d6857d269a214c7e58fc508463ef48078fc7088a172424487e70fca4a3497083ef09e2102a7e5c6ed0de63f2a7e4c6850d0619f47e28fc7201e3f22810cfb9083a403610b8fc4a00f1a0c33e9007201a403c0db9060a01b403c8185007a0c606dc8194ffda71a49ea426c5c9011e00dc12980a3252e4b8a41bc54d0d9a14ac26045e9a4e24baa02ec08d000a01742f48425083a42fc85d846b1456133c26690212192060485b86f72732431a2f4c05d000a023486085e908d6017c2f384090f921fa49d6900d254517a602e90bb21a6106c20b93792172060441b405d800a023402e884d031a06040c385e9083a108c3bd846b26521f249a093b7000a4ca43e487e90f8e4a342358ffc8ef7001481493772202434482c900721ee06dc25180392736441c8079105088a0fc49c6877aa01f17c49b5477b89120fc415787bf0ef6073a2f4c84d030e06040468005206e17a48075037909a063481b90d5042e446a81bc84d030220dc9ec90fd042e433a426c005011a2114212841d08464d4c2359329206e1f243f4884d277615f486a821321d14eee82a821320ad213600293d71456121c2228671109a084c33e90ed10b643ba426c84d27a243629dbd0d520ba40b413b939f836e038281bd0cf0426438a813c6ef0dea3f2e7e58fcc9ffb00149ef84870ce228ac26793a11ffa17cc813860ca06b40d481b5379a1824f7485f5375a6f2440a9b6c44525bd4a8e235808d201e42fc9b681892735403e046846b201e06240c6939f2735403e88d905d205a06dc10d900f21d1434e85d841b217d4046808841b27794046880841721f540360c1818126e920de00284ed07d2109c0368837011a4034860936d0df242dc807c187273520de23693b725421bb42ff8836a01b023427683e9084e01b480693712736061c951500da01a1bcc376906727764192806c6f30dda1be402e80050afa181c24387e70fca4a343ad90d3201a061c92c90f126d24ec4070827d21dd403602e8ffd201e40440db93b101c209f480648378bf644da2f4c00526521f243f484030bd211ac41b93ad800a4f7c9d64837a05e4dc480584cf021a20da9efc4f314554f7637c90b6a7b7417c37c9056a7b3001420b910320b240a437c86ed0de606dc872910b22123f049d89107011a4e6a9ebd1db25fa12029eac4a307e14f4e01c808f088e02829e8c5f3279f173c30653cd899e28aa9e5c5c125d54f263f48488a78f0d840d85035a0664ec481a53c58bb210029e1c46d254217ec88f53c18bf64a829dfc54d09814ef621090f6a77717fc9b052a3a54649627e5d3b11f954ee62a7845aa76f11b495085fb22514ed697e8482a76704d408e527b806e49ea9d8c6a321cd4ebe2e583f4a75b181c24353aba1aa134486f47eb86ba0c92242c68309091d8629685928bd317a42f79102890b038424287610fd54ea60e083b7077208029d3c38f078d4e961d981c0a04f174c2e89027206a4d4601c9350a747134c89153a1a05a133481b539fa6d24dc410d936ca7134e2482c539d857604729cdc9c90382070c1ae8521078e26d29ccc5f326c14e5e15e811c908b211487590b7042e43329cac59925c54e4e260853308b94e46296858ea71f133c268910aa71b1fa43df538b8ae2070a9c4d05d099e40629bcc6f921c94dde880857d20b14dd6874911b043642fa883c46d08d6441a92cd25921e61bb48755373887602726e1cdc11b8614f29b8d02f036e417a9b6d021036e414a9b4d025036e415a9b3c44725c54d6e971859908114d4e85d90e50426434299fc671267d4d3696a91daa693179c204533f8fd2121a96cc5e70d0a102496ad2fd090d4ad6342867d225149ee22392dea4b31bc492c52638d0a1a0c893484d909a435292cc6f9225948ee0548026a3971cac1ea48658ae2071a42dc5f1256921562a981ac90a711ac2348fc8909b133486f4845908a435c10990c0908b086c11690b4908317f4102483780c64d22368c1cb0da11a1e380868685a7184c16948298e0e48ea1e4c707079120861c492588ebb19dc3ae481f87c24d32191c3db0645205637391ca90271c0496a48118e064b620e4c479039106f60cd81bc8e271c0438943ef87b20fba1f8c3d907e1203e1949262837f066c0df41bb833606ea0dcc19b037107e60e881f888170f6c20547b98e0249ea387c7010e1d101e1ed84068e231c0438847a38f721e8a3bbc7b90eed1ea641087a88feb208440f47e190421fd23ecc8210fc11eae41087d88ec31eac3b047538f561d4a3a1c8150e851f3640a87cc8faf21043eb4797909a1e5a3c0c84d0f011e9e42d87a68e83216c3a0409190b602423e9c85b0fa5) (ReplayFast.packedGroup 6 0x3b447678263226601040c091d7045a084c17742638446082c10f921f22da1d548eb400d877a47a400687688067098c0f3400d877a47a4036800d09961dac40f400d801a1dac8b6400d877a47a4036904d00663fd402d800d1f3600f4909841723c60f642e284e905e24e042cf9014877b00cc909904d1fea1df49024033a09a484c8d983bd22da018423291e9099e17bc20587c7251a084c8eb8187202a082c0199133243e0f5c211922d26a2478a232d1b3083a085c90f43bd80ce00347cd803d0126484c8d981d5051e48a41de91e907c6105c20e860309d2009c8f1921f0d2a08141da82bd0cf60c7c0c39015023a128c2498a36877b019c1479229001a3e6c01e8093209a484c7688ecf00c6133c2f5840b0f8e4a34019921f08461cfc2fb91e3226608142e6803b25c60a2421f80cd263a4c5a006c00d1fea019c04f91b3077a47a420b841d23c6487c902845f0d0a111c5118695042e0a3c8b643bda426413420184cf09ce0ef4019921e877b027c21191e3240a117c2238a20806746cc116822308c9003600683bd00651da620e921e877b03548d98085030e42a49d481c123ae0ef48b683b907664c32019d1b301aa027c04293a9038245b41ae83b904ee06ac4d6400da09a484c04580850b3e405408680330019167e8d98ed11d9e061c8eb821f045a084c89982efa43e1cfc8b6400d810a023c02d809f0b3e42a40db886b10da26a40068855222a0bbc4e689cb09de4d0a39fc5f70baa0a2e1f9820503da0a2c0f5459f80b646cc0c390a923ae06dc435886d045a084c39f921f22da1da42fb859f07e5284e2f081ec93c30e341e7836904e1214e2f081ea908301040f3481fa53a45b23bec14b09da100c23584cf09ce28aa3bdc139072a15741e3476ba426084410d8465a266475c1eb86f32459117e22f852508c91d7e01c93d48c2f18fc34a428f85222102130d3a1099e4e8a02ec06320b5002e0058fcb1f7e09847d4806300ba3f0c2128421031a06247e28fbd1f763e942f3810d0072409c002885308120cdc95d87c680bb002c1308fa91f5a02347e58fbf00ba01ac00284ed0afa133c5158a3d10a616542fe820507e63ee414782f10c2e3f143488a3f05560abc4f08a13071a197e19f83ce8c2f133c03185e7045a102c7dd87cb030e0bbc6e38fa484c3002c02e818303020c647e18fbb0de23f3204ac2610c2e0252307c037088e0b4a242c5830f4e2062169c4830fce1f9494692e126b5090e02f815704f64e0a0e7c6850cf2436a0adc2b905c9038612185be8017017403580050ef6100c235805f001642f407090670bda10243e582ef02b610942fb875507e64e2480c82f11b8e061c7ff415b9f92063482e40e180ba002c85e877b00be0014235806b02b610942fb8755040a09d480880e10f92102420386d72742133c89140e180d617dc10282750eaa4d043f481cf01c215f4803848682b7002c0c6800500161dec02f846b00ba056c88d90d50bce10243e49341039e09d413d92d7223d073e82c81812059056e002805d001642f43bd805f08d615f4810912d099a0234515400b8ef60014235840300ba01ac0ea800b20ae056c21285f720ba08141f986f70de20ed483290670ba21a8c18c9385271225c20add05720be1bbc37a90671b8a4192005c0050ef611ac02e806b001610942fb8423040a0fcc13a83b505e2183c36983192752073c329900f02b643ec86a902d223a416422286830eb61f94241415b80be11ac2be815b219a438c8769369088a12120adc05f0dee40d40db84cf20b21dac0ad41cf84ea0014235829906c20f3c0e790e921aa40b41de81b71625073e235857d05a6073c2e787c9267e1832307c05d0ef6002c21284230bee001402f846b0c1e403c32f90fb2246435488e85ed088a1a0c9da84088cbf403c2be865f21e6433487190ed26ae111434193c90f91197e37b86f1227244f42e886910c19183e02e877b0016109403585f707e608141da8275000a017c235829906c20f3c307911f21aa17ac33e81570f921d9c32f460f8afa183c87990cd21de4d5c33e92d48c1f1bc486f83bd011a283a169c46b0afa073c3e493410fd2416424390330cea40c20e7c05f02ae101c2679032801700143bd805f08d60174035800b039e43ac86b82d3225a180418c820507e640bc9b8827505e203843af82ef02aa04340c4900a85a7108487e80050ef6017c23585ed0dd61024895912f0f921fa430782d324c6449c22284828c1f00143bd846b00be17b420487c90ece44a495a860e839f0174035877b00161084002805f08d6179c20487c90fd2207c0e78685045a120c87990e321ea111437390ed21e20b4c3be481f88d6017c2f384090f924d043008319040a09d4070905926d208b4811477d88d6017c2f384090f921d9c0e78685045a43bc307c27b0cbd073e86686ef21bd002e002846b0c1e49642be86010632081413a800b21d6435c1de81ce8017179c37c800b2049183e02f800508d6100c0ea842721d2446c86a86ef0dea179c342912322421024300881f27621f24307911f0ece1df2810d2d92041404602f90df2046416488c83228efb09ec32e41cfa05e4dc482c81cf0efa1d7a25ec4bd08013f1e2d686468ef701747e3877b202240dc1f4860520c2109c0c690e50dde1bd48858dc52211025604a8244a0c3))) (q (q (ReplayFast.packedGroup 6 0x14ec1f0846304a223a4a228d0b088a3442a22c3e1288923662d483e111b2094c47494458896112472e48d983d633f246bc1a3034a236446b8026a887094467e48118aae0e5c408463785ba07a2317c62f0c6e16faa20c3e707c6138aa1fc54524c21c42a1ed27d008a50220bac17102ea009aa1dc48f09f61302a1cc241053150de1f083e508b550d62a1938282ef0edc2b98177038950ce2d785a30d9d50c621884290bea4a82a17c3b702ca0702a16c57302ce070aa15c57302ce0712a14c3b702e607022c3c76d0b0d509e0de94258eda160aa11c4fd282550862b38b1ea83f185421e541d873a1c7a81bc54b206e4ea29d1c55f274550262af9408a6ef0cd49bb541787020a7ca0b51279e2a449c10e90c2a81b1ccc917429b8abe503214bc29b06d20a5aa0dc13b22294fb61ca93ec9027150c88c8812a8330a74a0bc23504b51a2e155868aa82b122c40452dba5b6125aa09c13b0981126e24d8808a82305ac0cb540f8aa64942a06c1392811502e05e927ca8130e741e353db8d720e24311870d10ba217c3cb878727b5501e05e81aca80b15bc280858ea8071ae431393a924aa215c42e80d90f2e0922931c2b324c51e4e3cd8792a7cb15449f254018c02080a9ffc09f03554ff62a287b8a7f7125408e53f987221ca4812528f87224a3a9fbc07104014fd611a80db05094dc69b8885ca7e71cb41ea53f1a6ea1bfa9f7c72d245d0b3e1c281dd066e0b3a9f6c13903554fae06d9061850a418423a53e98762490a9f3c7290e3e4a3c7d6c5d71f5a192a9f2c729251d4f8e2a58710a4f30aac93c53e1813e4f529efc5db03d14f7622885190afd4f6e15581dd04b24f661aa82c8a7ab047c0d553d185660cac16453c9871e0f429e1c72707a94ef62a084f50afd4eee0f493b78bbe176c39153af817a4a1a9d6c4f509594ea6313854b0e254e8e1ce928ea743152c409539f873a06ba9bbc6bb07024ddc3d783c1069e0d3412d82cb271f1e5c3c253778f061e549bb424986aa09241645389823e12aa9c1c43308a14de627886b70df94dde12d835505954dd63a48850a6e31fc4256536983f63e0a9b3c63926b718c42df535386664ba232fc3af0cbd213e3fa884e8d17181c345535185660cac8f1534d873202ec0d5812b026e020498991e8a2370e6c88d53438a9e163a994c0b726514cfe19982af07814ca60558026a63b0ae4174530d817e191489152fb8a5a118296cc8090fe2110622084a8a5af1ea443052d5a4be1c3a964c2b30d7a478a95dd2530e21417682e844ca56b02fc08452a3886611327cdc5531f354a5e0a581909f3748fc1e38045015e3e6a8f1c38723c5498e1d5856b02a61b640df83030f3f1e7c3b8511b8aa2446a92cc071053149363e287c6a43f0e6490f523189260472916c20f228d446e392911aa4531c942ca521f8aa640d28f4c0bb035609c4135813723d1484e2b680db037d481613591e98bb607b28f1c2cb0f2e217438751d782720ba28d9c38d21a545b624784e2a27b02ec93e5133817606aa896c56f0a021642894c43308e9448e9c88460a2430504174511f80e2009a88dc63d251d4466430910f8fea15fa885c63f221302fc13851078a921ee2882c2df0ca1440e2b8866ca1fb0e4486950fb89e6161a87bd2db0d9d43ce42c87b8a1df0dbc13650e98a921adc38750e58c4e2b5a871c7f10951434e1d883d2a177154c9d350a98a5612fa832c2b301b1418e2fb8202a0c31e443f1505f8e8a217282ec7ab10c1416e2ef81e8a0b31d1437f504d887a14f281bc85f0fae114281ac0bb036140ce135823f0c8d40c62eb86cb0b6a191a817c04b03cd40b62ea81e8a04f154c0d85025875e0cfc1e85021a5f6102a80cc5d5202b01040f541a9808a05240cf81a90a794046037924ca0171b3c36482b9221d401e40487ed09613ffe08982c29feb024c0844fcd891612a2085c06f021605e27e5d2bd0855202e25393ae8e8f1d1c405428f80e20a3a7d6c5b50d9d3d661c783ce9da31d4c03f4a3f808e07aa0abc04b1da1003651f921f1f5a00347ac91b302ae3f2c11091329f9717549754fc98d4e0b0a7e1c07525910b8e02585df05c607b27dfc503086113563fd84d49f7b178402784009f770ebc9214fada366055c7d6921f0d2248c27d6c00d045e3d627d4c24506f516962da85a50d9d1cfe027873e9f4b11443eb880a82b3056426592a09f3704ac0134ed18baa3b3e16d81ec9b8f17349714a218b9a4d9a3afc2b9063d055e914800d1eb2055c3af8f9b008e28823afca3f243e00a40068f5923660854115822122da475c8998755009e012c82691e3202a015403f874d251a48140068f59147a47a49028419088e1d7c9094dc580ea1cfa51fc00d147e3d62589c603040928fe11791b2947b17ac02c802b08d228de436840882af00347ac8157144344cc11091b282af00347ac8a2123ae055c8b68215236528860068f59045646ca0abd229236600347ac8ed11d9e08bc90f85d50e7e07b4029807900e20b6c8f48ff5202a00b40ab886da5f601fa019c2d700650036006886d031a475a436c00d084a487c11691b290d71fc4406483d8bbe07b240fc52109c91df62d181ea8ed702fc22f4769828220f22cfc16102391196020806b0e7d0ef62ea81ea85df11ac96c400d811a0032131c52b0b1d003600680692366) (ReplayFast.packedGroup 6 0x28429d81a30a52069439e8969004e0f847078e1708ba111c5dc8e1b084a042443f4bb987c2383c2db85cf0a5214dc2768e330d26191c38a8e2b097e12844ae49699772386c681853b0a52385c20f8e0f08ba111c4b44bb99772331c6b1841d1c25358e5dc8cc71a06074c6dc80351ac61eec2118e0f1442385a6b1c1d51bba01942f781d31b72068c0d092e100ba4d5c2058d7f1c5e132c0bc8313041a382a5dcc1d31b7207541078ddc834f068c0d281a6905709f46ee473d81421cf42e7869d8d3a183239ecbb910561cf468ac5f508512ee64158cc70e7a383c68180a106ea0dac70b92dd088e106470980591a2a17c42fb88d91c4e377414a8d3108d209f45dc4d158b9e34548078e269a2b11a49af860e91b30dd41b581a5034217c42fb829501f520ae39e882b084a386a415ce0f007e358c68185290a6e13b425184c11c2e4b742238089143d1cf60508d0306ea0d8c027826b0086331c2e783f9082a385c7098a3d0e7a389a34ec6931c6502861ba836304e2236434e8e231a060284707804f008636e4663882b0452107c70f482b8086331c70d804f1b7209540cf85310a6e08a4112820f1c3e382c6ee8f0f0eaa38bc2728d7f09a229c2050c69d1a06388c46c85c9089620ac12a8db90082331c01492e30f7e1f0c3ac875300fe0024050482b8a5214ec1f484630d3a340c711844b06c60dd413888e48ebb4bfc971469d91b20d8c1ba82710a7614a434e8d1d1056118c734875d19c60104a2180891d2a33e622389da8ebb1a741b1837504e2236400a80170eba21361178eb68ebb08846e785d50a760dd41b58215045637e472485f7040a1d742df8619051e4e12415c04319c6013c1108dce8d3b23641b1837504e214ec294869d1056094c426804308c60224a2689da94d7023c051484d91b21a741b1837504e220ac129836306ea09c429d852908c2335c2248a6a905714ec2948cb30086010401f8463288633f41118d19289a109467c8d0b0a5214dc68a84c109462dd234ec84d0d3a515c1178d190be2346446c8015002e0d8c1ba827106d60854110822b19fe33f441582050baa4a72a2bc1a5034203ec148821519fd21364269457089208bc74854578a7614a4230825300fa0d8c1ba827114d704244ed484d84422132472c19f14d52136426807d2892094c46c836306ea09c429d81a30a5214dc0d292bd00961754231822b11ca18dc26382151bca357c700844b094e2dd2472c2151bc12136115869d0be2094c46c8015002e0d8c1ba827106d60a3c10288e50baa213494ec5b527092396147807d06c60dd4138853b0a52118408180050892276a426c28f002e068c0d292bd0baa4c0c3ae8d351c6e20a6225884c8ebb0dc429b8f0f28d51a7646c8015002e0d8c1ba82710a7614c41b5852906e214dc414945b052a5174110822f045620ac34e8dd31d761d74726482b86e214dc67e8d191a0e1d762ea85f71e1e51b234ec5290a762364298853710520dd41b5945b052a5174110822f045651942318029002a005c1b1827104a61a743ae944d0a6214dca2b8e371cae40ac787929d083213923aec19f28c6399234ec69d28b2399234ec5eb07b6094c30885f728d236f471b85d50b921d7422585bf1056239434e873aa8d317dc1b885370eaa3c3ca3485d528db16fca35c6370d5d51a629884030a6e13ac6df8d7b1bb2112c2698b76a8cb013c67e8dcb082a370451e8004a8bb0dd41b5945b052a14c429b88d906c609c4a3294691966094ca3583e928ba088c10f8cdf19961d547878cbd19da105420f8cd309c6335c2698469170551aea348cb304a60d8c1ba82710a76067c294846328c6333aa34c8d9011206940d0837506d6516c0798298a8cb14ec0cf85291a42339c129804308c639b4a31c44b14d55176a2e804f00863302a2ecccf008236faa2dd45b28ba518ca3254678ace509aa32ccc1289208bc10285f71b95518ea2e945b2892088411182050bee337aa2ed45b28ba33f4111820b1a32517c67f545d8a5214ec46c804308c60d8c1ba827128b6510c021946328ba36faa31c0430446082c5bf844b1cca517c6f24d4d81f63532a30c44b25c5517e2fb8204a8b714a429d81a503464af423188d900820d8c1ba827128b632cc10a8cff040a17dc1178d18a8b7094ca2d945d88962dfaa2dcccf042a379410285f7045e3992a2cc44b28af1724a2ac75d10621f049715443a8aa510c68e5455849e094c6e75453a8a609ec13b8dfca8a714ec29885290a6e34b413c8d4ca8a306940d080fa91b30d8c1ba82710a7614a446c8e231a0651442308db904aa239c2248e16a8a30d8c1ba8271288b068c0d2945091b351141b1837504e2068c0d288d904a2094ca288cfc91b351141b1837504e214ec29488d908c65134473545183d6074c2d48026a89f0e9c1e148e78346069447388e9004d5136a268449088a342aa26cd110896397246cc36306ea09c446c81a3034a4af4a25d44708465126a24820b0442330aa24cdb5042a3302a23d4470446085c6da54479b96082c6fa544586c60dd413888d9034606946fc9445004e074ca23544586c60dd413888d91bf25114a23c20b1b9d51162d481ea91b314ec0d18529034a075401383e10b52118c46c8d1d288a07ac6e7544587c239a412788e9088e3a5246cc5290a760f8423188d90a52)) (q (ReplayFast.packedGroup 6 0x67c68789691cad028e0e98041004d00be6f680290626068c0cf85290a6e069410b820b04263a440028e3f03a64af4020815707ae009c72e8d6b1d3a131c25388ae80530c4c1ba836b034a068401480a31cee09cc74c802f052a37b407d82790206350423889ee805f028c66b80291cee00bc1898bb9177601641158e3f0eaa3c3c6c593851d4509ce0518cd701420c4c5dc80291776173c3468215204237b2051c273005e028c1898bb900522eec050832310da23642238d0f0b32216a46cce5708d211ac7368d390c261a342f88669052208546f2486d814609cc0178323062610fc5dc80291776028429d837503460d8c29885290a6e069495e826b0eca21b41108dc290db11a4475485b90da343a017c1a3034a00bc95e92a8864709cc01483231a1e0c4c0508bb91776216c2f185eb26d6348242dc059146d0c8e1898bb900522eec05184470646216c1398e57014223643468d7a91b302841898bb900522eec2e78a2f02062364306485b81420c4c338867d10b639b2191c2730626028c21f8bb900522eec050837503460d8c0cf81a5257a09ac3b28323157a19f4475c2211ba50c8e34981a503464af4191824f1bb50c8e0d281a3257a0f84298852911d6009c20f83fd0b1a2e041108b8509ea3722139c0a3087e0c4c5dc8029177602841ba81a306c606946598cd3088e333c95e826b19821d941278ce70cfa11a465d8b86814702841898bb900522eec0d181a5064632cc6658cc1257a333c8078272801300dc241860f0fce00243ab80a284e7334c01b81a50342339c33e84690bd6090c6b38cb70fce1f9407d928d106609d413992e299970c4c1918cb30052334c5dc8bbb01420dd41b185310a6e076c127826b043e512466587551e1e32f42758ced09a6403c5c1846919cd0c8e18980a1177200a45dd85cf034606941918d0f00b208541108cff19fa4af481092a91a1619c434682d310db11a4690459988d6515c67a4323862608840158313177200a45dd853b0a6214a429b85991b860164115886d064516666af8313177200a45dd8599005608541158de91c761d546f88d868b3300ac02c886d0b311ef673687bd1a7116666af8313177200a45dd80a1045616623dec28f1bc9166602c81a503464af401585990f7a364c6a691db08124e546f24d4d88d211ac807853b06ea14c41b585290a6e06940d082951a99364e02c81a503464af401585cf0eaa4084338868d1af6183c2348df11b2535ee51e8e6c8f7b016497f459980b206940d192bd005638dc10a8de10b321ef26b3c67d08d2120a2ccd28d0eae4b8c53585991a6a102414784691c99357e015831301422ee40148bbb0b9e14ec0d18529034a091c1278e550e9a1d2c3a7928d25c21fa47e58323257a11743b281a503464af4a22804b1abe19f424184691c76395c6b3863710163a1a6afce6d1abe393440586371da90c8e29d85310a5214dc6e18dbd00b251243aa8f0f1af60c8c6ec4fcb84560c4a72ac313177200a45dd8d6f00b2015c02a8de91b0e1d546bbc22b1c7535be015807e9abf374c72681571aed2eee66f81a3034a08847e58dca82b308846e5402986262ee46af8cdf034a068c1f18bbb03aa009c01486030442372c0258d6f1caa36340ac82f109d1056602a810d00fe1d2c9bf81589cab40ac7224df180aa01fc3a68757014d357e5dd85310a6e10546af902b08323c3c27294309abf0c4c0508d5f1be21a4c1158e549a0f08ac6834df19776180c6f85357845639326f8d3cf0141357e05085cf1776180c66dc60d19771a4c6784bbb9abe330c66b8cb326ae0284189853b06ea068c1b585290a6e0694109944919964af40ab841908ba333c65d84c119b6111c251900f052a339c13c8bba9abf4d5c189853b034614a429b81a5042a08aca248cff1bda378495e8157083211746f284c11abe37c422384a30212287a9abcbb90626337c10a8df49c8b08ac72252a9805600c468550218bee18324fac9f5204227641508a16a0430a7c15389e493eb274c81089f4a53b4aa43245021855a27aa017c02f005633f25dcc313045e408467383130cf62ee46678cb319ae49ec22387bf0fd2120c2368cb7021249fa121c08f08e2090a810c3130142184c678868f042e330c2fe866497730c4c0d181a5257a22c61118cc08e7b184c98143138e7a387c5dc83130df2382a189cbb90e7a387c68181a3033e06949ab935f1c5e0c4c6bf9441253a42f46ee9021004e0f8c45884cf1c254a7639e8bb926ae13b40d181a5253a510e1f083e308595106681873d1c3e2ee49ab935f1c5e0c4c27681a30a620694a20929d804e1cf494e8e1ea043074c1088db88627068c0d081810626331c0bc802b0996137c70985e700b2408403f535f8dda387a9abcbb90e7a387c9af8ddd1e1e4d5a9afc211043a36e40208cc6a6af1bb47174e1b86221b7a5dcc73d1c3e386c5dc935f1c26510c66380411b72089c9ab5443805208c410e80591c1637747878e2f030a35fc9c2c86d06454d7e5dc80290e7a387c681938526be331a9c2c41b1c354d7e0d181a5045208c46dc8e0b257a4b747078e1725fe49ea9abc18d1c154b7602c805700aa384c6ee902b1afd2ee639e8e1f034606945dc8027253b074c0ea8d639b7208446ee4bb99c2e340c29d819f0a520f84707845d12d3111c453473d9a06) (q (ReplayFast.packedGroup 6 0xb7420f8d731d96130c75684e3099e129463d484d8142347429d80470a52116c083931488c32134671427384e606940d181d301423474023802707c63a046a4846b033e22aa139c0a11a3a0694023819f0346074c01383e31d020a3c76384691155028604f80a11a9211841398cb719c521ee284842e88c337e4038802884e702846a4809f1771028e0d181a50145028629d8529013e11840d181a51966338c0508df904e611ac74083e300da105c734841d088e3adc4548027011a21ea454c041177509ce6598ce30a7614a404f84610a6214dc139806d00d23a046c888a91cd2020c21084e3279a3ab2454c44701062872139ccb319c614ec294809f08c2067c1398e69088e2aaa139c19f115209ca050ccb319c6027c03580a09967035404f819f00fa32ec014810300f232cc7404cbb9bf232de10a8e22996711ac4da4bbb8422373a5dcc06701412c4e00780fa92af4e3497148e780e203ea472c19f0342255c47345998b3223945894ba9975208546f684691bd12ea670b84691c252e1e71982151c0d2e1671382151bf92d4692583c296270dd41b5802900e20a5403381a11457042407b49b980f22c4a3d9c7870f6523d678784e48b3323941ba819f06d600a414c859900d601d403c9359020623d44d682a3143523d6298853709d634c470b8e271afe384c717846d09a628aa2ccc37511ca0dac14c88f50626040c2cc8d311c2e389c6ee846d04fa27ba2ccc21528a634b46fe85991bd923d6042802891cb239408288e513721a3c34680290a6214a40d0859311ea0c4c42d807500f22d445c28d311afe385c70989c9836e11ac4e44b85845e35146c68e911cfa06dc235818b27352d466ce822f1b5126e6014868f0d1a14c4294858d020a23d4189885b00f210ba47ac1a1033e01ac47388f512af26a40e589b891eb36746d482171b35239e0cf89b091cb1a34014807100ce0c4c42dc85b1bba08bc6fa485b842a087470f47bd84563782189c029001e331c1898cb700e223941b1837510b609c43de485b91ca00a41898cb700e601c403785cf1986331c1ba836b201e339c14a827910b617cc66d48e580520c4c65b80711107330c663821719bd216e65e8cc319a614c41b583710a6e33b419284eb09a60bfc5d447bd877a51222ccc46d13dd0c4e014831319a601dc65e8cc700f2330c13b836b01aa0dd41498598862700a41898075197a03540d08cd7020611ac4e481b7197d166606a81a101fe32fc0db89c086270354663837506d6330c1498277033e03fc4d6402f833e21a2014c0a10b321ef4014900f1d2100a6014802f0f7a0c4c42d822d1c7e3c3c1eb93111d45216e3de88e706251ef647a8883005e16642fe820504ea216c329802903aa09cc0f888e51cae1ef42f3805f011e11ac9c348e5834a068c01781d511ca009c2cc828f10b614ec294802904e61174223810510fd239647a831311061a14050802f005207541398599201e0a3c42d804111ca111c93d87bf0fd2120c1118d2b08d6370247ac31311060284017802903aa09cc2cc900f051e216c0d181a507c6009c020803f11ca49ec3df8759044634ac9e98d5c91cb01045c34883814200bc29d852900520754139845d0b32403c147831310b60dd40d18363034a3994223888307c6009c020826b1b96093c47248839a8a068c0d28e7d08d6256450e8089004d216e2cc80a110b6403c68c485b862600bc2cc828f19ea00a40ea81a3034a216c020802707c6343c23581051105216e1118cfc8b332e14014802f03aa0c4c0d181a50b323a4442d83e3004e0104473c2230009216e2cc8e990052344418981a5034239dc12189571a811666014802f03aa09cc0d1819f034a1664020802707c6239c47a844710b622aa47ac3e3033e23d445548e78a7614a422e819f114d16661898029005e2e142cc853b0a520754139845d01420dd41b1826b11ce2eec5a88b879cca088c6df48f59cae11a473648e78346069401388e70b5216dc327864b11da1a6423c872511e9166612388eb0b322e1a475c041288916660ea85310a6e23ac2cc86031776093c6e5822d1b7a40ac78792a108361392475c27311d62ee45ddccfd044634625dcc24f088e372c6e98ffd1acd2e1e688824f000923ae4758d0a970b0dd41b5802f0bee00a410283230531255e04680f2920b11a4004c44700112366349860c8ecb366410f8d9e8b3314ec29885290a6e343c1278dc284e7068c0d283e10086009a017c313005e09cc014853b0a6214a429b9447083a37a41058dc2805f09cc189802f19fe082c67e402f86d60dd42cc82930a761d941b1827304d600bc01483130a52512c22e88d9088e24144ab824f16a3022467c49579b6a4acc69585ef08d6023c13b9386920b068c0d2802711ce255c127846b1a5523666df8d391bca093c235827716a11d9646c836306ea09cc13580a10a7614a41f0845d06260daca288765052923ae1278dbe91b30d8c1ba827304d6028429d852907c21174017831306d60a4c46c88eb28a61d963b2944684e700bc0148313014214ec1ba81a306d614a40d281d3257a010422e81a7004e09cc2cc829311b223aca2986670ce21a344828d2d1bca25a6235805f0c1d241613b82171a8923ae4828907088e11ac69c48d999fe33d4436c46b04ee241a2ccc0290647023493f427387c6) (ReplayFast.packedGroup 6 0x9b4683c2d106f527be2ac89ee9a071424a094cff8f6e0f1267ec787282d33e60a581928c3308fc30c4cf582a615ac0dd4cf18a66116a0a3c393028e031c0d94ced8c424f8a673c85303d6010421846b58d6a1f123c4c7ab0f11338e1ca83c68cc3198433185be99bf23949a64cdb870650fa66bc541275909261c2824899a715449864ccf80b21022665c48f2845331e23c943494430cdc9ed419d872a475a01ac035144102460ce8090998700ec6e346378bbe18da405c039101533061c493a8997f0e6481a4cbd8baa07b2019c047006532ee1d98864996f0e0c92a4cb3a4be493a5e2c4710cee17ac13d86110cb92eee8e786e70dde1bb48e6460f871e06ba16ac2d50c1d12f62ee84bc90a7013c4294bb987224f925d4c55f28392e1e0279300970b0ecca154a378a8611fc2c24a2ba7b2095a4fec1b1287a03324f7c3c70362024c9564145828a06ca4e4c39702821b1c17449c387323e6a472c0bb27d923662b384f302a613642c4850f284922c605e941a91534b340dd486d865a0d12426c395035d20ae15392e88f7b1c9c94a4765a59e16123a7c165076e0c6a357c2950532024c88f469d872643bc173435b870643a21a6c55d03610c1e322872085e70e8c14f8235077e0d6c179827e860b0c1c1a683048c1f044c7e442658bb609940f544bd809a12f22ccceef04163bb229dcfb91fa2083c7784159834606940ac437180de05e21b5c06f01f50c8e1f484288627012421842038c7e032a0d3c01f261105660e98047004d0286007927e811f4a7c388402f814200ae101802f10b6023c230802900f2080c017808f08c200a4191885b00e201d41ba853106d614dc0ac822f1cfa36346a283130056069c14c8ebb09d63b0413d886c862739f42358e9082b3080c017885b011e118401480711c2634c429d846b1c2d023e0478e1f045236e2047c22f02b100be101802f0626331c66f8461116100ae309820306e214dc42d83230a7608bc1108e7d1a8a372c02c85db08c200a468c801f001e00ac047930303da0b74357935904ea037c9a0874f00fd14ee10183231c26387c96e82290bce36e420484610f9e340c3a98d6e86470c8c118822f1c150c8e7228e1e8407403c1918461005e0c4c101853b26ae389a29dc02f064611841898203005214ec03c869d00e2183c23885988d3b35dc709460f9a6a08ac69845998bd600bc19184610626080c2cc802b0052014c51b45999a0e340a101c2030d3a173c19184610052003c0f68053005e0c4c2988537201e3d9c0d38b850ce2166419d86e1081e138c5d4841f0eca08546818e131c2e183c707476599fe37b46f4860f1bc9080e101869d805e0c8c2308313005201d403b806f201e2e143b2869d1c2608546f447659a620854696469d805201bc1b5807506ea0a4c238869d28a620aa34ec0ff13dd080e1918461005200bc1ba836b0342080c2fa85f70be201ec14a8a2a8a7714ec3de8ddc8a77085410c8e0a84070c8c2308029001e0ef42e781ed003e00bc189836b06e214ec18f82030c1a1a4c5c3420386ea0dac0388203201e0a6229dc1d30b9e0dc429b82dd0d5e4d6c3064461808e1182191c02f030617dc191852919e10c8e0178183064617dc6ed85298b9e2362191c5f70b9e088434e41a786ea0dac9ac92591e1d060ea248ddd1b72083c66340a382da064a017c32301460dd41b581a1030600bc033806b052602040d38d811c1634d46f081b704ee27020d3c02f0102028c1b8836b030601ac18d806706460d8c1e781a70a5206840db89c5065a270a294cd2d042634c2230c5db04ce07aa017c029007a14ec191836b01460d8c1e781a3034a00bc01381d5109a1094230402f811a00ba0c1c32306d6028c1b183cf030611862988529011a163c47243238646366c03580a31b3a00a429d87648647028c6cf82131b39069e6be82131afd028e04280a303aa068c0d2808d011600bc01340a3834e107404281a707c6028c42641a7810a0c8c0428461011a022c0d385cf033e0694454802888c302140c0818d011a14c429b84e30346069421392bd001611846be82111b1923ae2538bc48a77099c47544618a7606844fe8bb9177627242308de8977735141088d2c8a7714c429d85290a6e06840028dc31a5627246cc4bb99b3608446d449fd9bda084474848a98c1a4c5431f80c890db134c5e3484da88e358c70f44619cfa08446e040a181423a52139c37506c6067c0d280cb019e011c13640a1814221341398dcf1c46108c1118eb6814321b413980a11a3a0dd41b1826d020e1182426c2731b9e028468e853b0a52116c711884d06ea0d8c0cf81a5007a09b4068486d9c4609cc6e780a11a3a0dd41b1826d08c203f4426c22119c5118629d819f0a52069406780c90092116a139c0a11a3a14ec0d18529034a011c1398df908c24af422d93151c46213407e88a8909b028468e81a5008e068c2308e2303a6009c1f18e8104e637e41ba836b1a920a4c436446188c236445dc8e2288c3118474082731bf20dd41b5814b177635242358e23052621344fe4bbb9c46019c6718273042a37e25dcc2731bf201a4454c21519c5213606a808300f511860368ce3197609ce0508d1d008e09cc038806b00f201d46a48ce31d0211ac71184610baa07b442688a904563922454cd911d0214c4294853702ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1002a36c06f00ce0652a35c4f5167539a61c18e691ba527064e082a313890d3605e834c9c1716f42d58e0a84b708d435b862704b551a6578829d15c149861ad838324c151964df829f1381518e7bc825521a951762b383a728b716143b681bc96170cc45854adf865e2b7aa2cc3a5257e3a5457654578a8a150c2a08c66a8a7148c08e4add85460aa456e54278ace0e9ca134d7f85d21a8c3898d7e93a70a8c15489d2a8a30e041c189e6a89b189c66d544b969e0e245da50378c4e0e2481b5449853a2762a23c559197d511600d800f029151062b58153037d50fe2dd85a90d9d50e61d38b468f271e4c1655435853a08d4140542390a64f7c99a845ea3df4bac2f891ee864305a40fd8320a83b19445fd91be99334cd481781aa86130dec1848292980b177c3654bfb97f632646024bfb8d722fea665c55919954f8e2ac81b086e34f8c1b85413818204dc0d554018022003c07953e583da006c2d382c2a7c7008400d80f0a7b70b0c1bd430387560c0a9b4d40902564da4a1753d38402346403a818ea6d7157409b936aa79b0e0c1949107275b494c97440c78732031a0a2c559073203040a24f4b84223d2a5fdc6b717f51c7682d93df0e394ea604f927c8e1b188c386539b86fe0b2a9cac623196d4e1e025826aa6d7030c0d65369a87a03ba9b1c3830e214d7e93e943d13fa4c8ca1c46a98bfe1aa27e5c7df09ad31ce1d58c28973b08d41c287408e1b1ae43864b7996f231cc5ce862519552de67e5862116f13f2e7e58b9a860f0e6c183535b87360dea9abc5db0c8d4d3636c84f10df90ffe1ff8050a54b4a9499284c299331aec64c46a78d4e1b2a9a0c39b0c8a473c932531585660b22988c3b524ed0b0638282c106f54c36010801301954c261c38ceca6030af418f52fb87664b761c683d2a59b0e8c61452b38bea16fa3dec3b30f794aa61638256a53f0cd41e1529d8bae4a726fcd42f02ca37e43a7529b857a0dea94ac23b24ce0d3e1368287808e32f2141c287069e0a0a93fc5d10c1a16bc36552598baa09ba92ac5f71a81493e1d183c299eb0eac67a4a138b461b2a3cfc04f14250c0e0a9856b06061e7c0dd524ba4ba0b22916c5d10d95475e03380f4a39f09c413691cd808e20f288fce7d0e69445e61486d9194543be1d887bca1130e0412c508385320a5403892caa0f3006400780cca0e30e5c36385570e45418e1ca8a3ea06b3b2c02082e4947f04e451f93ec9ffb16bc3064fd787164c2a7e8c21b1e593f2e3138c709f9310342174f9b848202c49b9424d849a1c327bac5d50ba20baa780c4fb091e21461fb92a48f471e8c4284ef983ae075414a4ef1a6621c3276ad181219a09547ba4ecb85ca1c4c0f54ec78e0e4d8a760c48f09f615541fb84be9d77173c30681738b5a19220b7c17302de009a75bcea300ea0a4a756c045008e0baa751c299052617f41f94dc79b8e3a52359c6b30e753a7635192750d913a6627d84c285fb0bf437e4e9587020f1251fc713147e0b92748c85721d11c4e17285df05d1096e1c4825b26621c4a743c54b0c421c4a740c38921d139f62ad863b0e4539de31287230ab631d2736c23504ad39a692983c49ccb0ecc0e344d98db2122c278815309b139761d992429b2307cc6c84227844e451a6fccdf9063d395e78f8f07044e3c9a72ac5350a4e13026f8cdf11dfa41b410e9088915315ac4544e3b9c76435c9168f369c7738ec10e82292169393630486949c93019c03582929c8b05a49b44e3f84ce06ca711cf3f22a2083c87042d187260b447114e3b9e12084478e4e3788023ef4024826a9c6716c42db86649bdb17cc6f686de9c5f14b4057809c9c4f08ac117821522a90c6e15c831a9c47097c1bd4203840609aa70fc1c500de071a70bd06b1f6209f48414ccd9c2633341168ce09c27332470682311c41383e36c91849c171b241734e0783e60cc489f4dfd8d920bb20a3c559028d37e63008071040937d66fa82250432414a6facef9041a3bda6f8cdf1043608647804df1a0e208c477c43d18e5a0f426f6c5a70c1937a632a8c8a8d3b45647968225219507960f2869c9b230cc46c84de580d60fca6f0c2b105d93776a00929b040201d42734ddb857604441724dd98e6e421a6e9c3830e1d36ce9908db29b9f1cd484340a3867a028a6e5c61b04b5372631f826e9b8f1ecca0b4dc1867241e2419d06322fd1c8631d87208cb720cc32d4dbf809213026dec06700de06426dac185038936a60b5840f09cd367e19c83449b3b035414c4d9b8a424bea6b1c53f24a1166e0b1859a818f031c6b14d9982ba48c26c9c4fd091e4cea6b7c503032d03be0778d6e9b233f5c9fb913e9b1b076c1724d8b83c64c5a695c1c7012634aa6c3c7d90f69360603a82049aff1b241744d7d8262050c0134d118aaa34426bdc2eb10a6131257cc3a5074e2be26bbc61304d935ce1b7836106ea03826b7c0ed004d35ae09680269acf012c0f54b798c462de2678c55507ee33c425f4d638aba06ca6afc6b105d9357614a8d41053134e61e38d390361038693480e106f5353602383bc9a9321641ad4d4580e23c3a6a0c07107e534e602280cc9a6b06c41e38045264534c61f083e3084d342e1c98d0a9a5b07941374d2b838a071c03780f49a4301242004d1d8862445c2134d1980d60802688c3f708b5343e0f1826e9a17) (ReplayFast.packedGroup 6 0x362a30ece391cce1754a8987070e0a074c5e28e110c3a178c2f885f71cde379c308936e8c3b1c1c38287030b7e069c4bd89770c3a39d43488e6f0bd6197413a827928be379a5e2cc5d12b218242df47679c72399c7308d3d08d62f143e487671c212f1602f87050812101c2f185ed09961b7473947678e0e1d9c5e28e6f0be219943488e749c733844116822f042e38e46688de700d63c3ca8e551f831a109a9a4c05f08d64d22a8ece711ce5546e38387050e06074c23085db1a3616fc30486469c0b1c1c3818e050c8d518601b94609c0b1a4c7544d75888a111c6ba846119f519ae379866a8d6733941178e248cd71be472841f9899a3812032ce670b9654746fb80650bde07441ed85270e0614d408f84a71016131c3dd866b25c2546c83691db0bf2132c75e86e105e207e432b86b3194154763828e1b8c02386aa8dc7050dba1b7c265831120da37da72ac5df1ca93b3e0258eceaa331b9c72a8eb29d8b3b143738ee0aa2f1acc3dd4e558e0a1c0c1718e54aa2b382410a8e349cab395436455138a72149c22e846108b554461bb836503ce07b42ed8270aa1f4acc0e985e10d6a54366fb950b842a3882738c6ef0dce38e46028e70aa133b643738ed6aa0f1844339862aaa0b12dca81c6e719d552ce662821719914ace0e985d525651ad6383870507c652ca314c7a50d6a18a2148c5fd0e0e11ac33782911971540634286791c51136e38284daa9ff1a1466c44db8bfe136c36e4e639ce21bcc73154fd9d121b9c7454c058e0a1c0c60254fb9c621a7c7164c0585ba3012959c7070e0a0f8c95954f98e0e14e41bc852f0a4e39cc72d83e30d5153de37a8ea0a9eb17843828703096e1b22a79cea50dde3902a75d4eb1c8553c62d186dca9df1c1c38281d307c217842df54ed8b8e128422283ee9ca71be43768e52a9d71bbc75a4957888a17244ab8488a9af0e44a6b54e984a23da2a73c47f0c42023a524d4e71492189c51154e78c4a188c51254e5871e06aa000c4450b92102400092e2a9c718fc34b54e1874e159c96954df8ace1514a2d524f865e493aa6ec571076607128e6c2dd2399536e8df821322f11a7634e8219041a3c6aa2ac20d22a141b62f79306a0af112c01b94549dfb415c836820f1df953661068f22a7c70e3c9f14b8f971e189c6324f45a9b23c547a2820d1e515366a6c82250432430aa6cd0ed041e455a659c37f055a188c65954d78e521c7aa6ac3910e520f4aa69c2ad1d29534630383310dfd4fce1a093f2a2430ae419e91208e17212c6e9444389ea1adc2a587010916158c9de881710321fbc42c84a90e1e1c2c1a484431011533e1c6865ea99b0e0c156862325763a52a65c83f1039532615683c08e430e443938720a98f0ca41e046c38aee1cd2320c6410d861c8a94fc37f253d0c1e2bb8735060d53162b184f30b054dc688386bd26e1530e038945e9c7f067c16885271c7d13662b584d89a07156468142ef80be0bbaa20c3ab288136660978d98a8071744810437586ea00bc30d836304e10bce3c782f2a7cf0e24a014ef98aa24f9a357cef90d5d28ae1c28a2aa3d30e648f4538187b24e0246cc6d911b1023e2a2808e8583068c1604f119e223d0a0f2c5d103c9228e1c4870e9137226c45154c183c65092a5fc019001e03422cfc12d0b3d52f6799820f228552ee2b38563168552e62ee8400a96f159c4e854b5a74227623b6c76d0b0952ce30185be9a43116469054b1863213828aec229041e457271fc39305b638faa57c3970e4552b615489e8a957008400980cca953082c1108f22a93f074ca4f4d8b872609b46c58270a94f157c3914e139c760b5c7108cc9043a377a666cccd1c250aee00982bb026a3b2a79acf111e694ece24993b2a94b18f48384ccd999a08ac1178e46a9470f9c2dd85b10dbe138279bcd7d078d389e7138f36a9430f9c2dd85b10dbe13aaa4fc1d704d945f62a1854118613cd68be8f35044a4352a4ec5db0c9d3ab675693228b3f12542cf549b8a86150450f431b82da0c6aa4cc55f24fa024c4fe54979e6608648a154958ba2175417354938a8a150462347e18fc21ed2a48c5430a822ab28a2c4f309ea2cda4aec5430a82257285fc4f309ea32520a1c395028601240d54f43a1aa45141078f349c4f389c7a18217045a3c7a7a1ce271e4e084c7a14f258ab6116a788d0bf1e4a082c78850bf8442085485f548f8296341a05cc0b9004d4ece15d93b2a91b176c80a459f8576167aa45c3a7078952261978cdaa90f15142a18ab4a90b26fc15489c4a90715142a18a24a9031b04261489b8396226a563c5450a822b1a81bc6b7206d35ae0228d6a953b2a740e58a569a4317646905469864e0f0a585c33916152b7656e9468a84b04f402850eb87020e0c53a476d8eda06ea683c567284a06ea16bc2d71a0d395e8759483290208441148e56a90743ac118821b1cad5206785821d216d43ae8759481041a089472b5481a2aa083c7a150eba1d6430410c8f12a8ff51944e2514786de0d841764f379e6e44fc8a382311e393cdea3f8f3704363cbaa3fc21d043245faa3ec4f309ea310aa3dc693085551e615d812d023951de0b3850309c551d64d881cb135151262a285431655274e4e99448a8e715142a18c36a0e709ec13b9072a89351244f554718b5e168c3644e0b83a60764705546f8c16)) (q (ReplayFast.packedGroup 6 0x37ca30ec2171c5a1bcc20d8e1c8b3b37fc10b8e28894f0a441f187070e0a074c6708ce90bf616fc2ef8ceb09071b9c3798cef09b63372148c291199201941488cd1088a338433a86530c36544c1bb836d09061a545e0865d052a33340398f0f180a540c677429180ca19d4329861b07c6544c1b2852703a6010403684a70b86167434a861d088a415c20d865d0c560a4468b85df0de6349232ec65306ee0db414c89b9178209ec3ae461d80da19d432983e306ee0d941b685270c3a18ac14c89b9042e379a315c0fd01264c5c013812b078d187630d837706ca09c4686844904a62dea2cec0650cea194c30d95131c221a542228c76852300240e98291008207ac123852f07c6074c29387070a720de435485c300ca1114a8388310f8249ec69386ed08365462253c0650cea186c73384451c42399c32995130a4e14d434a841b1d56129c2ef8ebf097e128463244a7aa26194c1b681d30d6a339c6fb927704f22f020e8c5e30be217cc2fb8e851d1637ac308869f03a21cea241c27504f226e466242d3a17a0f5ca7e42919ce253e2032c0091cf24acc7498065001239e49598e9307c61c1c29c83790a5e149c0e985df0d523014a7940df8e0e1c0ca4e40659d421b9c3798ea509b63a3a004c00900ca3a4c06f8ea11c3208bc116821719b239046f790bd25e5037e70c822f045a33641eb8e4080cb0024a8985d51c0a1754004861d2a261c1c1bb870506da149c29a81d31d2e019474d85eb0c22037c2df85f30bee3a946f782911a260a1c70c829504f208541098cd91c8231741eb81571a863a846b684c708e223aa148c1d10b920f6ca3087bb25c21cec36a906c81bf005c1de80091d2e019474d86110bd618742e4951307b60ddc1b285270e0614d413880df1c82055c8e68d6d098e3a84253880b1316219ca8b40df9c32175400b81ed003e0ddc1b6822b042633646f78c5d0532517a032c00900ca1a4475440658e0e4c3a004c61d2a261c1c38281d3001201942ea85f10b7e005c1de81ed0522199400b837706ca149c338869104e20b4c2228e3501be356c1479515107233ca169c6911da50a4638387030d1a191a032c61d00ca111422382911d72118468d4291801218740328445088e0a4416984610d1e34a2169c61d00ca111471286b3045a085c7258dfb217a0f5c00686e71d990a46a89896f09063ae2032c009080601942ce829105a638822cec0650012120e32e82918e0e0ddc1b6866501f217f41494065801219c4032848308c2346c148865d19ed120e33880090c3a100c3b38eb91c42037c6a382d3851e37dc10a821319c2547c72340df8b92017c235848305a61f9c3f280030f4a4a34970875b0002037c2ce829d0c551d9e00486710cba0a443ae8d33045e08b465c8d37217a0f5c6ab86e71aa91976201828f0cba377c117822d198a547c6f1465d8806087410b821b1992547c706429188d64ed49a440658012187403282910ce225a43828e251c4234cc2e49461051e1eec6ef92e1043a086c8368cc91c1a132c1eb90e725ed0a46032861d0ce225a404f80092a261a6c32e822f24f608b410b87bf0fd2120c244857726421d9c14785fd052234dc6f28041067654423b3c09f06da331402092432a21197604f837706ca09c475c825316fd0196004868f2a26176c004865d1c12019410e950a80cb382471a821719c2085c1098e4707ae3b3c75f8ec51ae20194761475d9a8e34cc10b8d2e8cbb1c14147873d12b211ac6ad40098c3a544c383870303a619743b386710eba3b2423085db0c9e348c1238e29088e00242358d5112c233a465a8ebd045a085c7278dff07ae42f4a844cb58d263b6a4b0c4030e0a14bc29a822f0456085475e8e4f1bfe1d542fb8d4509d636549b38ed909a625823aec65d0c3a17242228cb519d20164018875c996b1874222861b0ece1974a898695008219c438383770e0a0d940e985d5203232f45e2846b1aa209c462ec0410a4e20e607e9251262d1d9e32e861d2a2625bc76484451c521a0c63b465daa261874201865d08d220e43b3896f1d7210ac2138e25045a0634725496f8e0e1c0c9ab4839aa261874201865d08d21c1c38285270e0614d40e98671107211842ed864f048e34f462e936712b210ac2238d05045a342476783d7098e35d469284a712dd317630e846908c2544c38387030bb6193c1238d3d0b6231742238d05045a08bc10b8d09196a34041eb86011a4a1b9c6934c5d8c3a11a423095130e0e1c0c2ed864f048e34f42e28cfb25c64a3462e4d3d8012346a67dc5db08c200e401b8cfb2a363414767822d1a11317623487e7090520e6a89861d0cba1a523e6c44712b1197623487070e0a074c2ea865d12fe16fa32ec5d508d21c1c38185f70c12191c3b3837706da0a5432e4767888a19d462e465d9bf6389433e827917911876a8987070e0638e473385d50c3a39ac32386931ce9187671c8e671cc21c1c30e86710cea4c3c737461d9cc2197473784690cba39bc2f587671c72399c2ea8e612a261c1c38281d3178a187422488391a1a1f3404991db0812379c029805900c617dc6a08cd11b0a03f40b280f28cbb1d9c30d8e391cce175438383770e0a0d940e985f10b7e005c0f582711c72399c2ea81d30e0a1c1c2f885bf002e07b40f5828f1bce544c1bb85271c22085466880fd24a2) (ReplayFast.packedGroup 6 0x1c0c25286c903f10de610b822d1bc50b4e6b282171ac107e671682171c0507463798ecd1c5a18fc3428c91042e07e46f540df80f2019400494ef0f3e178442983e10a5e0db429385350b8e108c2108eb91cfe3aac06f83d71d9e38fc75f84c31ae23ef4252863f03a20b4c2fc8ec309c2133456142d39bee38841bb836d052a3af433e8279179d07467558e7f0e0e1c1429785352606180475e8ec309c211a42668c7a81bf01e400484231c42108475594ef1c8e084c6fb86010de23b0a03cc00903a201e406f950f001253bc73f85f71c2a08546f540df80f2074406f822f1c29037e004879f00f2074c2f086b50c0a037a03cc0090f3e01e416e81d119aa33ac959848319c101e60e880090bc2074c1698cd5256601e2169c1d100120b4ca878e15045638f2169c6051999074600494ef03a217dc66680090bc21e7c16e82d30e0e0f8438281d1260653bc30085f7094e0de497b44a780ca3ae475e8461147a346a1bcc22f05a7100c383800907c21c142f081d1260653bc30085f700ca214c6728ce119d233bc230950108d20b4c31f8fbd2a0a10ba169c109145d074600494ef05a6074466494ff0cfa33842f88ce883a30b4c1bc86850cfa136c00481d129dd0de6169867100ca0024a77879f1c4a25bc21f837901be38821bccddf0ce21c0c2f88e2908d238d49eb85770e590b4e032800929de0b4c1bc84a71c4a388423085f11a0a28f471444a7801253bc1698379094e07462f881d0894f019410a8dfb1bfe118451e8d0086f30ddc1b68cc9198a33842f8829519d211a413c860917910b4ea5986050012037c3cf40799992338435a859c80cb0194169807919c233242ce82d300ca01e4670800910a6186c1bb836504e253bc3008cef199a4734a81407985a60024a7785c700f217f41bc8e7f094e38521bcc0790012214c30d837706ca09c41bc94ef0bfa0b4c2e0846b0eb917060468a3280f30024429861b06ee0d9413882d300f21a542e0837909ba0234517437980121e7c02783e106e614d40e983788b83171c2e08e848b8f105c00445c185a6186c34a80790012214c1bb836504e217842938535082e108473f8e151cf617041168e3d07ae3b3c7448d690986170e2528c7c8b83002420b879f009e0f841b9853503a611b469f837980ce03f404992cb257a166c6b5811c85a7002403294ef0bc6181495985f10bee0de421182d289bb11ac2348d5085a733546648ce9198a1844234827926f6476a032c61b00ca0b4c00494ef09ba4acc2fd869489bb0024a77860900fa10ba169c06500fa0024a7782d32a1e0de4217852f0a6a17c42f985f709c2136c26e82151c3a38547188469099a320a26ec52f0a6a13846f58df308d207e464144db9c5208546ff43798d0619d471085f11c510b4e302806500fa00243cf85e103a610bc35a80de85233b3c26140df80fa0ddc1bc836d199a08bc7094065801253bc03285fd083e0b4a03cc67f0cea3af2032c0090826107c03e861b29de178c429837706ca09c434a80650d0608bc10a8df70c0233348e68e7f1d7e3af476183db00b2171c23486110d3e10244ba924c80cb002420f861b0d2a214c1bb836504e2104c03e94ef0bc61e7c1bc836d1c2a38a471083db00b211a430886750b8610244ba8ccd1c261f1c8e6860129f61f12004c1d30012187435a85c100f2180c06f92b3052201f403284db1cce00c422292e30f861d4c950843109ba363c02a807e89b7074c004861d0d6a177c959829100fa08bc71686e70862136c718461d8522002495982d3aa1a08741178dde83a308546fb40df81be0024959829103a63884712821d0bb61ad46ef40df80124acc1f182912a261c140e9822f042a3ae46fb896f01be180c9b34009852201f421582910012396c01880652a26074c2ea861d1d06172422292e30f7e20bc0e8824705a63a14315867125d50b4e33a937c83a3002472d80650c3a3a0c22282910062172497187bb0baa0f64383870503a640b41de80170b7e17dc0e88deb1d12086416e8e3c85230194a8980090e0e0ddc382836503a60a442ea92b31cb633540209019197a0b4c30e8e8304e211143158e85178a317429c462b8e0e1c142f885bf12ca1a44746461d80124acca89896f0d263a32169c00905224acc70a80652a2619c4341896f1d050a46004829119aa002473f8e1505a6129a29cc46d1a7d0b4e0048e7f1c2a0b4c1168e3c85a7002416944a7842e37aa148c1d30522129c29c8ce50bb61ad4a59459d842e331229cc41b07c6544c38281d31caa14e437986ed1d9a3b744b780df0bfe4d9a29cc3e30e0e14e41bc852f0a4e074c7578eb30bb61b9c3548eb4894f0a441f180652a261c1c1bb870506da074c75c8e6719c211842ed8d1b0d6a16fc71084471bee17ec75e829504f202344f6429187c60194a8987070e0a149c29a81d30522129c2ce8e671d7a11142fd85bf0bbe3afc20d8eab097e1284755852f0a4e36ac2c7857d18c516762ce8e6f0836074c382870707c617ec2df85df1cc5167620d81d30b3a1ad42ef8065088a18747168ed7051e074c35a85df1aaa3acc03295130a5e0db4293858f1b5a071c2be8b27045a06dc728902b1b2d18762ce806d0c064a8430e86f31c3a08b4721461d8a5e14d481588f48b3b0f8c383870503a616742fd85bf0bbe1874701841b0de6))) (q (q (ReplayFast.packedGroup 6 0x1c0c2db85a90a4e0f841f287cd08b6192429c83e10012001438185b70b52149c1f2845b0c920d942d885bb004a03d486986931c32088c74944dd8e0616dc2d4852707c20f943e6845b0c920a2c1bb83650a5e0db42d8801f0b7600944bf84dd0a7203cc07a81c5052a3f0c1e7453987c20f94293896108b5137614584dd0a7125861b2836d07c60f841e9869312c11f3614583e30e061d6c4ce85b70b52005c1f080250c9e3324066862b1d063b247358e971a3e11a43e6462b802e009406680090e060f844768cd9000a39843158d1299b311e443f4cc98eb6267439d85b70e0616a4327828b07c63324476844b11d225644bd82511c2a11a4714497b801214bc293828b07c60f941f38dd508d2370a4acc009000a094470c444b80120a2c1f183e108f2001474d8e611cf23864238844b1a86344c07e822119b123b64bd89590c4e23b2664c28b0d2a00246e88e25084a0884672473b8b6e1c0c2d4864f0a4e332439d8e9699bb0ddc66e453985160f8c74285391cf1117605f845c99f7001467bd4a9297933ce110820b04463c9a677c42502110a2e145899d0eb7142c3ad4ce9a16e433410a8f0a99cf44fc108917e92430cfc93548f19242077447847e789da17823e1c36724850a2e44c83e107c638cc145869112c10a2e3e1896d19ce38cc3e1896d0b6216a400f801707c23aa4753919d19d21f9c903868d23fe088c10b80050516458a674c8991c6633a44aa87c3118225b42db85a913fa02ec4d3864f1206189c9034ce98b6e16c467481cb11aa22643378ceb81d6318a674ce3319d21a446754ced99ce25b2675c89907c60f844b04ce98f8625b484d8ce788f225fa670d0e1225e085c865496587c20f9c09d89648bfb03ac2fe47c3913227b4460461d8f861872263c18b098d24fe49f86d913253376004826c99ab1834a214cd180120ddc1b2826c999b0e0c6764cc987ca0f8422d81a6998b15141c194e099730ae476548af8a8222ba65ac1dd0015320e1548e9498fb4b3c1e14c6588f21612631c08d020d31769248cf4980b43cc40c4bcf8c764e8a5e4d13b237e082c8bc49fd8e4e2ea49d1863d0e42157c1ce85a90b760094a0489fd07aa12e42f04bc580120a2a5e0c3e30ae6059c0bb94a096f702ec0824b278d76496a51ec1dd055243324f6c3e507c2157405e845c931711ec9c149818b5216ec36586cf0aae25de393863d251d25d6393881092e3494ca27496f873a1b2a4b4c39d036525962ac84c692c30234215492b8aba501a48fc39705d123d635b883886070acc19586d9060523ae8de82211ebd232e86e90c7042a3c5a443c3e507c2191405f928290cf0d041ea483987064b5241ac38724be441a418c08d033120be1f083e70aae13023e1c6b70f851f9e8f0844b1f111f9623c88128f871ae448f47c18a1205223d2c2ed03160b9a3b6cdf51df91d9e40c8859220d1d7640c857e8eb7178444c473b934e1cec4b2862711f11cee310862311d11296252918c8e2315bc27140d38766034a383c36904d51b9e1d892f08d6b533c10446b38ae2154c2c8458d8aa215bc2c646a9877250aa315c2550c551a7e29083c68cd711c44bb465d849e3e32315c44b11d118764c586bb1255185e2b383ab0ed917f61dc81c68bf3142c2ca45e3866a513a18dc33d063517861f183e1011a10a22e3c5610ace158c2b283e307ce232ca3b89708b870a9434445c18b6216a4306459d8aca158c4b8453589e6023444344db89e62602253c4f5131d069e0d3895908fe25da0d3c47908fa259207ac1a701e90c4e01e8312894b46942699040861b0c3441a44838b4616b432543f580aa4e121bcc38f21a50b4e363912085230e2431185450e21086e2e4946083f307e480e84d1212507e626784cd203d07462a6858e81bf0f541e783910e5901e63fa8582807700ec1fa40658aa2535a004c07900ca3a3c00494ef0f3e074472082dd1d421bcc37480de83a31bc437c80df9d4a17cc749407981be019403c8e9281bf107c004407980f2019472094f729ea002203cc065001253bc3cf82dd00f2180497a800929de01e42fb80651d2501e6032800900f2107c749407980f201940048ea50f3e0b743738ea080f30024a7785f300ca38646f782171d25019600480790842037c00494ef00ca074430083791bbe086c70641d181be019472980df29d60196032807900121784293853507ae0a42032c52f0012178403c8417084214d4a7780650c02138442980df0c0a3ef438383e10e0a4c0c30b950103f2074464882d31c523ac41168e4f07ae3b3c76b84a51af10b4e0048079082e1084a7780650c02037c0fc84691cf61bb474541d183a208b416984691c7a39ec74584d103023622169ce851db2133475841f981be00242f08fbd00ca1c1c1f087052606540442986050c2e32320e8ce151c62133470e406580123ef42f080790842105c06f860510a60194a80861703a238546ef8e291c3a086c2348e0d18fa0f5c7678e2d094a35920e8c00910a6037c3028fbd00ca185ca8085e100f2105c210821706f237ac6f98dff07ae3b3c2348e030b863582032c00900f2108406f80651c3a085c6f940658012178406f806503f20b4c1718ecf0cd5019629780090bc201e420b84210a6a53bc2fc84e11f7a037c03288530e0a1c0c36481d083f300242f080df0e0a) (ReplayFast.packedGroup 6 0x2022455c38f0aa6409c45583c68e77071c70f873a915f158c43448aba9ba221c65d48a787064aec1e2489fa68e12b214cc23b0531227611d92a705330a4c933829904d5226692492c685f71fc43b842f785f60bdc8a742f9a0860be481c48918116021401348878126011400b487f838e21ce1ae81b090cb15442b8839d078e409ca1e8865038a024c00b403b8b9a128c01d46138c2617ec2df486d87060abca4548698a82160a422c48b0ac6135a417c15f02d202e23f3c0491a4210042ee87228c2b185404b843c802f005c80847cd802e3cda3d2c0171ad51d7e00b8d7c82df005c0b7459b802e166a3adc01726d103be00b80ee81c3005c070473d802e35ca39dc01713dd1abe00b86ae8e1f005c39e46b5802e270a339c01726cd198600b866082eb005c0ba466b802e4aaa317c0170c5d193e00b92ac8c93005c994462b802e337a30ec0172625171e00b93028b7f005c2df4027802e009a1fac03107e916ee24585b18a924dc22d4c5cf094d1676595838915c5136e2fb8de4894f1a4c324446f8012088c10b8db6889700246dd43e78446082c6fb43e3888a2dfa1f0cc8717aa195465340b9802e02b405c430b802e02d491d4299802e176c39e4159802e0564014428b83320c2c0c84209953a2ac2066c2af10d900961bf933e802f1d6c4ce85c7004a0f841f38017134e23042a28d03094e08249458298802f22641f183e1011a005c2848428802f23043ad899d019a009400b88d5074e171c14d893106fe129c14c8189866a31f200bc8c109b6005c460401f876e059419e875e802f005c3ad899d1782171c1f1801f0896424200fcbc113261d6c4ce8017131e2f042ce85c705161504277848b213a369c6d2848508de25fa00bc017281206241ce855f05361d6c1f183e1287e2ea4391947b003d005e3ad8bc1002e171c2d885a90b761b7439886c9216642c449f861d05720cf40ce45c78eb600944ce81cb11aa2f044c988c109b6171c277898e8b8f230426d889913da25742e38ced0afe206442c87ef1182136c012898f0412122c14d94091262047c35d8cd68b834e24a0445b781d650ba29cc7f10fa9136e42685a90b7606bc4b789648413263c1ad89a6834f0e0c36840cd92ba27b44574025802e255200fc735002f007c3ad899d0b8e005a00fc0cd051617042634017802e08240d388b7122214e4145801f004a03ec26d82a51fb5069e066838d113218ac104875b133a16c42d483b325f62e141e7872d0c1a221c0d385b7102e15fc276844b105e061ca2145b7913208243ad899d019a4bec3968887034e244429c9293134225b44bf8655225114e6488864f036a14e400bc899041203342db85a9002d193e06a88d5019a0e3410485b10b520ecc9d283cf0302061466a401781764ebc89e8647002d14d606a8534802f03342d4801713c209bc1a081ec8c572264066875b133a14fc2a28543197e229c44388b88bc3191c13745c989e615fa19dc3af06751706066828b0b6217041d8823b124235722e0c0cd0b62007c35a44db8caa25fa263c3b124ed082644c80cd071a0a2c2d8865f04120ec411d8d5c841316c42dd80cd071a197c36f84db0b52007c00b83e107ce08242e083b3170a0f3c921893f03da26042e485210bc2187426384be8bc345dc89c820b237917266da85e08b83033400f8025118203ec5bd4539913a036c4554535a0e6385a26ec0bb04d5136e066828b0c7a1c9c34b433b86761d7a22dc6b71145089e4228227043e088c1059154844f339c1068226889713d426d436d81e60a5a0f5c7b909e64462066c5a907c6005c2dd83e1019a22649d7808d085210ac27685030a1218141b687210d9207ac225838b0f861e92225c75b133a22bc225865f06fa22e430e870f10ba1d1437f8337113d112e2d885bb0dba007c1f9893f0b5216ec364861d11d6232a1b6c3e107c6226404685c108550a662e3858281eb0e3c32f40cd8b52005c1b680cd03d60012066c0f506da0a64066890304a24652066c299019a0db4145844b2332094434088f888970a641f183e101ea10ac066836d0ce623e412a82511eee462c9a2866b1fb10a6607a85b70b520334325836d23f2088c8cb40f58b82033607a8299002e033401280d119de178207ac869019b0db414585b70b52005c1f0802513fa193c07a80cd089607ac002845b1e9e3ccc7718f491e9a11c62e4905688b716dc2d4864f044213748cb444b802e009407a80cd0eb627f41c7899d06da0f8c14c84252032001432f8d3927da1484a51844b09e623c207ac38f033e023407a444b8b6e16a4327828b07c60f848ef91e523e2464c8f985c920ae23b42388f87268a3fa207ac36d002e16a40f5800501ea16c400f810719ee08141f9930b07cb0a24186436d8eb633b44ce4299851616dc2d486990d2a1c9c32740f58eb626742db85a907c6007c1f080250e0603d41b6864f08520f947418eaf0fce14d414c8b8501e50f963ad899d06da03d41f287030c5623b422587e712f623a41288e1c87cb16dc38185a90c9e3a5c31588ed12b2112c474436d8eb6267429c80f506ca0db429383e507c2116c698869307a514e629387030b6e16a432494370e75137643f88910c4e21ca14cc28b06ee0db414c8ec91a963894238827b120d03d614583e309ba3a6c73c80f51a8611c44bf40f589ba)) (q (ReplayFast.packedGroup 6 0x8bc852405f99b24282003c007213217147da805f210a400c23584031b5e108c20f8f03214200b410a907500fe1d2c970840703f201d43aa873f2116087c83345c58b8a019c0388f030bcb41d410a90848b8b42142e2906708463c0c6d7873f042a41d22e2d0850846088478143ef84164212003c4152125000622286110cf217942e283d908d2196c000936d19860fbc3e380070072419c314900305c70b8c857465b88d2184432d87ba99b31be48454cd58a8a1ae442587b899930e74a53487383860704290887298fb068c324837488bf1e7c22f45e38f6e178a44ec3b504760a4c0fd87030736227432481a3253522761cd8703076a08ec1ba92c111392f2619a89c297830e0c3b7924910b21eb440b9363078a1a0c2c24a49853e29225bdc8e523d125b6493896c908b13bc422476989fa1da239fc0090e7d25960048dc490cb259443242d3872e0b4a320c55b0c8118562e8932686ef0da41bb44658012119222ac4550c290bce3da82f296a31c049f34309876a0c22558c3911df129261d28dc68f9b0e543e649fd839651724f7c1cb284d1c361c2870c91b30ab49ca42d180120b4239ec1cb11b107962e781e485af002416b437786ee1cf24f6c2e304dd279609d80c693c30e94286851108ea41843f1834719fd270e63e85829133226440b49a787361914884492792e20e6c49349a3817e37224d0c70326b523fe47f84dd912a074c0eb88bd073213724cec551123715c4285858e8a6b14d448d4997854e19548dd488d83aa22344cb9151042246ba4cbc20b044645aa4b8c98f12e207540e9897f9c76023444a49718b6616ac306889503a625c410a820b042e0234789497183a607544b890c1045e0234783497183aa0234679496983aa074c4b0cce90416088478f402b8056005249dc47f277924b619482b32735249e31e949e92471594969491b9f5e3ecc13c8fb0922f46e48c191b70dd2062c8d1401da93e14a400e490d8a9a141c98c470b8a921adc278870a921715140e58383066a25c43dc48db839615141e988d7a5165312437c4f31a0d07460e8854d21510f4e2a28dd285ff13d443442f98a8a160a13ec1bd01aa040a13dc27d04f6450a17bc55f12d1005643783d3002a0ec41d7835d0b6616ac2de81d903a61b7c47f890d053a0bdc1a082e502fe05048cf83d51c161c9c30642f783aa0d0446b82f705f240f217bc2ff05ee44fa46bd18505ee410a437c86f002921d60ea81d321c251548c3486f875e24ea237c68d21b50f9e14e81dd21b90f4e00a83b1075e24b447f893b121a07540e9829d03e6077485a402383ba0a748704015802a1c0c4d18015004616ac2de87030d9623fc1b283d307ce1ae449643e78e0616e40e98dd71c5a094476685a904463afa011c01506ca0d041e7401d83aa074c00e8e211b7608446ef401d83aa074c23783e71b9900560eb81d9002a0e441bd8923011a258200ac91b1216235c1c7838b030e0f3400e886f0b5616f40c686cb002a23ec43a84c4802b16ac2de86cb002a074c01189a112fd21d6211808d10e9235e48d81d703b20dec0468922803b242c1a0890b123616ac0ea801503ae00742de81d9122e0dec01489230d9603f414988d711b638ac70082771aa5245e1e685ab03aa16f40e986cb11b62f22485c8ff12360f3c1c7838b10de07540eb85bd03a6089c1ea922d132e1a4414a8917124e242c0ee829d066e433248bc1d303aa089c211861b002a008c313899d122e117c4d0c08d019126760e980150046023406486b912fd265e0e981d5044e263e2d985ab0c1925fe4bf825504a643724bfcf6d04a23dea48dc86f1236263c1c5897f03aa074c46d8e2304a23c6c10a90ca931f0f4c48dc1d703b2246c1bd896183a607540c1491b879a0e2c0ea85bd03a6089c91681d303aa232c3b682270b6616ac30691cb19f622cc2be891b0a1223ee47d8960923707540e98f3491f71ae448d486f805e49a443788fa894f16e42d581d503a6089c2538f4491f70e2c49688fb12ff16ac2de86cb03aa074c465c8cb12fe45341078f3c90df00bc934838b131e0f34046886e911b07540e98ce090df265c437487590ea16ac0ea85bd03a60774365888d21c244ac10b90c6932f21d42d585bd03a61b2c0ee888d2275263e0468875066e263a4c9d0ed2302093c7c0498f87aa16e42d581d503a6089c25390ed22ae082c8c0498799d22606797820f227d248e00a801d0046067c06480288057075c0ec838d293e00ac1bd48b392461ae44cb488d911a1ae443a489b913622ca4bfc22104163caa101c38d002a075c0e980230406527a4bdc1dd226925be2a7912292db16e42d592410732191ca4f426184c240a48804965833e1c0c1ce926891f71ae44d148db91b61ae447d4961924e1aec4c3491b8d6e246a4aec1650dba0c92030c1d520d6074c82a81d52102083c77d8181084a1074211901b20fe061c83e907b00c2133c80085cd2701256623d91288ed31b1c3b449558bea402249fca4913b6279431089e6926300241bb8cdd04d6244634786ae8197006400780ca904b054c19586d907562092483cb510375235600c800f11a9240e15c833d05d123e638085490f4d23c61dc80eb038123b62a181cb074e23ae31388a691d30a7c97448d58ae2166c07381c29183441c94593bc9173174494848b78882) (q (ReplayFast.packedGroup 6 0x1c0435b8661a1c6203232dc57322d912be257850f0965193e15783448c9347547ab821922d518de11d835f057a09b49338047004d124e15c891e89230f741ef87a683a70fdc28485550276340c2999393092612440e980b108ca1824218462f873a157c9af4629873202ec93346138aa21c8a308c2e5278e02722e6c12b05c916fe1c094c88b7b18fc94045b9873a52622d9c215044243222d5c04b1979005600a889c8b53005463e459b802a221a253c01511a9119600a889086cb0054417430d802a184a185c0150e750b9e00a88aa85cb005418540b9802a02e200bc015002d0b4600a87cc851300543d24227802a1d7a0b7c01502dd080e00a859a83f300543ad40ef802a03ba0ecc0150ce5075e00a866082eb00540ba41d5802a19aa0e9c0150c5d018600a864e80bb0054324403b802a1ad2015c0150b7d009e00a8026803b1b9438f4015802a0ce444a801d011a07e200ac1d503a60074113803b0b7216ac101802b00ba0054186949f017e249c349864680bb119401581d503a60074113803b0b6616ac2de81d905ca0b9c0a086c905a21832015c20303aa074c00e8227007616e42d581d70b7a0d741b18365005617341c9839711c216a404681f9094e0cc4144893300c2402c02e88ca8b9b0d741b2802b08cb244c101801d011a0cdc0fc4203840621e40ea81d3003a089c01d8015071a25b4349949e840707540e9801d044e16cc2d5846510f2080c3064465802a21e200ec01d117901860a085090a6501764a686b7128d007600e85ab0b7a07640e9839502720a6c4268dfc803b007402e8060803b00ec2d98015071a007430840618b5616f42e686cb00c207540e9894d08ca232c04688788c2300ec1e5802a8b9b07540e985cd131e25fa2e6c06100760b46393895080c300ec2d985ab03aa16f40e983bb00c238ec4c785290686173430882d10d96232c47d813b11790b4601d85ab0b7a1c94168889b02761b3c66445339a2214cc42845cd83a607540308cfb0b5616f430888bd28121b2c46588fb0ab2142499d85cd0a5615f42c788b28c2307540e9905520d6083c77d45e5835606b41ae85db8a420712030c06107760d0c0c08187077600ec2d981d50b7a076439888bd0aa60f1c1ae8325280a1b72030c187077600eca04834305e225c439282d1113601822e6c1d503a63d0a2e2c2211e59166610a8f1a89bb166410a82211f6d00ee01d84dd0029087e109821f1e0d00ee01d805d91fe0aa44a8403b90ea00ec0ea81d3030e388a01dd01303aa074c7118875111a45448708423084a10748c491a7232200ec2f787bb25c201740c0904489771cdc8da4471817a0422232c6b912250fc62a9940480031b6400043ef864e1d3a1ebc57126650c360eb81d309760052171d12705c6459c1078f5285c708a41088f2885a316cc0ea85bd03b20edca15895c851b15f40024289929a189c4a14265872a0d3212fc47d0caa036c4f089fc849f150c30b42438d3a456487a820f1e8d08b68b29125041e3d42111c5452232441a10dc33721e1085e19a8838840f151445341f983aa074c67489691301055e429804b0989018e27494b080bf156c391405b8bea00d603b92a08067043402d8738800f1a7c0e24001800e00047814007806a17148524001806a42941718001001a00cc83a806b000e42b401a90a51b5e36c423085db008252348428f6103da2f14132825f045a180c845909305a20c341218d19051a3ed2019c0350c224292003d085006a42946d78db1045e085c111822d1e0641d4833908b008209941034001806a4294003908f210a08bc10b8223045a3c0c83a9067211600047b0882908e218a47da400187ae42bc01a90a51b5e36c40198207215a0004849841b00bd000684c8035214a001c000908e807316d43254035806a41d41f780391e06337c01c8f03083a424c01a9075000e423c031815707ae400c857880b0f764b84836818103f1018e845803520ea084c84240398bca00d60318f0321321cfc0318f030eaa407c02a8007211e3364801803900fe1d34946880b215e500c01a8f61239a196a01ac007211e111c01a821b07e2419c006849905ba18dc31e865080c7001c8478cd9200600e46d7846520ce018c14490851f6a3d8484c8007211e111c1278a6b0eb21efc01a428980c63d846d7846520ce0a3c84290ad2132093c003908f0cfa24146724063800e423c6d7846520ce1734035945f0bee37941da82f119b2400c01e8965051e0a24357841d212610940af90a1203e018c66e49659f6a25946708ce5883a424a670d01f00b6001c8478daf08ca419c2e685f71bca0bc466c90030806337466fc425214133760fc938092cb36bc23290670eaa259266cccd919ba061c7814cdd99b2055c32dc65b20cd336666c8f030e7f1cfc8454cd99b5e11948338965a116087c8424007800e42944b284231e05001e00382e3a0ce088c8424007800e0b8c4b28f030842017a4b2c0070b8a429432d906702ae422c6d7804d19b2407c4b2821920e9336600385c5214a107c32d906702ae01f40a581968e7f08ac842465b84424212308c21721090fbe1f790668b8b08bc842405f8de64282003d0850b8a108400390a50b8a4284308906700be0f5c32d405f80be429232dc6f3215d17162e28f028c530a3c8564611800e088c85245c5800e) (ReplayFast.packedGroup 6 0xf7c25587f30fae49f404f83d912fa07244b544918d3e16044c1854712c50cee34f833b0a7e143428a945724a219844cc433b934a0cec08f83d907be263425587ed0fbe0bec09c869f092223244924491827204ac09b811f07b621140a588ff06972414439433b8d3e0f7c1ed833b13062624466895b0ac60bec0d585e50732052c47784d725124e8219dc69f067626644b188cf092202d4054834b059a252a248c69f07b20f7c9f681ab124a0e6435e88f309524bb4660434b8d3e0f641ee809f016a02a405d820311e623c4313890908a61e24a0b433b934a158c1ef83db05f64fb40d5839906761fec26b814b0bca2324462433b87b20f7c3f7885909521af448c93a111b90bee04f80bb12d624041ec83dd10510b3610188aa84ab22f41ec83df07b6066c2b5833b0922160428f82fb0eb61b4c4b3825529ca027c16684d70ff61f4c0e48978859b054c07a893884ab0f641ef83dd023e04e425586b512521fcc3fb834b06ae1f5c3a486730d7614e4226825505991b4e248858107b20f7c93e9409115a047c2e684ab0da61fb23adc51f117a12442c0833b07b20f744c4889b24fa5024456809f0b9a1b4c3e8844f08a611fc30d875b0e4e4e8a369c56b03360f7c1ed83dd0fbe20240db84d685f70cec17d8989227a23ba17dc4910b020cec2b5819b07b20f7c1ed82fb24fa5024456811f0b9a12ac35a81b71f961fb217dc3d907be23f431580bb01ea03fca72893901aa047ca2082fb0955147e45e84910a3e16062a0854312b5147e45e8491067615ac36987ed102e147c4b3894f039619cc2c0451f87b20f7ca04811f0956147c0e585828da7124419d856b03360f641ef83db07ba1f7c40484d7105e1b4c4a28967039622b46d0482f87b20f6c93e882e8da70f641ed86d3281220be47b894e8da7027c08f85cd036e22b43398539131119ce23c8978836f0f641ed81b689230cec2b5819b0d3e0f641ef83db07ba26644c1896324fa502445685470b9a047c25587ed0fbe202426b81b79b4239640db80731a750cee2b5819b0d3e0f641ef83dd0e0219cc92893ed11ca14fc04f8809092220bc3e888570da6052c0a9833b11be0d4447988b512c5237e1ec83dd11c622d44a243518e020d4219dc33b126a4e8446f46738e121c042b5819b07be0f74330945711c2202441787ed02a619cc07a89368cc31a7c4c18661124922f634f855d112e22c49d780bd24a249f4495936b025622cc47d88cf133222f44c189250336198247dc11f11f623fc4d248b383620d7448281c110fe058c4598202920b039c071802691ff0f7c46685b1118923ee2b1811f07b20f6c0cd88e11312253c35a88f7839636846d184131b4d23860cd87010a8a0d44470488787be0f6c44348e19292198448a48d79b7a070246ac3b901de0702464c54910f122f634f856912e5198638083d907be0f742a486bd0cc11ad61ec83df07ba150435a448581ce50a21a8c3df07ba066c0e5848486930f7c1ee858306a2205c1a5834910110d4e2a288d70f710d461ef83dd13860d441a98484916b189c22948b38a5a1842185c38f07660c2a456c39d0abe1f9c17b804d097a10042ec8cc891570ecc2ed93a6914f1fbc9c448a588f22322182c1f30609227634f899a8a730f641ef83dd0a7112461ef83db092114e62a3844f0a7212aa339c3d907be19ca44dc60f12b522561ec83dd0a9641749d048918aa21ca42c8482f87be0f6c417488d8d8e4992443c15319ea4b1426b44d58aa2135243cc3d907be441c435c6bd25dd135639285908923124426a480ba4be4e8235ac86b09551a1e153838308f61a1a34fc8970d3e15c4366880b0d6a267434f487589fe5014428d1c50b291a1e32a86868d6b0f641ef89a5131a152439d835b0d6e13b4278885d13221fc404681670d6a12c2000c6e1000120be24887fb09ad202e405895290534e84313885f0fae114a34fc69f11a5202e34f880b11a5203639592dc8b2715c42a9859290170b9c45f47598c36332234fc69f0aa2142c0cd83d907be0f743ac897d112e22fc914839d035e487c93e940b133e2634480809f0fce25ac23d85470c4a397c7d247cd8e52165228fc949273e22920ddc19b07be0f7428f877703751cfe2a9858e8dcb1adc734469f8a161b9434f85950e56254a34fc9a50dca1a7c285819b0e7e4d0c2b0875f117e42ec08f87cd131a1c041ec83df07ba152435b90068f9b49049a1852d109a0fdc688929d03a11d7e285932c8e7f225c3ac873f0a4215bc4a9819b117e4a1485d921f013e1f344af84f10ebd1f3638083d907be0f742a588090fa2215c22993a10c4223da39fc50b0e7e163a372c7590dc91efe4048e908dcb2694372869e8f4b02340c846e58e02142c0cd83df07ba1e944c884f10dca202442b87b9117e503c49746e58a961b923d2c70107be0f7427c9405131a14fc96b835a8ebf02f409d895a8eb7261409d88b48dcb22fc4b586e513191d3e04681948d3f1a7c3a789908eb315b44be474fa80a1cfe2a988be8e770f641ef86b70a924bbc1ad46e582761b76366852b10a11a7e2b5869f134a066c1ee83df0e021ea4430866b0f721b74456940f12391b7634e93a1117e503c95888dc8d6b047c0c8469f934a066c335854b131a1a7645f896b1162225a335c5490cd519ce35b8549095119ae1ec83df07ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ac93e80af004e014c04f811f0da604c44e885672482183ca4d84cb1126289c4ff86570d7620643f78cd70a3a072451947c5881e10a23e1c3370c0e416232bca271276292a246c8c50c1e28ec09889d10ace490424684eb944e11e4519448d949a23044ff406da4a20a6c09c83410b3e4fb42918521015e009c0b5818f00da13ac3e18d7e88eb140c0138465282111ce2b28479277907262b3819b01b611e421993bd102e206494988090fa611d4239848d0392196432b83eb0f8a1f1c20548c78aca11e411148c58262286c442c1cb13a11f6e23c8a0e82eb1f6c9de41318ae626f41cc8131077208ec0e381c501da05d406093870355177e28b85b082632e1409845c585660ca48f1433b89ea311a098c9bd285a059c0bb88c7285a059c4de8131110a50b40bb93f7137a15dca158369067615cc2e285df0e6117162e2865111892216a16817727ee26f42bb81670e6a2214463c13106852216a158369285a059c19d8573110a04c6098813927da140c01e4885a4820e642e28885118b27eca6d91dc9187140c90d45dfa4820e640d0863d0abe49f466483c904da02bc2ef843d21ed17160d0855f24fa4e8c5d484550c8643da16ac5c5219500e616a8fff1992169c01c48bf8d5e49cc7ff48bd8042044c7d4417f82fe4e2a45ac3f70a0a10a2432c3b910c922ce27a8b8c914f15042a18c60914b1e0c1bf83a5046a4aa45ce41e18182009a0efc1df03c2168244ec6552655226e2a18aae912f19544ac4895a4e60b0a447cd9d037903be1d8872d2531001e1dc823b073221cc00388d501de080c71781c6800f05740958006911701a40bc488781964b2a442d031239d2206285934290fb0d74695487991aa14ac095939690ef300c35e8c9490e70e64a094743a6622082166c0af059916863a185a081631574943936b274e02c4095820311a921c630383370dfd21161188fd0905f0e2434e48298c42188c5bb47fb826e0304a7247f38c4a29223f2c70525811f5608e802681a70e9c5a1403381a600ca39cc0d30e71168606985a08f8b034c3e2474381a61d0a3e8c565190d085e35c82168f130ae46fc477386be37e23add3f7040201d49d2474f8c0e0b3c19b93f08e771af42a493508c6f076431b46d38abe25da35ac56d0caa036c963877312b11a7ea04812b24fa50f446a80b1040517062a285c08d3b43a494582fe8ce70a9c1d292d284bf0a9c12f466ba4921792330c3ad08fa036ca6f45e58f5a205c42b83c305f21bdc1e945c1a7424a2c63245798d6220b229cc1e720b6055a258c72b06f10fe61fc9430889f14243a743df8722197a1eec655075a4fd2069c69f01a6266a1bed36b0162030c10188d68693497449640d381a622fa0ddc3490c19034e0dd837d01a50f66042927d018702c40618026869317442e78cc8867706bc1ae942a837706ec9cf89a48377034c0dd833b0d3a0df219dc57d0af2151438083d907be0f741a4833b10121f44227433b8afa0d240cd833b06f9113e227809f28364fb44c6892f12020e649ea84b0837706ec06944b187b20f7c35e910725da12c20ddc1bb06fb13d44c641bb8c1e254c0d7837d0276151438084ed07be0f7429c819b0ace0e9c0dd880902961eb4a3481928a7306bc1ae85392856234a29cc4f313210cee95881af283621c419d88c28a1b06bca0d833b86be0d7405a80a90675125649580bd0aba4dac09588b2807b024c0c88dbd007a009a1edc1390b3e4fb4172816b0102064212ac255285a04dc09589048693189c44a430b873244ca12ac167285650b42f2836706ba039c1e3945305c906de602858281a71a7c4cd81b70a8625ac45f825501a614e44d241b784aa22fc06989a5061622fc1a49409023e49f41ec8b850c1e234c4c6819b0ace1ad444b93af036e17321a4c30b117e0d244a981cb112e0e74a0583db118e06bc46688a50a190f6e93e80a9287a50242b9817503860d4607385cc836f22b40b581b71b050d264a988bf05360d4424a834886a30cd4497430b84aa2642069c0d3132105c62b287e481a722740b888d30a8a225c0bb893d0ae617f448783a901a6254c39d832f131a511c4268901125e0a7c35c883881a74ebc069896a82e3066c2b383510cd6254c307898c81a71a7c4cd83d907be15cc1d980d30616071470f897d01aa26340b882e508f20f6ca7288a70fb916069d0829f275912562b2897c826312540b88131273914e6a0588968a1b150c1ec83dd0a1a4ea4227450d87b20f7c3ea87f10b810d462b3854506a112461c1924e87b70f6c1ee856508e50bee23e857e84ab22fc44e88bd04aa0bec43e850d2812047c09d8885275214e217dc88f09220bec2c0856310fa14341ec83dd0afe204c40c88710fa60e649ff844e8b031a7c445450d88f2220217dc88f027604e4248888510f221da12ac8bd0d3e0954307813b109a4e7c95881af28360d7c1ae80b501520cec17d849112ce150c4cc44918d3e15142a5896285f7027c34f83d907be0f7417d899912c6233c4798701033615ac31388090fa2114a17dc09f07be0f742b182fb03361244380835110121f4446f44918ac6132c4a781cb110e24e4248851f031e03f4286451f82be05a4172450d91fa24a44208cb489230c9c1a442fb85f6234219dcd99120a080c0e04255917a095419d8491113a2634a04811f07b2) (ReplayFast.packedGroup 6 0x2532340c6830d0122be27788ae8c9f0ce4327492786fe249a489c3a712250dd601e8a4085af49ac11d83b106ea0e3416b427584ea3642179c38105e5252e19a8b50920f0e9c48349498396538249bccd11a1524c60e58cc492470e6c31e8722922b0e941d38af291d30e941d38afc919b0e944fb4887807a276a3edc5450706270a236c38315690a06140846d04fd1d96552847d153d1c66310936287d70fb41f585a0840f0e94103470f8f6e16f2373cc1527422d8a2acc3ad0ab10f0e3b283c28c6f0a7c4914207853e189c10345bd874a0a7c74a45818702493a272c38111d10bde197829987061602139c35b251611ca0f7c06d162903165d08621174502ce3ed8a0c80a707bc025c04b008e0bda01ec03d00a646cc01e8053076208ec1c68273170a0a642de863f0166334413690830d22031419f84e50dce4b2c7248e2689cb08ec31b40c5970a16f411d83b1210603140598131071a18fc1368cd127d21c3c97c81ed0f3e169c4a284e48e1f1a44331838d047618fc13693e90dce37943cf84e908550a6601e8299091b03d44de4299807a09cc02988cd170a4fa41d8823b071a0a6497c940112620dec16185a70b5e08ec38c8d5c853300f40298273119a4fa41d8823b071a4c7c331868f12924a04136804727ca3a8a139c03d00a62484029803d0aee252c01e805327d22e142bb872d091a09cca008887126d09ce1d8838d263e1b9c93892730e1e0a6413983b104760e349408cd1261a4f6a466c02f119a0dd2029c03d00a619be30789bc8a6f27dc4e880db146511d629b866e80a700f423a80530da626f2029c03d170a014ca5b88d311ba257229acbbb241911d601e8b8500a603dc48a84fd12a211d419f8ddd0a69245602988dd0a06245492089bc92c71adc51d495f93724d6418784e692bb160c4fb8817249228cc96389d092b741fc83782151dfd254e4fb82a5149514d602980f90a6a27da4a8c9f7149628cc4e886b5144d253e27485f7085525362b291288a6f08fc6bb44e5847649b416184e50a6e0dea272c50309c918de0fd863702b20dea4a5d3e904764d04396471983da1a3c13646338e3218cc8264949876208ec1c68ec706f619943478cd0919b186c1394637857e07f431b44759e0204fc09784750032233216bc2d704d5251e2e79258881b10342f984e6928b14849aa466986de047430e46678cce19a24a1c64513da499249ec42f0852174c975493b8b4e49d2470c341050d1b6e2ff81268cd32384334431f86de08fc18f86db005524e6207807a91831504564434f869e09c2109c8c1292e08ac1094845800a21147a0820f22a5211611294d88c9319244228f47043a456249bc23b071a481494049358b463f1a499d31b0d0247e433d92008d0319dc34091fa925f068c95c4929a06609ba44acd210861084e1098f228b8f0ec41c6931f0dce225493992711d8e171a44ac3b104763a8c98f801b1129078601381e10139249e1c38aa6924b13d4622455981b6156248fc4f518912476a3380db141d226644c923c8ed3155c3b4491982823c0248ac8ef2129244e1d18b0e921f15dc6ec490986b62b22480c4f5157100f601e89bc91ff13d44e148fd8a8a2b6a47dc545154d23de2a08aa091e7010c0268190919b2334059802691df23bc23e8479144523be517847f1439237e42c88de91c710bc21485d30801238611f827091833d048a9821522f51b062d184008d4f28c423c8a248d130e641e345598ace516a27dc5a51991089e27a8bb0832b4cbc5f686b717c900f6958803c810b0ce41518344807b15dc01e86892482289c2a18a1b00a628cc2b28c6510461edc0ca89d1074e4a7c4ff850301090656519856500a64904513854318ca208c3db8a1b007a0a6ca1589ff07424a7a042c55f0d7e04e4460800f02d636a42078085032a089c19e86de8367287c23c8a28828b1594519403d807a0e644708559028a13ec665813b1b2617740d980af02621b0499286a71b524fec0f046c1828a0e642ac813b036602bc0988d9309f6167c46086c108ca103c6d4807b1c360652470c8dd007a4904a1694b72906014c47048c1873204e42cf88c0903f148c40f48e18b06206442c88d7943629341ad8a3a807b0e640d785770e62014c01e865111ad237e4e589c506b6273a46ec4f51475019e27a89ca807b140c2bb873100a64fb405780c100ce167c098803c844f168c2f984010859019e113806700e23c1483b8219211a0b6c107906891af27ec85848cd919a009a469c5450a8228e2468ccbd0f3e10b2422c8450c91233e35b84ac907b1e7c41e84be919b18749b948c989ea31a2462c8230f6e4a7a098c16b026123060d981e1815e078245fc4f51875145e2a0851683130dfc0c485848ff715142a18c788d132ea4664863d0e69195e27a8b148a3b15042a18b228a33140c6d445178a8631a224dc6bd1645014e02989bc88a315142b286550afe532c344405380a615dc22888c523661234396406d89ea01b2226c43309361132246c92127d20ec4439823b033e502493e89a1025622fa228c8c50da6293402988c527d20e640d78a3b2482289c4ff84f5118e28ca098c161004d01b623f85430d6e1884972885d10be21843f887d70fea15fc28c851708a24f8466b4053918a0e6430787fb00da27dc462860f147623143fd848d2812)) (q (ReplayFast.packedGroup 6 0x21268ac29b1379344e2798a4092c70e0453b42f7872e1b1c88f8810815f0e944de839505ee1dec0d780af29060c9c52682a312c620e217bc77b24a2148433682f71499338e14f89de85ef27a450582f7144d03063fa88ae815f04e49f68ce3018202bc29082030386475c0c74d0f8ef63ab49f649a3a1d62b1c9684719a2321c6222fc0bf0c7e117c4d14d0d875a484a126c2b3070a1ebc126879526291e8e41287a3269908dea0d813b046d09661c293d904b10d961b28c8b0171342e1c78c98849b1c043d687af01b2216412647d5810e061c3ea4463a66a118a684c21d1f6d34160af93009a0715243df42599de20962589cb131e2e44ac10e90c69a0310ac43d93c48fd70d7c3f54ce58026003c0bc4b13962608441148f2a962745a41078f548023004458940898112339267fcbfb23b933f64d3836907360f3a628c39b017e1914933910b047a020e0848105010603ea5d9c0b71a1d1f163e282af05462f5a3e2cbb3054a3142334c081063f140c3e2431b811a063a0ffc369067a05b42cf831b063e07fc30e465b832e0b7c0c841c184de09c40f18369047a080c0e281c10a56039c6628668824f1b8409384fd0bfe196a67bc16902be017266ec5a324e23572517c557145d319627e87a48fff4a4c3ff476ba85a167c48242898406148c29081c503860d9c07389050512047212bc3f70ed5043e66e810e83ef0e04632410f84ae07dc0878ce18e4e219a66bd035031d095e12b8b9e996b52fc06881d51b7d322e15e812f2461095e56a810f0abe0e74a04927d023e027c0fb8727251e434c5d4861b0d62095c603483383e60a748a7425797b60e14167938f283107de12b8c52821f32b40878b9e83d317cc294410f8556043c0fb839121fa4fa460381dd0c0e07a46458833196a40b486c8675000932d666b91a920b639da419c1dd05564f7c93c85cf0a52023481085f519f611a486841e98c0e301c15581e9205a33820f4ccd703d246aa0fbcb9f17b6043c0fb83411f760a8461486071c0e0cc441941f7973e301c07c8cb503ee014c56a49598c0e0cdc4ac4cef811a14240cc4ced89064f3a670c5e903ed335e93c8c0683ef0aac0fb4cb59bd22f6a0f4d27103d1262e2848cf0848b091404a83c892b345fc81690cc821f043c62944778ca611da3f1c0eb11e2058c0ae80b90201118e5c393df08c5040604681008f6714241fb9430821f2b541ce834d021e31d23c8c2350b7a1ecc844410f877610fc0874053873a157c9db8052877f1eb41df4789867a0edc3c4477789b24b14a2046a1811a35ba12bc25715aa157c1ce83c724fa173404080e9020d095e12b8bda8c6b07540c845cb8f2a1ebc27245a1876e37e212bc25715aa0a6c6034257973e2b5493e809f046a0a7c1bf833509ca1ebc3c181dd04ad0d2e31a86ce868f08ec5bd42d1867a3382087c10f18e90a0e11d82d083c302ec482834b02c6078211cc137035908de28f818e83ef077486d41f58e6a32d2087ccd718a500de152865508f610cc310854b0e02066c2b683ad12b241843ee87e3068e08dc11c87d310b21e9c3bb879113164a8c74381bf050600dc2e586a1021e07d40fb85a08fff20ec2e143058db20cc40a984d90ffe0c12674d4332585335e66b8ce919de33b2168c5b707720b42677c23b16f62b52676ccaf195a2f6c3438c8a99d3335c3268b79195a1ccc5cf8ce7855a46d2672c081004d338615c906299bf027c9f64cd799ae337689e8ad499b3036c44b4cd799ae32b23b7c76f2881335e5cf862515aa157c93e940924a24e7c66b45bf866a16fa66bc09f023e301c64d8cd5855a4dda415c33510553316096813d004d33062af9251273e32d69d18fad17510efe1518339077d1bee37f84d10df531f608494bf012603ea467c48b119d1efe24587be980b189c60293a098cb0aa419c83c0980b33f442f4bc5874a085a5cec6d923712dde2b494148883066c2b584f1091611025a8c7b709c92c8619a84e492fb11ec2b6897c94d701741374a4986c2090469c48eb867249823bac54b11d50bce96380db0eea0bca51cc05d020528be1cd872320e2473a50ecd15086123ae14f83a511d5283e36c8cd493db13ac87d48a987561b6445449e18482009a4d2c85725b221723d4c78704b91d663588759198d110622087a8933f0884892455988f215624cdc479088522f61208982903b0e041bf8b608d171ac41e9462d9482000450544fb8d1620720b7c3b304760b42030c70324fa50f403080a902de23c2168c0eb1d6e23c2030d27d015250241ce855f033e0edc24282e500c20b4445e862d09f51f462b187d093330e041bf8b56932311f4555498f8c4a31524c6c4830a51262615581dd21b12616a5a8a1893070ed4982483f81ca03a4013468b907e1a2a099c38f27c604cc172498180da277a4bfc3a903e650d224ed2a3093a4b924bec2a1046a0eb4219865527d51eae2a187f50f564f724bcc171166925de23c8b3292e71894872497188f211fc55e496d846a41924b5c565105d1146152845092d32ca423e8b2092cf036c62f495f949a4e844f44639969a4e84577427b8c7234b213cc95f04f63f6413c8fd292cb2b049638a628a77159429d495fa332457c13b8fea92bb0e041c18b7c83c318740f0425f8396097a29dc54318c9137626e853a92a3257c6ee494d88f2) (ReplayFast.packedGroup 6 0x18fc05f81008c7f159c2c188230f6e16f44f780db1715146627a8c8084f725c401b8a3f150624642bb87310b3e24743bd896b072618fc88580bf17661874a71827b03fe443428c491d9892524c27a891c95070eb42bb82f71892150427a946701b63102540c8fb075a519c06d8a9e94ff30fc61d882f16d524761d6891c92e302bc4b84a65817e284a52ac54514c125c63bd8a628dcb11441d28565165e2b943728b3291bf237c3d749698712508434e490f8536298a450c54114b51fce67c85888cc325c4559420984ca08222bcc47f12d111462a28541167508263bd9474806f28fc0578a650af200dc0e58209167e2974426877b072a0a6c59b8b2500da2d02104c0370396082453c8a5e841300dc0e585770cc229e4530845109ea296c48c82090d0e2962228c1cb14f229842288a588cc300dc14d85878396298a01bc037189629e45524037806e2a8c426877b072a0a6c6218c3300da313201bc5770b0e29e43308a55154e228427a8aa11232082454f80db006d198653c8aa7153e114623e84508b0f0a6c55445798af2329c51f8a65015e1fcc48785790b0d18f627a8c7a8b0f2a8c12f8aba8af328fc48780af14ca1fcc2c3863d15b21984153825f075a13b455f89010a8a24c4734848f028215e431b4661854e097c0d38abe8c7b2a9451f8aa70cc22a7a2c3c90f015e28fc53287f30b0e18f453f84f50ed2327a53fcabd14fe036c559854313dd29fe55e92c701b649244f787ad0a8216f4562888d14e518f651f825f1581161e0578a3f14ca1fcc5528a3f121e02bc53287f30b0e13d431e4587953e4b1c23e858694fb140c851490f815e28fc53287f314c520a60578b1e8fe72394487857714f20a6c39b8a7d27da1dec04f864d21561fcc6528b95040e31aa3f9c829172e1fcc6364a7d8ace2dbc62683890d3a21346214a798a060f6a487c29b121e239453c82a7053e2baa53ccb1b05422b82532c0af0aee290401e89f514ca51d414d877b0c9a1cdc49f91b494cb290401e89f50aee373a528c2a90da128fe1138ba494270234084499185720e5409c93ed0a3e335a113c22713ee264454289f1a4860d9c1a0838b147d27ae81a877e9323239454245c38aee4fca1a6c5031061089e4c880af0b86089c0e58a51109a1dec57b8af304e62bd2113ca7b13d60e54426834d11ca089c5d68b4f02e22eba2e1c0af13222bf42b385c3074e0e0c2f2869d249216240de814b01aa29fc27684f313e22f444d68a6514262a0451cd3b30282113c0468951147129960a08a7c9427159c1c1869d074e2f445098a7914ca0cbca2649f1909a13cc276856707061a745e683db13e129fe4c883830ace0e9c34e85450b061f6c40c8327065e21641e986b1150a0e5409c931d109a2e9a51cc9391471170e057899114f6213438485c311ca27aa53ec33d089d284e53e8919150126465ee829b150925fe967864e913b054c45448438a6e519a41dc3830d39170e57885670b8520ce541847d14fd069e2a281a68b872ec45da944b0d3902be05785c3174a39745db46fd85422272356c5af1425170e4c886ad156a03e45c28bf71812300c32a85c316c20e3432f8bdf0dc20a945ce45c397ee302432a847d0aca2e1460184f30b8620ec421878d0dfa25fc06a942f17bd1ab63568991015e20cc22f8bef170a0e3432f875b0dc2300c5fb8bf517be11e436c81f322c120ce55a8b85076626445b088330ee70cfc3b9865e9067300c3708bdf0db22f7c3ad883296a3020407381068d5b26444ff42c38d5a0b0a55ac991015e2fba3c7c6fd0f1d25ae5538a9f14d225ac550476d877a1db24c8c0af1322397468f8aa8932302bc72e8a1a8fb31b6450546fd8fea1f64922857e8dcf4ef455c463d8ed22a82185c6e71819070632a8c40815f02bc0e08ba4815f0c2c0e080af077615dc39a86fd17ee18f454681e119811bf605781c10df91dae1978d18861707040578bf70aca1bf4185863d151a2fd460181e100c2150c23c84f316c22f7c2bf832f16a2208a37ec495151918f61858565151a2fd46018c0b03c211e45b08813053213b42778327180204ec418430b84aa2a320f0c30b197e21cc095852503c1070605781c11a3e2a120e0c1c1015d18de4b88990865b521c87583a5156a2afc53a84790c6d078e5c1820718b507061dd85771a3e1e240e0873515b22a6c0f18acf0dc21b6407c8ac10caa48da0f1c5031a3507063c48d1f077615dc1968ab71536150c19781e3159e1b842b184f30db234ac53b8393158211e42bf881b0e8a1bf43588d2d0e6218f449181c117661daa696c2a3238134ae3c48d1f065a2a6c55b854303c62b3c2b18d2b1581078e68f8d1b03c6349c56084ed050229da561c4f309ea2b0a196c7891a3e0cb42a2854115b62b241cb86c71cf90cb668f8ac1065a29dc6938d2d1a572b3c2798d2a9a5b347c560832d14ee349c68d817709da34ae1408a9a8dcb0a7c3724d2988f215fa34dc63f29c6442c34d823f26b9349e2b28ac09a4b48f455f476b81560a22383c381053e39b20f1c3930ed650ac05b81e30e0d348e647865519610cb605f83930c7e0702140c235053e0e9419681f309ca1eb43da878d0fea0a042bf4d1fa4a24fb405a80a90511346e3b5813d0ed6059c0438190815f27dc05789fe9a331b6438540af9a2a02ba68bc8230f6e))) (q (q (ReplayFast.packedGroup 6 0x4234115908680274cdc6f8807502f20fcc009877c84b7096c50c40ed8a064024215401f803e03b4478816302ba16dc07583b9010e134a076c01f01d6041a00fc3b90e320ae40b2801f067a39147c181fd285619b4a17852b01da33140c7811d11aa01049b082ea8e330ee4a15862c8c931504457848b269518fe27a8c308c032dcc22d8c488bf72b844b48b1488771ed43fa94c4815b2874218860d0ba2173c678409d8482039421d80ad0139170e0448107021203a405c459d959a33d454c44e78c02139a2bdc76d1be1156695b90088a3314648d344c980ea132228cc99f1ea1134e4f08ea28923412426991e4877b19241de8242869b444414b829324e649c42fd837684eb292c0ffc47d1465078e23f87188393054c437414f99ea054c924881721f65314287857b115100de0a780370c7e2b3a01bc14f006e27c4567414f806e28fc057859d092207fc0f18fbb07160d0467083cf06ce09d41b4874311762b6c54d8ac1029e0d34564414f8e02150c35b8473102e206492488591a1a4b940a7861b248e072213ac7430ab1078e1c58341007a34541d6819b137a27a409c93ed046a027c0f141ff8a3207fc1a087430716197c56c8a9b15820a9406d827483ff14641c589bd0536183c9f6809f149626f401e85c303fe26022e1c03d13ce25f4518451986820e2c32f851901f22d2c58782a50662460a0f1ca4d12be1c041c4862703c5167601b8a3f0b3a170c3d58ab706821d0c51347ab8e421dec1a0838b10523eec921836706d2442c2acc55915920bd65608a7715b60bd454d45c38b862adc1a0829b0e861eaa2e1c5c310521dec1a0888719fa29da443c7690ef61bf61d6856715b22b2456084f501b61bf423e86550f1d20a63bd89bc8f57288c51289b3110e337c0ff434d82820d323bac5670d3726ec34d89b68e87167c09c93ed015202d417281310102063a372c89914651a6e41789aa8b3b00dc248c0af0921156627e814113d512464e883410a06124228ccb350caa2d2a248c34d011a284c08383bf8b36065a196c29b0c1e2cac2ce869d164508f627a8b3883ff08d415087430521078e42b885f01b21e1c1588d8d04b900de0ff8a41006e28fc057832d077e08f40e585430ab214640f184908cd72b34a448a9683c723940f18c848a330a6c248c1cb0a86156455d423d94822974472829b27da2ba411e8b40877f07fc1968a41077e313455188e5109a2dbca3e8171187911b652088e5109a2dbc4178c42877f0a6c551432d83fe290401b80af164a30cc2b381cb155e0bce472884d05362574630869d18d908f604f8c0483ff07fc3358a3f006e0efc11e846d065a0dd40e585430ab20eb4248816d067a0bcc28c8141089d12462a1849109da24040e5856715262afc19783830bca241c924814b037a035451c44918396159c2c188230f6e072c5498491157d0cb60e585430ab22e2c3ba832c88db1da40e585430ab21464179c1cb0ace345c2c1423d8c7e0a6c42681cb0a86156409c81cb0b3e08f41ed93ed09da0b9437282f2847b072c51484f504790efe0ff866b147e00dc3d588c9105223d41ba83ad039611b41df924909fa072c1d68567037a1a6c2c448f588da072c51f83ad0ace23d492492c7155523d63d685bd0bca2df2414c829147d23263b48829a92223240e583ad12ce519a3d5c63f109a04e40e583ad0ace167c14d895d28ae1b141ed93ed09da0b944e186e5810205ac193818e8d8b289434e8a1e8cd719ac4268aa88d3703540a58a388cd700dc5548395027206ac33586c50d360e5409c81ab053629e404f89d91422261431384f510c202cc3d546c594f22832335c29b14f2286231fc8e506e9096e4ec882f142107fe4148037147e02bc0ff825b05fb2134531425b85fa243ca24825b0cd62a7212dc395027206ac31f825b0d3702ec01e425b872a04e40d5809f074a167c12d82e5010205ac0c7832705322b7447a8ae684b751fc4e5825b137d18fe1ca81390356167c59189c706b62394172886315c602040b587b7031e0c9c27241ff815e28fc01b882905fa243ca24863f0d360e0c1d281ff14b11a6e01b80af165919ae52d827314b118fe426813905fa0e0c4879449074a167c31f83db11ca4fb427682e5010205ac0c783270dca270a31fc03d28fe237c95f42fd921e2d320ffc56508f20a8c969403783fe25c401b8a3f015e0bf431f877b03960eb42b38acd070619ac9638aba8c7f15dc52082f70ef631440e588c10c7e2a8431e42fd83fe313a179c567075a1f6c4f789c301b60e045c441ff92e202bc17981fe85eb0e2411a8701075a066c27a90e90d6e215c42e924901b21d1468682f505f90bce104827b83962aa20ffc27b12e200dc51f857703fe1cc434d877b05e61b140a084fd01451b1655a86c48d370e4c34d837485e70bcc48e891913464b1c48049a3a1d60eb42b392490f5a16f42f2894389ea2e4249cc4f513bd0bce0cd85130a8a2afc54c82f314e9247687589ef0da2036c14f8a6c8d8b0eb42b38ac7134627bc2c1829f01b620645c48d49170108f6469856713de514406d8a290d3a28c20ffc577072e18ec2ad82f71cfa1b142cf9251118224742768ab506ea442c05f826f1766187411e81ff1286377416e8131010251b449c4ab58a322a8696392490f5a16f4541c4f5172524764f780d5137a) (ReplayFast.packedGroup 6 0x6742de86b111b6279a033c2c5000200dc2798067058a075c1798001044e0eb401b85630b06341c40c814b02a61fbc060811f02723eec54c88cf1529019e16281d705e6000401b82ed00cd0bce6b18ac685db132c6894067858a0d040008227075a075c01b856328ce341c06d869b02a604e417980671405007e00f8541029e281200fc3ad0ac6341c2c1801f02a6208c3878a0083af000414d88c1058a00dc11384cb1586158c0578583102e49244b2401380262c72060c3410635007e1d684cb02aa341c0a989d680030004060801f05f900060eb834500020cf41548dc0800303044268001065e04a40eb8345074e050417684ed09e62a5c335861b0a660bda197c0c102823c040eb83a7068a0304426800115b60bdc2878a9085ef0cbc66d8627156d0bb615481a682532a640a78acc8003075c1a283810002030442693e90ace05042bb83970d8e2044838876905ee1a3c17684ed0252150c44d814f15210bb61d38d7b098a0c9c429944f228e0bb43d683672492223a1a2c0c1109a29da0ebc0c1109a0382086cc4d029e3052000c0c1000221340a0845b06da0e9c08682d3067a075c64187ad249216240a5844e83af02cc5398a710876193a086c36d074e116c060884d03ae043464187ad0f5e492442c859d068a1514a668cf5159504361b680c1109a116c08641d781824fa40eb410d94ce0434538436d88b6030442693e909ce0b4c47d836d298a2a8a1b6c0c127d2139c1698b73103221641b644e788b6030442693e909932a3c0a78aa288b70304426814109fa1da426483a709ce116c2a294cd055223b47808ab288b70e9c22d87b50fea15ec78094868af7349456b44e7a1d602cc53a84e714e6159c24794e7247a21b43d7885907a61ac44168aaa89cf208c3db886d14e51326060884d27d21da447d848f09fa05045348aa7099221843fa93e911f6159c3b285848993228c9d082910d6220b461a445ba9a62b5a1b6d3e906d90d1654c82911855075e36188108393206442c8b4d27422cb2060c1c90182007c22d83bb03ae114400083bd161613248a294bb0b06208c3db834505522bb441d8ae68993030453c800088db2bb45738adf24c1116e0e4801f03ae4fa42fd8b1c85e706640c784ed291d07260608001077a494429f829b08da0e9c53c81c905e6531440c882310b21edc64183c485e730944758c2083930e9c928853f0ace072453c92510a7e04e4495829b08b6160c2c2863d08f20bca22dc819104621643db858108b511b60608001077a494429f813912560a6c9f4856709ce51f42368583102e20649248859099111b62368c4c89cf159c060800124a214fc1ed84ed0b06206442c829b27d2139a287c2a911d9139e3008c58899333d418540c5818a2dfa22dcb8d06b62e5a1e2cb6706b62d921dec33d13210db662b829118b1075e14d80c082ab13cc45940c194ee030400f8a62825b2ce42778b3e8253159c2c18817159e317454d40c181c2030456440e1a7d22aa2060c54109ea0e0452840019a2a0002059c54514e90006000801f01824fa442680b2818300049f489b08167096c2b389c480cf04e41ca82b9067a40d2009cb15105e2b82000c9bd109a007c4de801313a20e9c2b39451000224e446982a912920f143d69249037a0354689859f08ca3e6c36288ed0d4d004e4de8067109a234c0094067937a04e41ca83bb0002007ca428067109a0eec0704067864e2c2c15c903480270ce40eb40019a2a004c19e8341064e007c00084ed018204e4928877b109a064429f814b00ce04a41b680b30c2d04a62b3890707060e044a140c1800213b40098341064e03042b38129028206440a589b121d6241a094c7750183007c4d440018002004c1a085770e6229f2000c013003e290409684f305360d04520833d064e0304000812909922802094c9af021b33d43b887fd0e7900060a084990682290419e82c5290a41fc8008efb030a00b480d810d00aa04a43b1937f00020552060c56309ce030447b857a8183116c1de83450f6a030454a44e7a90a22842c188230f6e0d144e2412d80260d0419e8327003e344c5208563025a2134273850f11f615ee2c18817249233d4500450f8ac643ac1d389070fb6054c54c44e7a90a29542c188230f6e367c4e244c98756054c44e850f1a0d116e1d3856302a6341c48385410702277a1dec2a913ad0db627a8c0e83af159c1d39451138504b652084f311a6158c0968583102e2064924885919ea075c6078c1508b62d8a0ebc3a70fb62822096d48508a2160c40c882310b21edc6cf8b1d162a3a0457040e191be0d12009c01f0aee03840cb8199025a04f41b684930e060e5c0eb801302d615ec1f985a30bee359c99b436d81c2066409e819721463c1484683bd099208c41b644d389d20fcc2fb842e899305b468944939fae1cc21e8c4e909ce0fca0ebc2b91c8a1d0c662401382f2004c03a876c81c313240eb83b5057239141e88703072e1d0c66284930d7e490c15c8e450e863314389815b076a15dc0ac80e103fa1cd4782908d043241da1e8c3b503ae15dc269838b07a1134e2bb873709a63c120ebc1d70993140c316436d8992429a0ebc5771fae36cc00f82b91c8a1c641cb8743198a124c0ad87130d7e075c1da815901c207f41b64743834a22f238cc5770e623c142bb873109a7)) (q (ReplayFast.packedGroup 6 0x2bc24a800105fa231c62c86bb071e32641f342f598722dfc63c8c5f04b603d417a428181d6125412a831b17a909ce030811d01d602bc12a8495281250f493e811f025602a44828203274a15046278c3906523102030c11d04aa1254139806119422e4c6408c69217e05c2030c11d092a03ac1398bd1077602bc0008577281249f40fa811f013e01845c98239184509ce08e80eb015e095424a827302aa0a0417e8b8a8503047412a827302aa15041dd80eb015e1f4424a80010aee502493e81f5023e027c0308b6917160bdc5bf427384e6047407580af04aa125419687d1217e0a7c1d28541065e0a0410b8c8e85031504140432f842e31e2196c2730776047407580af04aa12540008577281249f40fa811f013e018411c8c270a82307c60d832988e60c2e9a38b2684e704740758255092a0c2c18d8bc7177a09cc5e9431b97962f0c4cd8bdc86170eec08e80eb015e09543e88495000215dca04927d03ea047c04f806117aa15042778bcb17860bdc5d542fd9746231c5bf42f788f215fc40c87950fa61d6449642f5983605c46164239846a0a7c1bf83290b96139449687af0d621e0c6e58cc881d717f447880eb0a4214b40b1815d05ca184411c802685e72e1450d42bd91ba21a214ec00113fd09ee1d28a84823b04744de41d783ae325208ecac90a8204745c2829d023a33ac2a0827b1509047615e8acf155250ac1d08ceb015e04741bf8d270a820bb619a88fe857b33ac08e88af10461edc53b8aa90b7a2a1208ec11d13790ae6279825a83af158c2658c6918922e4c85f8c8102e232843de8067193d0476564811d2922075c5c2829d959e13bc146cd27156e29dc560817115b61ef40338ad883af0474a488ceb03ae05dc567866d0ac2000454684ef050b2adc53b8aa915822a14140c4790afe208c3db8b2083af0474a488ceb1a4e000454684f503ad09fe2b181d7956e29dc54d8aa915822a14194847903ae139208ec8c1023a26f212dc32b141d047608e825b04f71f8c0578b8504f62b0c13f8ac9002629da13fc7e307661dca009cacf15b62a6c35e832b0db2004a13dc7e3015e00042ad8721072229dc07c93bb07be1d6c5608ad9153619540ee81f32189096e3f18a84848713bc2dd411d955204743f180af150a0e9456d8a7703e30a7c10b41db89de088a0ebd2cf0afd04763f180af0002075c336942f02ee12140b283b70a5614b406a81db0c76366c79280b907d22e1c15e811d158637e40f8818b14d229ec14e81dd21a907c60bb811f285e03545648a77150a2b3c11a829f074a13bc24584ab0fda1fdc3c687b704fe13940f883ee83b72aa46938ac9158229dc56c8a85159e08d423e82ad074a1954277878f0509075e55487e3015e349c5608a9b150a29dc000942305020774146412986824c2a060c6370cc100061628001015e33ac0944001800204a40eb884d03b60302104cb49163a189467341db89da0f6c8a240c18182075c3bd829b00022d34596800112f1075e0008a62838f0234083810901d2039426980d1008e0676788857d19f5050e67294bf255e0342045c13d01160662094c9bd24a214843bd93ed053606741628129015e0ee4a1585db038e4c8c9a28143008e075c6da8d130aee1cc4116902b0eaa10b20ebc9bd053621341628129015e1dec9f692510a420ee40e39323008e4d140ce866d0aee1cc483c8d0f28e20fcc121419d87160b141a0819d058a4fa401b84cb044e0d041c580010cbe1b84577829d161e0cc4707419da61602ba094c00113a103060008aee803f05c461d40139096228a000c01f0002004c060884d036a08240e58c5916e630e448f81711881037e04e85c2803f007c060c9f10716004c0da857706820304921865f06ce037c56482c5006e132c0a08cd719ca3b2a06fc013058a0bd411340c18682124c1ea40138536004c00fc27b0001004e2bb834119c2007c00982c527d2089c670829b0df902ce2b38ab700cf189423f84fb0afd004e14d8a768003004c42682c5000202bc53182c5000200dc2798013109a037c2a280c100ce0b14000822711f602cc2de87ad24924b1c55f40df802621341628001006e158c2c188230f6e089c1d6946701b603040338a6d0b7a2a02060c2c5000200dc27982c50026183c0338001006e132c06085451f7604a2060c2c506820e2c0098001044e0eb40a08d070296335c1b383ce80cf0b14000803700ce13cc0604067858a004c426806720e2186c16986c7072e000411383ad0336050401b84cb0a26132406f82350b7a0a7c1c087910f5a03640ed8de081bf053c53340c1858a004c426806705a6000411383ad006e158c2c18d071046054c3db80c10b7a2a3a060c013109a0b4c5334067802615dc4ba8341003f27241b380de80270b1400080370ac6132c057822703ae007c8a284510b06208c3db80670182004c1d294590b7a51941de846c81830b1400080af006e158c0eb801f00ce1dec22884cb228a160c40c88590c720cb2033ca5b149e20bc530401f83ae0b14000803705e613cc00f8067058a000411383ad03ae00dc2b185831a0e2064411815310b21edc060813912560ef418585bd0789030606085bd12d5030653a8a6f06b629a200fc1d7058a000401b84cb11a6344c1628001044e00dc033801f067a0ae40eb85630b06208c34d825b0f6e) (q (ReplayFast.packedGroup 6 0x2043ea416b80c20d2408e816500f200040b0816d02d62c3417283a30566506c59d86bb066a0e04196924b03ed0f2643593a0863f502493e85cd01024e7c456831e86cb074c030800106ca2cb41e48a25121627e21e4c07902ca0e5c000806103a60d9459681cb0ace0e04a2b83c907a60bb61d381cb05d90f4e4858c6687932fcc34e8bf0872f04ec27e8ccb222a012405481310f490d960e98a2706930594a04927d0b9a074c9cf88ad0cd201e21a2c34902590c6e2b183fe85f30e9c0e593a10792218427687f505f104b61d194c680f3074c0008079148204b4179839713d904b6030888480f30184a5d81d302ca04b41b2939f00f20d14637407980c2074c0b2812d273e04ec88a831b297600043fd83a702760f4c21d93a107922184276807888770e9c9cf838118160ffe2798bc887a74e7c1e98c7887df14240c843d392162fd21e4d3a10c4e215c66d9249064e1fca1b2c12d02ca01840e980010aee0d941e988a707de1cc432890b110ee324c27a83c887df074c4538165115a0f24276927d28121734040842900e6318a1e9c00103a604b428b806102ca0d9427983c993de0f1606a8c6286cb52ec28e91450b0620641b287ef2812047c5a18b09164e2cf21a2cca90b82321a096c16503a601840e5812d02764e7c88a831b813e2d3459693a10c4e217c3eb8cc7166904b609681cb00c252ec0e980010aee147418d87310ca245141b2857f165a2d341a2885710ba1fc459e87010d6e3b7c45b848b16850ee64bb8b2a86cb206442c8b4d068b4e841e9849b16010cb60ee8b068637074c03081650aee082693e80a9281204ac1ce88ad0abe1c0c0cf857504121c8c1e4843d25b614f2104d40924fa1734040812b0abe1c0c0cf84550a7a125c2d786a517521a4c08380ed086104b60e5816500c2074c2bb812d273e1ccc326820916960ab431191b484130824595412d839601840e9832d0a3a0c6c43087f502590cb60e98165000215dc0fa412d825a0cb459e412d8a3a2ca409681f916610cb6a5d85790afe13bc5a141d383a60cb450d42f780020bda15ed29f16b1074e0b282bd02763c041968365068a29040b282bd00020e5c87d81d304e90af61a28365065a00041cb8a3b0ace0af21cbc8230f6e0e9c94f89fe86fb1d9c457436d9ece0c921b2c32d06ca286a1a2c06106890d9603081cb068b0cb44e8432f8d7a441c97684b2865b0594194c0bd14250c6e5a5829116990bf61d68bb685f7065c3e0818e82cb059455442f785fe2d6a17ac15f1915059617a816503e203542b383a7037a49243d68001253e2a32176c56705d90bd663189bc85e701844e842f183ba2a3214ec14b120d0a3604683f71e0210a420781d4850b01845774281866628f213fc3a70ace2f22139c4f317f10476030811c84b7159417d41f98aca34a20f8c06114c505960308586823b0004584405187fa131482d805080c307c40b280612836027c9cf811d13d2289c4af8a4d10be189c3eb81f883ff00045b041f180c205940d7941b02760d7c1ae8d990a120df20ebc5ff2011059608e89bc824f412c8fb84cf23cd04760ff8061024e047405785450a1a075c5428a7704f607c208ec165024e047400085b70ac615145ef8c1f183611e40f5416582ca07fe03081a10a1a2b3a093c0610a1a06845678563024e0474030850d00022adc5468a9b03ae150c2db84f307760a12093c16505e204740938060834350b407380e303aa059c63241278a1a06845678adb0ae650ac0b3848f285a1c0c2ab934f06ba14f40718127283e1c8a0b2c16503af0474030850d156e2aa42a184f3051905961dd856305e20474030850d00022adc546854309e61b6413f854311e2052c560880f08f2443c3d0411d80c200040b281d7023905962aa866d285e12140b2852d01c60d946458463004e075404383fe83af15cc0b384fd091e138c99e86db1d8104765a880eb811a1eca058c2b91831007e00f8b6c80c3018451d806103fe0bcc0588061023a29042b184ef01d602bc0eb811d00c202c45209409023e03ac05784ef04ab158c2a084eb04730c2c2bf41f99466331c51340eb891613bc2b18541000213ac2bf88190fde07e4075800116c22fdc5fa8171181507e61dc81a10e0650242af943d24fa07e41ce811f025634e425682410d620dec5d48cc9122200e20ffc0b100c2047411c8a41285a1aa40bb85b9015e0eec0ff8a4c84730eec058854100c204742b184ef053a13ac2bf881910b2235c27785410ac613ac2bf88190fde502408f8b2683ff27dc4e993cd1415075e27580eb84462932058c06101d60bcc075811d00c2157452087d1217e122c05880af03fe29340eb8a1a83ff02c40579409023e150450d8721164e292c3f781ff0eb903ae08e80610aba1504075942b0d5205dc1ae80af078e06c408f809f0472293450586bd0b8908e64f489f70472282a075c3bb023a01842a08a4101d602bc12a811f281227dc1d28a4d13a6085a12ac8cd000220741dd854113a60cd459387e1078103ae08e8061217e29049b5869f01d60a74526825b1415075e9d3811f0b6102c60588a1a81d719b40b2887880c303ac030811d092a095428b81d681d70004139865100c2047424a8255217e03ac5cc8ca9190e05c463740eb81d602bc24a82f505023104647825b01ea307a140c28101d6) (ReplayFast.packedGroup 6 0x21843fa825b150d008e00f8001072202c4877872707aa1c740598a8d00462a12058c01f002602c456c811d00f2007c1c8816502462a6a0b2cac90d7604149ba94d0823b007c00981f101634ebc18f4067867e05b43504013803e0004009854300ce063c2b381bd01ea04740e981711026059443b8c95033602c41048c1c82cb4e8442b879b033606dc0b241d399520726650829d185904762b3854318164e84409885d10c21fc4601811d180106f60338013031e159c2a18adb10262b249d0885d0fe2218408e8ace836f122c058418f80ce004c2a1843f00c207240fc8b3482ab1ae40ee9130823b1c0435b844081634e8442b8701201a0f22033c01f00c200041c880670e4e197c1ea871d016202cea04818b030e1462058c001151a047453140678026018400080b1297602cc0338ca72812047c2a181bd193d02ce0338c088163004c0588ad90a8610fc05940b18026018452e806114be158c033c54300cd004e00f80610002004c9d7815501ea2fd45968c6f031e02c4633418f853a306a0aac01f0026502408f93af02aa31bc9d78c690a8206f20aac001003e4ebc5fa40139592000400f8155151a1aec3288013067e2adca1182f10435004e563801282d70cdc0ee860721e240b48e84155803e0184000839102aa1c8432f8bf514ae2a44556829d155d05964128c2282ab07c403c801f07220474091c33f26161bf4542411d95922b3c14e8a9a80f30004546401f80f2007c5b9410d8d76150c38093fd134a088a00fc079143605940008155003e059408e807903a60184a3e865702460c7c2b3833b0b8229fa00fc165003e0e5c000806103a601e408e8165003e4e7c0c79473027644540b58583103221649d08b1d021a0bd428f82e501020fba0c7d47316222f8461b8567036d007e08e80790002063c3288195213e140c00f418f83a6059418f816503a601e48be811d00c200040b5858310321e546249409023e2fbc35d82ce8247059408e807903a601840008b1117c230c42b383850d761a7417f8c37103250243ca8206823b01e450d807903a60594000857703ea1c240918627046e023428183970ca2065408e857d0746480c9058693112a042208ec397032a1944281808d023a484490d818f0d2604ac6318109085e01cc172423780f20594000815528fa007a0aac08d05ed007e000806100f207d4384854502464e8442b885d0fe205ac409817110be1e1c0ca8155003e4e8442e87f110c21c042208c3c8413146c0cd93a110be1f5c42e879710ae189c1c4870107560cac15992c927a2036424f824b08a505560b58627071215143808aff162e2c540aa848b088e22dc1ac81dd04b9048e0fa807903a600045f093fd0d7221743cb81231866063c103c11f059d063e281808d033206440b6834282470234000816503a601e40308b1117c20e2415c8c0d024630c409d91150a12147c0c841238a8a159c0f584f327fa21743a287f110ae1f7c35c819b12821c043df82430916047c0918121095230bc21c846709ae052c0a8818f0e720c9c3dd92df0df507d603c8165000207d410382090a060e5c3288195067647d423c8c3e823b193439b811d242a13f411b420983ea074c18f8164840f07d403c81d302ca0c7c61b41f580f2074c0b280610002081c04681f504122c746268259188e0bde09d91150a1233bc0c8851f068509660cd8bed09321aec3288259187d0af66808694853b1aec19587a284b3150c23c843308e63a7c5bb88168413074c0b280610aee4e7c10441f5800205940e98079040e15dc0fa8c4d0c9a1cdc08e84f3242a142411bc651032a48ba0fac1d302ca00042bb939f03e9081e5f08c3718664e7ca04917d1862047c0dec6bb164e1fdc3a482ce82d7158c2b38b1682ab2bfc58b86bd09de3f3208ec627131d04161c281dd27a101e60de811d020a072c03c815502d60e9c0e588c482ab047403c8154837b047403c81d313b505ae29d89dc82ab00044ea411d820a01e40e98165000206f41038237023a0e5c2a183a70396159c0aa890b128505560009339179104762a180012672072c2b3811d0f6a1fd42c184ed02d6055208ec11d046f000499c83a70396159c5af869d0bca2d6c924813b222a16240a5832d16ba053c2798b550fb60bd419382e5010208da103cb5712162df20dec165020a01e40e9939f037a150c103831f06fe0e9c0e5856702aa2f22103c1d300f204140b2939f037a150ca04927d013e047c1d381cb0ace000417b8b5b1032208c18f87d30fde1edc5ae925b0d62332430d8cc7057906f6000899916ae2dd42a082ec82d7023409d8cef03220c9c14e4105850a01e6082856703960d942a181d300f200044ff811d0f6a1fd42758584823b0e9c0e5929e820b01844e8807986ca01e40b28001069204742b381cb074e05ac10393a105f2215c92481bd01aa041408342078396159c1c08207065a150c1c082a9129211e41768c7e82d7150c0e5856702d6072c2b3838105520ce4368890709ea052c1968bfe820b041404085cc840f052c199890682d70be4103812b026e28fc41f8c62823b0d9408e825902d50e8e326940c84b34e8442e87970c4e0cd435c82a903ba09620b5c11d0692059403c81d300c200040b5832d16761944a3586bb0a060ee48fa432d827613f424781af222a064c0c8835f0152))))) (q (q (q (ReplayFast.packedGroup 6 0x95c48040cd874e159c419818881630e9c2b3837f0476269c19a80c1078501b6036854515b601b4047c54301de2ada036c00300a20dfc0368d27158211f43398a8480db004c1418a6280a32b64001805100da023c2b38a37103221646668ada811f01b4028808f15162a1c23e82af1261023e0368051011e28fc01b82a704be2afc27981a6811f000c00983930ace2b0423e8adb156e0e0c04780bf24dd01b6001805100da02c451f86b5158102c6001805100da004c2a1847f13fa035400a80030ace28dc41187b7019a2a6a036c013156e0e6c2b380bf0c8a499c51f825f150e223455c897f05fd0146009801f14c5000e009857700060144096913d017632fc4728347073206ac958853f023e01b40d081cd0162311462a86bd0486312c28187370ca2249490d40b18ace066c009913d017623941a392b1197e14fc1cc81ab0342047c0e9847f016205d4984885710c24a4c3fa8cd9117e15fa0bac47f0ace30fc623817519b102c623f8bb517621c0431093090162215c42f87d7089a2eba0e9c577186e30c435e82431866140c39b86510c7e486a0e6c00300a2004c096913d25620e640368b1d162207bc58d41a197c22bfc5f68beb17ca28fc5f186210ace066c23f843319b21f743e98859093a23e2036c12d002602ec1cc81ab023e4ac41a388e5227a01440018577039606840368b4916722ca435e823d0e6e19440e680b1088e3e82036c013227a23941a392b1073206840e58cbf0a7e074c0368b4d054e2f12036caf700da2bea0e9cb2b15e6245415382168343072c5808b05160e28fc3438b02825b2aa42c3805180a2004c0f08aa880a3004c0f08ad900260a0c0f0827b003e000c028812d199a218c3db8024825b004c0f08ab680a3004c14181e101f2000c060801f0aee04b439a805103a6078c0d08ace83c7004c0f08d2705061b9c4cb8a8480a3150c00981e11a4e172400981e11a4e0a0c00f881700a24a4ca1780d51582225c54241d380a205dc56740038026490455480132482161c21f80132482000a0e6c549065d071e2778648837b152c0f141b98a8607e20dbc45f284506761bf882a831f0e9c17e417191ca0ef20b2c5b70f1100de16280368237046c1614157858a089a053c7030c65029614f88a4803b1c1400e400380260a0c0da80bf025a1c2412385770e6603e40ab8aa5039a2a7c53d87790caa1d5c7ce80a7000602920abcad9025a1c242bb873300260a0c07c8a85132e2b02096cab715b603be183801280a3208c3db8aa906fe2a1454d82a70259007e14180ae8027014400f80130c1e29da056c3531481014600f80130cde02b4009850900a2159c00f860f00c200040468c630212035404980b3067e14e4033810500f60344877813f0092521c262819101de1ac40a588a310ae49240ce81b881df318c04680671516071c077895a820b023428483f7051a10a44aa8430815b007c009860f137a041438485770e5a004c284801f0c1e00040468539015a19340ab8a89156625cc4bd41578c460bc489a40ad87ee02b2082c013003e183c56d8013003e19bc00f83910026041400f801300a200043078a8d15b22adc560897d0c4a2a14869815724f226344c4410587220412028c2f30002004c284808d003e318c08480b300a20cfc033860f00c23c440778a5280a3079c99a902f00a1055e0f3905b0a12055a0aac72d21a5041604685090c820fdc062ca1d0c1a10c2009c013172605540b2801f018a004c0828a7701ea4ebc5b4829d00f22e62062c0c502ab004c4f440c582aa05c4000865102ca004c00f93af0aee1aec326872d018a48ba0b8c0131742055400f9409023e05949d7801316fe2a0c23f8039063e2e620b2c01303fd05560098a76820b0a14009c0131476007c0aa8001002627fc0b286bd220e21743cb80f5020a282a0b2c01302ca293208ec19b13ee047450541658026007c1c881650e4e1c840aa927d06f240942dc9079040213d4393940906f227dc9e1818b234e459413b8ff282cb004c5258001002605544ff84f52812047c35d874e82ab004c4de40b18bbe088a01cc5410ac608e2011c02328c6094ca744023a23a19748d04013803e000400984ed007202c49d780f500460234631807904e6342c03380ee82470efc0cc40ef83ba33ec2be8ef720a6085482a40b3811a0efc418407b811a31f46314039802613b400f800101624ebc01c86510c9a342c03d84f5193a2ff45c7815480f7008c00984ed003e02c40008039016603ba01cc08d071e4ebc0cf8703281250f493e88ad19820c7c09580a905ca048c19f817d079600e41bd8245107e0d34216807b0bee06ea091d409025649f417288ad011a065c03b842d037633b4a198cc8823b0eac4b640ef80023002059ca21194102c6564802389ea004e009801f0162008c9d78079811a140c6318109012602d409881910b9a19a420784010c1610ba033c07109a5008e00f801300ce008c03c8adb016603bc9fe885d0f2e1ae408240ef952205c454940b3804601e456d80010ca2004ca1180b30d720f9c54240b381be058435c93fd10ba1e5c1c281dd066e0b3c164811f05624fea058c0230026007c000857701620e3c077872d204a342c2bb872d011a140c6ee822c8163000400980230aee1cb4058865111861ae435d8ca081632b1c6058c090522) (ReplayFast.packedGroup 6 0x31c08f8243036615140018013007a01b2063c2cd29c9021600f8037010a004c9f49241000600f452084f3018e035c5138003002600f4520848b0ac627444ff819b0219031e0018013007a290495884f327d249042b185450afe206442c8a3b220e110c5fa4085818e021406bc01324824ac400181b2810b007c07a8003002600f452089f713a20c1404240c7802649040018a2700264ac40018a3b006e004c001803d08862902060c701220e1af44d240ad86ba071201cc007002500de0018037149a26f450d86d3002500de01b8003149a26f450d82752812047c265860f053642fc51d803913fd02160018a0a8003000c00089bc80c30ab44f44009833e04e419e815b0012260a000c003010a000403080ad27d227fa056c0010026001c11d8399006e067c4ff8a4d14362744056813911b60dcc0048d5e80c300040098007006e021408b80611242042a042c003010a0e74381819f0002004c01b823b000e02b600089ff13a2260c0a78a0a810b000c0308145035a00da030c175000228ec50d80130a820dfc00382ed13a100de009800306e9000600189f7000200ce00189bc800300cc00080af000604b4056403382ea05bc00080af000604b428b8a410182000c00f8a4d000604b452080012812047c01986d300c100ce00184eb0ac6000405780f9212e055464f86551901007e0018a1a8003000c4e889bd0066004c00f860f003e00041cc8a4d143606d446d814f0d6244845054033825a2902000c9bd13ee007c00080130372183c1ba94a5144e286c4ff85430181007e4de801f025a29044698a3b13ee2934009837d115e13bc1d6839913fe2064683813910b2054c50580f512061a2c50d401f937a007c000863b19921ac40098375018e047c0c48a3a803f007c00089ad29220eb4009839b06ea28ec45784ef1046341c3db81531416021450d87272049007e2af800100261b4c49186b10ace145c09690bf0b06208c3db8a41031e341c0a694671476289c50d889313ee071c0bb801f01ae0fb40198763024900064e88a4b034e055c01b80010ace06f452681c3028e26f20e1ca2729ce0e0c4de860f143506f600082d3111a282c51388ef02a6093a0abca3b02ae05bc4de4157806e15040ab83ad09de341c0a98a0b0ace289c68a8a4d037a123450d41a7834e27da0dcc9e50025069e0d38a4b00261b942a089bd13ca28ea0dac35313fd069e4fb81a7036a26f4307949a836b0eb40968a4109e6210a0d6c60f0abe4e9c51d811f02a9069e50d8a270a8627dc0968a41298a208c4ff8a4b0f6e06720d0c56303b506262a08177915e122c277889e82eb4ac4009416fa482004a0aac54106160bfa096c03d002501b60368a40823726d406d89ac822f0d4c4e7410b8606282a081d335205e06b2080c1dd15dd03be36c8c1681db080c0e140e78216318a066c92b0256037a060c37f018101761da823b011a0bd4066805c81c308ec1da80151342039407481d505150176081829303f60172066c0e901ca023428481d505ea20fc1fe9431098a10c40b6943b0c2a207a060c3a50635023e101836a80db158c0f5401f91d24a7a001c01300a20334036801f01c201b400980031552318c07485a9011a042405b883f047602fc1c694cf21a60ec404786630d221a3c668826d06f624bc3cf811701da0642047c3b10476131c6ae84e90c120af200fc0c10026318c0368aa9011a0424055801f11ce023c54683410425023e0098c63003e023408480ab01f601cc4738d270a8602dc162808f0afe13b44688cfa811f2b0440b881925261f4c42c93fd0006318c06a806d15520234084809f129a331c329861b0d2e1c9c56d406d8182318c06a801f0a8627f4531401f811a004c08480ab18c6039c05b82030162007c2a1806d1552533c04780c188f22b02058c5090c6901b6009801f07760b140468109015602dc1018c6301ce0a0c058806d018206e456040c189da18d456140b182ee0d0c350408583960212036c8230f6e2a141bf82a326a5000e0098577000601b40608ad900da000c009857701620306396929906d22dea058c0130006533c54d80cd0a860304159832b0162040435c93fd23c6215c42e811f0f361e043a280ee820301b456d40b181622a12077c3a9054a181c0f994d104660c04276807d252d03360098a65156d030603680030aee1cb41ea8341151902c62bb801300060e340aa806d802644f456c80cd00da004c89e80ef14ca03042b38a851582036c05840ef8026299489e8ab6819b000c03680cd002608ec4d381b5227a533c2bb80c101de08ec4d383b123664fa4a678557145e186c38a802f1342171c08d80e501d2029c0ea8e990ae903be2b38ac915361aec27a93bd109e5342066c01327d244f4546406d802644f456c8013000601b4532913d156e298c009800314ca44f40608d27150a2b0405880d5274a04040b1815d00b902c632a87ff112d023e6938013071a2e141d98ac3079e15fc193881b0e8a2b2454d8acf0d764d32036d13d299e05bc53140038006004c028c0bb0c560422001caa915b2000c028806d016223f4001805100da023c058c0b1019a03041e289fc819b004c1d38567017e033423e8abf011a2f0413e40cd8ace0dfc2c285e3104502c600980b10ace0dfc07780c10ce60332077c0b106fe191413f80cd04be)) (q (ReplayFast.packedGroup 6 0x21944e8401d9436001c00e8a4d0d721c041d3819b066a0dfc505806105662094958879d13d21e543a08249015d007608080079436000c00f803b076a001c881804b00d64ac400e89d1074e042a00ec5070276154c00e410b944e152ca56821680d7007c88189d1003e012c1d38553147600f41ad811f10c60f1c3db839903ee27a2025c003003e0ed40038a4c803b4d0c035852b2549001e2a9819f073a4e7c88d80070e4a292400e8ba906964e8a01dc01f02161c243978593022e00ec08686d9161e30ac2a983a70096236461192b116d1045e01d80ef021b007c265803b0dc2042c384872f0d7248e432885072659042e01d801f149a000c43289d102034e7c030ca0b053a28ea025c3a7066a1dac01e88351856047c15683c70732275a01dc1010006007c030803b2206012c5a58b3d06b6417c061404b9496007c001806100761ae408083a7066a012c65989e88203000c00f80610076315c2a9810114422dca080c399078e047c01e8c4880c30ed48818553273e04ec28381af28361cbc1b085910a56130499d85dd0d9649cc841403b803e440c0308b4b00c200ec00f910302022d34a04811f15de031c59e410180060ed48818553033e0e6411d9241078e047c59e83350d76030c42487950fde4e6c59382b10a8e268459540c389e21aec438406180c2292a04bc6bb09e2486c0c591dc80c328ec01d804b074e0cd41bf86bb09e201841e080538f861ec2025c003076a007c2a9819f073208ec1e3811f14761aec02582b113420dec39786511dc1012e1d3833506fe1aec16587950f5e009201dc03b273e316201dcc4900761aec2788c5924fa50240958053287a000c265804b018607ec04b818b030e3c4204bc3b51c8a0c841b782bf21ce1aba025c01f281204ac1ce870300060ed42a984cb033e34d45248d39198218bc14983090fca025c87381fd092e14f40dd858b0a6a1694332403b803e000c01d923f18921aec62c81fb0036067c1da839904761f944398e490d5e49c402586cf119503b62b5819b0e02340a06dc001195d03660008b46818f1aec278874e815f0e1c1e088390a2a0932052c001173d012e02581ec8007007ca07800313fd01b60008a44806721340008a15006628d201cc001180d00ce000876b140d000e0368033003e000c057813b17a100ce0368039014a000c019801f220602bc08f813b19c6031a036c003003e00cc03680ae81af0d7469a40af8aa615c442a887d078d02960018033003e0b9c88185710e120b1401d92b110e600640b180ed00e602940578a3a818f0e1c35c8345184502be3ec83350e15029626586e10ca20654077904f23da133c28592188123000461440858dc202148e0403393ee000c00f85710aa600cc526839d2812001c88d84d51a6a05fa019c039003e00cc52640398006007c1738a1a800727444fb8091000600e44748553015e4ac41dd89d30122154c001803911d202bc28392b101ee506c04f813b066a1ae40cd83870e121c041628217196e0f044f485370a96186c3d687af014a289c08e8fa726862514992806a815f0cd41dd8a3b007a20d408f868913a5024600089cd0002000c01c8af9015e066c1c3870113e6222435c8335145a036c958941b13c6027c11a829f09ca085c65b87ad0f5e144430f92490f1a03643c187950122343499582b7056a28ac0a8865903bd02be0008af913e628d419a82a3106900e60018a1b0c1e007c01c838f0e56409426586e1058a1c2432887d9147603dc35e85371ff501aea0d81af02760bd40618169032201ac3f540858002445a036c11f007900e64fb8039000601b485d811f0c1e00f451d406d8072000c1c38a1700da2844958941b13ea276404f82350f161c32036c549142e154c3dc803d10be047c3c38855078e027c1cc89f513b208d441040398072000a01ec48b09e216c201cc0010d722854521860f146a441c27887c310b9004e0008bda800727dc526801f0072000c003872522364e7c93e94092746027c08f861b144e27a451d94170a8e004a01cca4d13ee000c00f803394964e7c51d94090256047c19a819d0d7613c43d787b10fde1d1459384af0dfe151c1f48605144e0f642858430800f1c945e74003800e286c526855d274e000c394859503160f52001c0010c1e326c07a8002800f0004003856901ee286c1c7860f007200cc6578b4d18f2328429b872b033610cc2a3848b1ab240943d3876f185900ce30780f70ad22d345ee8c791962328429b80f90336348c0194039871e03dc16284cb24fa5024a1e812b00721c9c369902503ce41e40bc85371f9e3eac01e8153020100f60ee8b68807303dc29b801f0e52254c7ef40378002314a019c48b0a8e10cc44b8d4f0e8d001e00380331882323c1c784cb24fa1c9c2dc94ab20f240940bc8537166a307c0a98faa806700cc3698c8e806730fc000911b18a5001e0038c41191e183c1628ab1003f000452340138f0a1fc45934007800e4ac46404007988203d459a829d183d000e0008c29053a2d1a000c033006e000400f80030026072c00389d0806f00e401b80af0006004c01e8a41137a4ac49208a3b09d6068201cc037015e000c009803d148229344de94092562490408f88dd04aa28ea01bc001003e000c442401f8066007c0018037002600f452092b110e649040428039015e) (q (ReplayFast.packedGroup 6 0xdbc2a68507024202e4040c081037102e61b081af0482041c08480e901d632d201fc03f0a9a17e439583b129aa06149f485070242130c26086ad0bba1b2c9398d5c807f15342fc872b07625354072809d017200fc7248027026a04540ac929d07ee141425f40b98a0a02e207fc00d034619dc33a919a8173039408380e9021202e408a8135076215342fc872b29aa05648e4929d097d03961d880e5026603a472480fe82670ec40c2812f027e20fc75140e58762061402281cb026603440728ea28397183ca5f41c98b4e53c20e3c6b90d7632720e2c50b142602340598106838703d402941c18d221cb20cdd1a90cea46aa0cac551021d05be0b78e23041616620c2c33f030901060f39335008204220c2cfbb076a3d641ea930b24d60e4453b818500a61cac56c8a21151906160b58a8b0e562b5c5d181dd05562562057c0af1da905d6223927b271a058a0b7c2d522a1051617184490289054608784ba829b05347798fd5041e3f120a6c14d1dde0844776414d845234220a2c00522ba3d2c791410d821a315a096c4c3278a184a090c52304c5047620a80772861045e4dc94c3085d025e04b8c90821b07045db40ed88f6310206fc5250ec1030e00e819480c314949c8403d903e501200acaa51596025c00a803d022e14340a6403d812e0eec283803d273e4cb201ec097002a243452f4015812e132c1dd8061007a15449cf8507002a037c29580c2812f025c56c40c38a1606aa04bc10b0a16025c08583bb16961acc397927d0186502204bc19b0ad600f4030940f28165024604811f18ee327c19a837f09161aec2a38c8d24b610cc3f687f710121d241ab82ca80c300f41dd875e807b15ac0cd8117021e05bc3808383007a49443bd884d0a7e047408687bf086604b201ec10f02de0e0c1dd873702ea302419a86b9028a04340308651091613c401e870b0a920d6c09080ed012e486c36a86d710ba24ac0c287f1023a41442548437086a05441f54145821e05bc1c183a7033622c4a23813b283604740cf864d028a405c04f93a11296217c1aa82c70f5106c62b785011121051e15782ab028d03be0778c4e835716548e2858e834b129c2b885530b9a04dc482887e834746e43419208830750c40b9c049021100e60ee803882b3344429686cc81c7168c0b940a1927e2ee400f402986c60ec41e781a3034a119419f80a1107e03a401481590092060c4a783f281430d040d181a508ca02840138071030632f442d8882802f0b9c00f801701c64e941a888aa81c7005c05480b50405005e1d9838f035606c42908e65038a038c09b8016837b043c39b41578662055a094c681126619f4342921c824b04943108128837707b42f041b983021f520dac80302d1000600087c4821f000408741b38002255a0d6c00117f5069e000943883430004639419f80022de20cec0012599063e00082ee831300045a9417f80022f620bbc001090105d6000899482df0004655416b80022b4a0b4c00109ed058e000848882b700042434157800230420aac0011935054e0008ca2829f000458c414d80022d120a3c00116e105160008b9a825b0004644412980022efa092c00117ad04760008c70822f0004568410d8002325a085c001195904060008c7481c3506c09d82f50a0e02a428f80890321037e0a086c70985035e39790bb0e59031e27f856f2685030e09584a705c903062ea860c815f264c12882531ec9017601b801d959e014c00ac015003a19c4285885112350076881890d15b201741eb8ada802b005400e8a8d055a298c1d388d90b7e2b6c3d687b10f1a1e6c3a28825153602bc0618ac8815f0bd456083dd150a037c12380c6803b02bc56c801d15b502be00a8a8d14c60cd41d380af150a030456482a91069030606080df003603aa060c3a7156e189c1548cb6815f0cd414f84e5053232dc41a87af156e186c56487830a0e25bc04f82f10e0d021e03993c080a7000456a4015959e014c00a8ada80a72a3400a800115aa014c881890d00bb2b243b58a9a80a7014c3288a7714c615ac0cd86b9159229942a4848b09e22adc060850b23e9014e283932d14ee298c22f83a7156e152c3dc821710ae1e6c4128a9b0546017454240258a9e117200ac0af14ee2a340128acf0002043c2838cd3010e0cd456c8ac114c62adc2b48053150a005454d83c524c5014e0ce8d8719b10056000810f0a0e0bd400a4025810e2b645678a6315920e9c27886bb00a60092043c001133a043a00ac015107e03a404385a901c1031e000810f0a0e15442c7852b011a041c0848093196902be000801d021d01b60018a41285a035ca15406b80d614d45dd91d10de24892035c6b1102a2eec90786f723a50186000865119fd00ee0008339066e2fa2019c6190055002600f855300065014520400780025072001c007072a000c0948007281e00ec036800905a200ca004c03b000e503c1ca800304760024019806c80770a6c003401d8e4a17e2003c9ff000e183c001801f007642ec08f82e7003a01841c386b9007a308c59e82b306561e4c412406183922d32025c4f10dfd00ee85d83b10e524f240c58594803b42ec08f860f09624fe4490833f0ca2007435c803d193e05ac5c9401d996232840638ba2800f001c00f8a1b003a00ec19a87d913a21c2c2b886cd147500ee00f8003149a) (ReplayFast.packedGroup 6 0x433486f81cb001618140ad842e82eb104486f415b82b6108c86b800b033643520adc00b21aa056c20e819b21ad056e867805b000a002c86a90d1084e06040ba90db08d210143e3928d02b6437437494ed21be43840f490d882b7434400584270302016c002817521b611a420287c90fd217440ad86710cea4b0c87090d90b5a1c54323843f02ed056e0ad800482eb434400584270302433c02d800521aa403c86c817521ba1bdc37494ed219a437c3dd90bd25c24c1c85a4175801605d42134181801643542f685eb0bde437c86d90b5217a433437b90dd02eb0374870407d894605a202dc1b900b607d40e7405b80164354265805b00fa408c26790d1083a05d4784407d8be6002c86a807d1e1206040bd8423219a04842ca86f7277e437445c87252585016e00590d50996437c9d584cd2046016c86841cf83723c2400584cb005a43442fa81cf275600d481141cf83723c2426581748373002c86a90d70dda06e486f41cb8ff238ea0dcc00b21aa435c26586f30df2437486686e3031a38ea0cdc18d039505d601690d102ea1054867417580fa408c02a800b21aa00c49cc90dd25fe1c5a03ec02d08224342016c00b21aa06e401684cb099e408c18c90b5043243fc866402d8372016403e8319216a08642f790cd081605d43e790050ea600b403f407d80fa002c0cb819102eb06e40ba90cf00b2002c86a804d02fa3f0481190dd099e066c37990d70ba63d9c09685950e561c9452086e1039e077c19e80c283971be4866419b837205d4867805900fa066c86690e10806002c86a8005085e174c0e587cb100a05a437b8499038e43720e5c40b080e17ac2f7846b21b642d47dc869124ad066e87081b902ea433c02c81cb21ba073c00f810f035a0d040cd41cf8016435424c83fb02d22004970840b0bce17ac2f790d721b642d434890208397002c86a85dd038e12640b4880125c2102c2f385eb21ae037486d41c781724a420dcc0590016435486f84cd104e1f2c3e786f10dd220143a990cd21ba05a424c81b9003e043c03f8651005a0b7c80241b982ea433c86f800b21aa1bb486b8005099a209c3e5880502d2126437490dd0ba21f243f490e1080606e45208a130092100406e843f21b611a40bb41b98ade072a0bac40300fa0c8c005c50b0016434420d8f090412435c2258db91c7608c486681b909d226e4002828f07ca073c08586990d2a0f3438d87308017071c86780050412100c2158503001605d41088f6282eb082486b81750412181c86b421181fa007a0e3c4211e12104c86880590412435c2f380050a0614240e3818b200a00b400f807f020e1d2c970840908d2436c1478e3a838f001486b90cd0dde1bd487090df21ba4ec487c81cf038d082610484251e110826002850b04121064868841f219e00c402c807d0216007c083821100fe1d343a5928d25c2102423d846925c64f2c86d42098832434420f8209219d08462f585ef21b60a3c85a42098ce206cc10490d90bd611ba104c6710366436434690db08d2056c97e8cce840f043c39b90e0822b2dfc0808115144d080627f813e82af0ce40ab41ff882e20da0fec54d287507e64db86b713750636046818c83ef51e49cb8342831b26f40fa80090103061c2a983c706be21540c680a9024202020fac08d003d078e95b81e2807b140401e40a18c3602820d9c0310365069609581a4818317dc06041f3a452043a0f8c1e7295d01e61cb807883df003c1fc41ed8a0a1b720c4c2a9054606220cdc0b90e61065625284cf099a410a0bfd03f094a13448c7410d821a292a094c6951496048e09489330246066a096c5972809048e49986790cfe46c2086ca330caa27da017c08d005d02ae4aa8428805f00bc0558431021a048c4aa810682470654a02810e821b00bc21480ab8a16043a053c021003603ea017c0a7005e12dc05540a7814e041a076c10f0e520f52055c109032a0e6c05f87e6814f029c0918108814f04240ca81ed24ca0e6c3f380b7005e043c0838121025a029c097883e814f041c0f6839b005e499405b8195021e048409687230c86501413387e701564c64032921f223605fc07d8073085e050400e8c57021a03e41938f6719f603b45d682a5122d00be0ca839b0e46186c017871f24ca043c2c5810901561f9c25a80a683db06541cd81ed096e4ad43f3810883db06541cd8109017e1f9c25e86c703d6064467b834283d71f340874097812e31120f3c1950aa2007a0f1d11120120a4a0efc42308e21002074c08d18c6142c50980e903be50c4690804928de1a520efc691278210ba0edc7d91481074e9e08e4d2541073603b93c0835f0aa40524161a43e002203ac0750eaa06bc0c08161039a042408380930626009a0e6c1af061e007c2b7812100c5072e09084e0838f1a5408541b9820e007a0d7d1110eaa060421741a387120aa440540e5871a4a5480785cf01c905fe08481070156239a092c12502fd05660298051001104fe392858c826b1cac2fc4133838e302208ad21f156d03ae280819081b7036c05cc10f003d00fe1d88185047617e43958cdd071a00fc9f4850b1426023453280b7020e38dc41f81ed00ce10a4160826d061a0a5201fc03f047617e439583b1030a141c66e84f90172023443d893d01cb408426340b98ab20d3201fc4f9076200fc1b083cf0482)))) (q (q (ReplayFast.packedGroup 6 0x154c000405b8a9e0002029c483005e24d201dc0010212041c2179343086201cc2b784592782048a00fc0010a9a20f2009c1db0081001e27f8000800b22d4000c053003e0ca400280010026042c00f80b90076001c0cf864d037a46d4915867b2441001e01d8053000a007c47294470002004c085801f017206f40d68651000e489c33d92348077014c009801f017200ec1a388e5073202ec333887323fa16b40dd403b8172004c326819f000a007c0a880130156001602980130172001409c80d710cd001605c801300a6007c9d781590c9a067c3078651035a4fba000c0050bee004c00f805d0002061496193cf00760cf402d834700a5016e009801f037a02e40558007236a262c0cf403b802600142fb805d000218340fd801f030a02e401d81e51eea016c662403b8026007c02e8005000206140de80c103ea00ec8c390f504423d1a000c1f500ba00142fb80011f7603d419f82051b02006c00782fa8003004c00f81bd000a03040fa805d0bee26e46c0860d000241142e982071e7e46448c4822507ea461c18891c080bb007c00284db24aa041a002c1f5000901461d7831d0cbd00de01b800b00ba261a01bc9610456087a002c0130216007c028800500f200dc0848cfb017e1a0c0528f290416005a03cc01302160a9405c809100f21cb47ad40798122004c08580b9003e067c03c8629020218840b54079802602e4092400580a2004c085822b0442085403c80a10cee1a0c002801301721754975872d22e902860488013003e45bc8ab90c3037a05641a0902c80f3014410a82210026042c00f8037021233ec05f8683014a430a028c0130216007c05c805102de002c03c810919f602fc05280a1041e452433a81c12295028605280a11e71029600980b91d750286009816f021602e433a81c11e7501e604880510016028410780792291028604880791e71024600980b9010b24d49e74079802602e40ac819e80bb08341128f1c80a3007c08481591a9900de08480bf1a99005e78a82152185004e02980370026007c9d780db002e036404881590c1e02a40aa88570fbe13640a9801f275e01e201bc1c3006e007c028808501b6017405281010672068a042c3bb0172004c39880a50552014c00f80b902e20382009c1570026036c01b80a1003e0e0c0298347035e0f0406687af10b202a2028c05100a5004e00980b90e6202142818013003e02e43988157230e0d0c04283db00a5004e01b82a300250386458800681bf1e7c2d5843081a7023409880b59fea318a054c0a90149028600b80a0816745041078f30802f005c0294043808605ca02ec1a700ba067204ec3f11379016e04e87330156016a056c009137902a69d08100814306840d3814e80bb0edca1580a1002e0172050c165003d017602e865f067e0d7c00f8ceb0b41017602e801e80db042405a81070322173403980e080830284326800c807306540bf4017802e12540044017802e05842b8855300da069442a83c7016a02a410180ac802f02cc00b801f01a60e5467581890072010400540d38166005c00f8ceb0312347c64c800b007300e405240b382c202ca00bc017006d02ce0f0801e8157051c08540819fe21bac7f740658aa632fc0408671016602ac942809f00ca2e64069884d18de321c6548c9508f610cc81b40658aa64e9c65f8bb900ca03b42eb864b0b6a12e40f540d38aa602ac0408cbf1806342c02c40ab8156313a059c0ab28164ebc62c82650102154c65f80b28157020433883bb015602f4a0581090e5e4cb406f84210f3102ae0408553197e31bca07891b01a62e64601862511b232a493e9409273e027c08f8cd5192902060408ca68113142c0554081810204ac09b813b142602a42e68089020e01cc28580e1885210bc2e981de810342ec040807f18c5020642a80e101fa42ec0408c4e81c32154054892b0aa6041c48d850b0bf236f407480fa81672dbc5108be68103041c2a98cbf1732503c601808102060a0203fc84d0a0e0384a0d8343016501f62b784e900c61c42015c02b194d016e326819f2369016615581dd001500ce0ec803280af049c24884d1099a411a02ac65100d500c601886f10dd23f92018cffb0dee3f9a016d47100d5000e0018a4080571b64615400b8056056c784800b21aa015402b8059204642d4868802d219a1d5486b86ed02e900b60ad8f0900ae42d402c90d10c060154811800b21aa1bdc37890dd235a437a015c181003e05dc86b815b1e1200b48688415219e00c40c0800b21aa00ac86f86e921ba1bc4866805b021e01fc3a8880502d201f424c9105200906060bb90d70056016c0ad819b21a217d420a90cf030200f45209009020d06060ad8f090062002c86a802b21be1bc4866805b02fa401425181808337056c0168f08805705dc86b85f302b63c2400590d5089636e40da90cd0dee086486e90e1216a17443519113005606e420a84e91372066c18b831506ee1c94763900b03c6185417081fc8373056c0dc8f08836b056c78481b5037300b486841b582ee435c02d815b1e12002c86a8415219e06e486e8717094206d20dcc17721ae1054889819b037222e410093988373444c2a693992876080416f8614833705dc86b85d102b63c2420a90cf0062016c00590d5038e12640c0c1691da2201a0bbc15b0016435430286f90dda) (ReplayFast.packedGroup 6 0x5640f98c63026a000405d810500fe32d401b860b0c120224348803300c61e7c1a1801d19ee316407980b1097a01c446586b917dd018e05d8141290100de05d80b9011a02d46318105142604840008153026a01fc65a824701b6158404f80d503e610c443d83e9222201cc04381d70162075407d81d32622052c26192770c36118435883a100c600dc56d406381de02ba01bd2e7022a215c42f854b24921f5c0df845308662cd2011c001000626f200bc26f004627a2000c0b901da031c00081770332065c01e84df002e10c402694b900d5005e05c8177000206640cb816d0242035c09a801701be018c01b403d885e10a4026812c8003031c07680b9031a019401e80010202024c49d843111e61002000c001031a042405c818d00ca03ac0b8811f0242035c271840f080600f40858527018e0184076813f02b604d40d4807500424c3408380d501f6298c55b8a8d15822b6c56489270e7610cc2b690e91536215c1889311252611da03ac0cf008a02d40684065818e03b40c680b902da024c2188fbd00ea04fc0ad8065062652e406981f9162501960c68109018e03b405c816d012610c47de842f09be01d40a68065028a289a032c0b9018e03b401e816d00ea024c04a84311f7a01947738f6f041e3daa049c1350103005c1a140658172026404080650dda3e4c77280ab0ca20b740494065817202640408605085e3e8c0558651067a13a403240998dde1be47c8409581723dfc0c6842f012a3e3c7748f950dda3e7c04d84e90131026e0c68ee90622026610e8f70812b02e47bf809501723dfc0c6842f1f161ba47cc8f970156063408489fb067a1b8426f817101d5025605c818d0de63b941178f78812708a47b440838d824022032cf731dd608747cb40538142024201cca27146611ec525402980ca2902012d27f25860d04051400d821a27ec919400b98c6003401480f7004a0044049836b11ce03f407d80730016026c1a080f4801b00a407b80250022024c1b588e701fa03ec039800b017e168c2f8800d007202e40c880c50282100201cc0a50d2d003605f800c801702fc1c68cbd0132002c1a7800d8c12014a005c0990be6168c2d7838d010600bc1b78369012a0c9409d86cb017205cc006800b01660f8413080391e22082c04e40b3a26e46e41059172801700ac67d86750d063cec8a5820f001500360068f110dd2232a04cc0bf01320da409d809b8c1a02e49b24099813200bc1c6834f0b9e04d43234099871a08fc1a78631279d020e2f88474805300941c6803f076200a411d90830106403c94a408384760ec47eb900f126d00961c68025007e08eca00826b05ae32f2012c38d01ee020c4a38109013602641388025027a1094059413d80a61832012c4230049046e00a82ad14ed025e04b8c1318961ddc58d40f381720642059c0a5012102be71d85b319e63c62051c77f28e1027681d84cf22b502067be86ed1f09011e123864d019e02ba00bc00701ae054400380910216079c06b81370102107420a840f0b3e03b40a6815b0d2202746628027014606440cc84e902ce046c02380f314d619c467d8f11002e002c059813d088a45241078f38827b058c9c68cc2802f19c400b813d02d608540d990b882d73bd478684a3159104f6110820b04a20f8c7904017802e08841058f2881e703cc14b853709b9046e0849425298203cc16e829713a607e47ee811b13510276040841d02b602d44de4081810203b40ad800701ae048408584e309c2079c02d88b9027a108c7de812d0086018c04e413d81ae001c09084e1010224ec07680d7000e0484270810b03ce22e42f9813d01021b7c3558429031a0bac1748393202904f600380d7027a0484271817b085204b62e9812c8103001c0b6812102d500c601880811fc1007e24780d7003e018c72b4173881a3f220a6c0070122042c0f3805b02ea042c076814d02e6001c0bb8430829b05340bbc08d0001053600380910216016c076815b032206640b3816d00ea05dc7de8457008605fca0081850682060434782971c76053408d89c0830b042c003805b03ce02440c381850c99061e0528342830b17640768d211f7a06041c689288303035c0a8417f82ee176400380910242035c20a86931ece13820bbc0070122042c02d81e7086205d634989350a5105ce026845682e30cf40c5812100fa05f406b84e3081e331416d80ed0216079c882818702b602d404ec1f9119500b62ff802c80030274000407f80fe000203ec07d00010196032800081d703ac0004089811200020b7c1ff000104d609a800082d71c440004169a77e00020b2c1ed000103a60748000818f031c0004161a772000201fc03f0001056e1f88000827f04fc0004159838a000201ec03d0001055e0d8800082ab1cfc000412d825a0002090c12100010186030800082a724340004151835600020a7d12d000100960128000828f2204000413b901a000209cc875000104de9a180008263246c000412b83a20002093d0bb00010496a6e8000824732ec000410fa81e0002085d4050001040e99680008203440c00040f5a3960002076c4f90001038698c800081b71b3400040d98f32000206bc56f0001033628280008177153400040b98a160002055c725000102a62b88000814b1cac00040a18e520002048c595000101e62c7800080bb)) (q (ReplayFast.packedGroup 6 0x24406a8159064e000c00080090d62001438a911301ba33a40f39409005e0cf409880790ac2002c4898963001e046c1e0400f92261eb43d892490e8a06fc59e804b1685002e046810701aa000c000809701de03fa004c08d020e284c004800b03e200366908088801702e4001800102050026046810700de056405a80030686057c01380430111001e0548003000202e40a840038172000a002c001001649fc2e880230d91000e002808d0002292c001865f1f760e3400489e88007001c002808d03b61b840068001021a03e400180f70a6e3fe2001c005031a001c370808d03b60004006810d01f246e4525800307660f3c1c689e9054226b2006c005011a063493589e91fae00040468a4b0013210402c89fe800b00240a3801900260024006800501b6055405a8a13020e010c008803f01a100160028017000e003c00680130f3e006a00cc005002e001c007800d00261e7c092812302ba006400dc6e103b602ba00cc0431209005e0038005222210ba009c34100590026002842f001e005c00683410f3e001c37080010122014c1e68019032223cc004801b00e6041c001814907ee0fec00980cb12510026006801911e6064400b8091079a0f2c029800f09d20d04298852f000a001c00092a1278216bc2d186ad1ffe0dec00480270c3a02d407181288013014c006801706821e7c00780070dc20014000812f00110066029800f002e13a400683410f3e001c37080a90a4214ac002800102fa339403b81cd2542168c35684c3001310040198a130076116400440178152003c00280070332065c088817900ee10ba007c005000e0cfc0cb842f08224444028400980560022006c0050861002e2d38ffc800b001c000801f0052002c1d7833f07be34140ac81990006197c7dd8051071a0304002864d019e27a402080170de2011a002c00503de0522005c01f005202440508001004a00c49759021001a490c0058005018a1e7c00c8a1308b2003a00cd243000203143cf9021012202840128032801700c4000801f005202440508007010a002c05d88e3018a010c024804f04de004a005c01f005202440008031001a490c8108079015203143cf80190042284c005804301a2183c4714021800200e467d4019800e000400c8021016a05e4520803900ad003600383b1079600340cb4031803e4d92014c5f3000e00040e4860c803f105400f800700060224083401f8bea001c00f8035032d007e003811d082a00040298025025617d41a0800700525114950400981fe04cc465400781da007c000817702ae001c00481591426041c0a68341067e238403385e91bda33a4007c8cb1e2204cc37480fe8013002400f800102ee00c41a0833f006e003c65e8157007900de2fb875507e65114075400f8002007c0188341067e05dc0ab8007001e00dc816803d0eaa0f4201ecce9006500de000801f00620d04674817702ae001c07289510bd227ec0869171236e08547ae403393f6232a018c001000e007c0bb819702da031c0cc8039024200f42fa860d00fa1754422401f82ee007c1a08fbf0f3e0cfc0ab800701ae036c090865100fa00c44fd8b128063001c217815b1f7e031c5c280b51426041c021840f01a200fc07d401f800e10c40638007032e05b40cc84bd009a01ac0188141003d00c6026893b080100b67eb834102b20004086834102b200b4000834102b2397407b83d501423eec07c802300623a7429b8fe31fee1bdc7f64031a4860d9c1a083d50142000407c838b0046485c8ec86f90dee488c919949528e21832016c02d1f76076c1a0800101f20004085805b0072471c37891f2805b00040864023819a008c1a0808b0efe0e2c0a0802901760384085802d19720aec445402d80460d0406681410176042c048802924d6533c370800c804703340a08165005202ec0878001004600b409881591426040c19e802f028500b608789bc805306440c68192804702ec000814f0ed21cba006c0b902b200341b880a9076604dc1e7838d002702840528012801b008c091800d014a02e409181590142009429b8030804702e4050802300ee00a409181790222066420b816f005a3472014c159017202841b880a91cba036c02a402382b202e405080a500460dc40548e5d026e036c32880392385008e05280f903b604348f58ff9244648240c791b8801b056405c806100d2222c01080f102f64f4c08c8ce5024e0284052842323de05a401180d902c203241348461279e376ca3881db0019008e01c827913ed007602e80bd0216020a000c01d000200a4567401d817204d4000802318c607cc0ac80d5064e0074019810f067a00dc0988063108e215c032890915b5019662c80ef26f23122031d24900c6510454d4063967a2d3458f876b161d00de05c8023011a318c0ac801d0066043c0488121142602d409a800100b603a401b807b016e238c0398027198a07dc011801d006602e402d8159067a024400080e901ce00de50980b9011a02d45a88183051100ce50980b903e6318c048808d026a0004328803300ba016c06180e9022e232c1438fbd086100ce09a81590686040405c81f30ca2284c6318091011a000403c852f0a62004407480bd08be06dc061839f07ca232a008c0b9011a02d400880fb011e029c6de806d0291007605c809100c20484509808d016a) (q (ReplayFast.packedGroup 3 0xc4c003801d03ce042c0008003016a00bc068803b0029001e05c8a13000a0c4c04680b5020e10bc039802702b2000c01182f50685001605c808d016a04840838a130006000400280bb020a040c9cf802f1969001605c808d016a041c0ac8a130006000400287a5008a001c32d8cc505b201cc21488e31a42017c08140079426001c004808d020e003405c80050f4a02340368a13008a0524089944502b2000c08380b500c2002c03a816101f6174c1a18001076a40841b6400b801202e404680050f4a284c0228107017e255447140098006000409c400582b2000c002816d0101001605c8a13011a041c2cd814b0c0a) (ReplayFast.packedGroup 0 0x2b405c80030002040c05c808d020e284c002842f0862)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33125 : (runProg 6 (evenMask 217) (s33125,get4 s33125 0) p33125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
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
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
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
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h20 h60 h63 h64 h76 h80 h88 h100 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33125 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,(R (R Z7190 u80 80) u88 88),(R u1 Z3 1)⟩,⟨(R Z983 u84 84),(R Z4838 u8 8),(R Z7808 u104 104),(R Z983 u84 84)⟩,⟨Z1763,(R (R Z5637 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u113 Z2616 113),Z6438,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z4019 u8 8) u103 103),(R (R Z7428 u80 80) u88 88),(R u76 Z172 76)⟩,⟨Z1170,(R Z5109 u14 14),Z1170,Z1170⟩,⟨(R (R Z2052 u8 8) u36 36),(R (R (R Z5822 u63 63) u103 103) u127 127),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2853,Z6582,Z2853,Z2853⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4367 u63 63) u127 127),Z7532,(R (R Z401 u80 80) u104 104)⟩,⟨Z1381,Z5238,Z1381,Z1381⟩,⟨(R u76 Z2275 76),Z6052,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6787 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z599 76),Z4652,(R Z7638 u88 88),(R u76 Z599 76)⟩,⟨(R u29 Z1502 29),(R Z5481 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2457,Z6250,Z2457,Z2457⟩,⟨Z3510,Z6987,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,Z7307,(R u65 Z28 65)⟩,⟨(R u20 Z1001 20),(R Z4870 u8 8),(R Z7836 u64 64),(R u20 Z1001 20)⟩,⟨(R u100 Z1859 100),Z5687,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2748,(R Z6472 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4145 u14 14),(R Z7472 u80 80),(R (R Z269 u8 8) u14 14)⟩,⟨Z1205,(R Z5141 u14 14),Z1205,Z1205⟩,⟨Z2150,(R (R Z5852 u63 63) u127 127),Z2150,Z2150⟩,⟨(R u49 Z2901 49),(R Z6620 u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z469,Z4448,Z7549,Z469⟩,⟨Z1410,(R Z5277 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z6086,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3208,Z6808,Z3208,Z3208⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4720 u63 63) u127 127),(R Z7668 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,(R (R Z5505 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R Z6311 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3578,(R Z7035 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7336 u88 88),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1925,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1925,Z1925⟩,⟨Z2777,(R Z6504 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z290,(R (R (R Z4188 u14 14) u63 63) u127 127),Z7495,Z290⟩,⟨(R u93 Z1299 93),(R (R (R (R Z5171 u14 14) u63 63) u103 103) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2184,Z5974,Z2184,Z2184⟩,⟨Z2982,Z6666,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z501 76),Z4517,(R Z7568 u88 88),(R u76 Z501 76)⟩,⟨(R u76 Z1451 76),Z5301,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2330 45),(R Z6138 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3323,(R Z6831 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z771 u80 80),(R Z4770 u8 8),(R (R Z7687 u64 64) u88 88),(R Z771 u80 80)⟩,⟨(R Z1628 u64 64),Z5555,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2522,Z6366,Z2522,Z2522⟩,⟨Z3639,(R Z7087 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R Z7406 u80 80),(R u1 Z102 1)⟩,⟨Z1131,(R Z5071 u14 14),Z1131,Z1131⟩,⟨(R Z1974 u104 104),Z5796,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2817,(R Z6540 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R Z325 u8 8),Z4326,(R (R Z7511 u64 64) u88 88),(R Z325 u8 8)⟩,⟨Z1352,Z5211,Z1352,Z1352⟩,⟨Z2236,Z6008,Z2236,Z2236⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6708 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z542 76),Z4600,(R Z7610 u104 104),(R u76 Z542 76)⟩,⟨(R u93 Z1486 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z6184,Z2382,Z2382⟩,⟨Z3390,(R Z6944 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z901,(R Z4807 u8 8),(R (R Z7747 u64 64) u104 104),Z901⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5599,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6406,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3686,Z7121,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R Z7207 u104 104),(R u1 Z8 1)⟩,⟨Z988,(R Z4847 u8 8),(R Z7813 u104 104),Z988⟩,⟨(R Z1788 u36 36),(R (R Z5649 u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2660 100),(R Z6448 u64 64),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4029 u8 8),(R Z7438 u80 80),(R u100 Z180 100)⟩,⟨Z1186,(R Z5123 u14 14),Z1186,Z1186⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z5828 u103 103),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R Z2865 u64 64),Z6592,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4403,Z7536,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1388,(R (R Z5246 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6060,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3158,(R Z6794 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z606 76),Z4667,(R (R Z7651 u64 64) u88 88),(R u76 Z606 76)⟩,⟨(R u29 Z1509 29),(R Z5486 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2461 u64 64),Z6260,(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨Z3533,(R (R Z7015 u64 64) u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z35,Z3773,Z7311,Z35⟩,⟨(R u20 Z1005 20),(R (R Z4876 u8 8) u103 103),Z7844,(R u20 Z1005 20)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5701 u63 63) u127 127),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2755,(R Z6480 u88 88),Z2755,Z2755⟩⟩,⟨⟨Z275,(R (R Z4158 u14 14) u103 103),(R Z7481 u80 80),Z275⟩,⟨(R u20 Z1212 20),(R (R (R Z5147 u14 14) u63 63) u127 127),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2157,(R (R Z5862 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u113 Z2933 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4463,Z7553,(R Z483 u12 12)⟩,⟨Z1414,Z5281,Z1414,Z1414⟩,⟨(R u109 Z2317 109),(R Z6100 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3306,Z6813,Z3306,Z3306⟩⟩,⟨⟨Z715,(R (R Z4751 u8 8) u14 14),(R Z7673 u88 88),Z715⟩,⟨(R u29 Z1564 29),Z5526,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R Z6326 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3595,Z7054,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R Z7370 u104 104),(R u65 Z68 65)⟩,⟨Z1096,(R Z4899 u8 8),Z1096,Z1096⟩,⟨Z1940,(R (R Z5737 u63 63) u127 127),Z1940,Z1940⟩,⟨Z2782,Z6514,Z2782,Z2782⟩⟩,⟨⟨Z294,(R Z4223 u103 103),Z7499,Z294⟩,⟨Z1329,(R (R (R Z5177 u14 14) u63 63) u127 127),Z1329,Z1329⟩,⟨Z2188,(R Z5984 u88 88),Z2188,Z2188⟩,⟨(R Z2993 u124 124),Z6676,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z510,Z4527,(R Z7573 u88 88),Z510⟩,⟨(R u29 Z1471 29),Z5308,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2335 45),Z6150,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3339,(R Z6840 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z776,(R (R Z4776 u8 8) u103 103),(R Z7709 u104 104),Z776⟩,⟨(R Z1632 u64 64),(R Z5562 u103 103),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2528 49),Z6374,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3645,Z7091,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3980 u8 8) u14 14),(R (R Z7410 u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z1141,(R Z5091 u14 14),Z1141,Z1141⟩,⟨Z1983,(R (R Z5801 u63 63) u127 127),Z1983,Z1983⟩,⟨(R Z2836 u103 103),Z6550,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z332,Z4336,Z7515,Z332⟩,⟨Z1356,Z5216,Z1356,Z1356⟩,⟨Z2240,Z6016,Z2240,Z2240⟩,⟨(R u60 Z3055 60),Z6728,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4618 u63 63) u127 127),Z7620,(R u76 Z546 76)⟩,⟨(R u93 Z1490 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2393 45),Z6200,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3424,Z6952,Z3424,Z3424⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4812 u8 8) u63 63) u127 127),Z7789,(R Z931 u84 84)⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z6414,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3691,(R Z7145 u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,Z7213,(R u65 Z20 65)⟩,⟨(R u20 Z993 20),(R Z4852 u8 8),Z7824,(R u20 Z993 20)⟩,⟨(R Z1817 u103 103),Z5658,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),(R Z6456 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z218,(R Z4044 u8 8),(R Z7454 u80 80),Z218⟩,⟨Z1193,(R Z5129 u14 14),Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z5839,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2871,(R Z6606 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4420 u63 63) u127 127),(R Z7541 u104 104),(R u65 Z434 65)⟩,⟨Z1395,Z5259,Z1395,Z1395⟩,⟨(R u45 Z2299 45),(R Z6070 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3182 u64 64),Z6799,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z4691 u63 63) u127 127),(R (R Z7659 u64 64) u88 88),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1530 93),Z5492,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2484 u80 80),Z6274,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3543,Z7020,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,Z7315,(R u1 Z39 1)⟩,⟨(R u20 Z1009 20),(R (R Z4881 u8 8) u103 103),(R Z7848 u64 64),(R u20 Z1009 20)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5718,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2764,(R Z6488 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z282,(R Z4168 u14 14),(R (R Z7487 u64 64) u80 80),Z282⟩,⟨Z1254,(R Z5160 u14 14),Z1254,Z1254⟩,⟨Z2161,(R (R Z5871 u63 63) u127 127),Z2161,Z2161⟩,⟨Z2946,Z6640,Z2946,Z2946⟩⟩,⟨⟨Z491,(R (R Z4468 u63 63) u127 127),Z7558,Z491⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5288 u103 103),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2321 109),(R Z6122 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6819 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4757 u8 8) u14 14),(R Z7678 u88 88),(R Z721 u80 80)⟩,⟨(R u93 Z1581 93),Z5535,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R Z6344 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3616,(R (R Z7070 u80 80) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z87,Z3864,(R Z7396 u64 64),Z87⟩,⟨Z1108,(R Z5059 u14 14),Z1108,Z1108⟩,⟨Z1948,Z5743,Z1948,Z1948⟩,⟨Z2786,Z6524,Z2786,Z2786⟩⟩,⟨⟨Z298,Z4247,(R Z7503 u88 88),Z298⟩,⟨Z1335,(R Z5183 u14 14),Z1335,Z1335⟩,⟨Z2199,Z5992,Z2199,Z2199⟩,⟨(R Z2998 u124 124),Z6684,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z530,(R (R Z4550 u63 63) u127 127),(R (R Z7577 u64 64) u88 88),Z530⟩,⟨(R u29 Z1475 29),(R Z5423 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2358 109),Z6156,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3355,(R Z6868 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4783 u8 8) u63 63) u127 127),Z7720,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),(R (R Z5571 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),Z6384,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3671,(R Z7095 u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3991 u8 8),(R Z7417 u80 80),(R u65 Z126 65)⟩,⟨(R Z1145 u88 88),(R Z5096 u14 14),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1996,Z5807,Z1996,Z1996⟩,⟨Z2840,Z6560,Z2840,Z2840⟩⟩,⟨⟨Z347,Z4348,Z7519,Z347⟩,⟨Z1360,Z5224,Z1360,Z1360⟩,⟨(R u60 Z2245 60),(R Z6026 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3062 60),(R Z6736 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z551,(R Z4628 u103 103),Z7627,Z551⟩,⟨(R u93 Z1494 93),Z5459,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z6212,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3463,Z6968,Z3463,Z3463⟩⟩,⟨⟨Z936,(R Z4819 u8 8),(R Z7798 u104 104),Z936⟩,⟨(R Z1734 u36 36),Z5618,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2602 113),Z6422,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3710,Z7156,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R Z7293 u80 80),(R u65 Z24 65)⟩,⟨(R u20 Z997 20),(R Z4857 u8 8),Z7830,(R u20 Z997 20)⟩,⟨(R u100 Z1852 100),Z5673,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2731,(R (R Z6464 u88 88) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4048 u8 8) u63 63) u127 127),(R (R Z7466 u80 80) u104 104),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R Z5136 u14 14),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,Z5845,Z2136,Z2136⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6614 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4435,(R (R Z7545 u64 64) u104 104),(R u65 Z447 65)⟩,⟨Z1406,Z5263,Z1406,Z1406⟩,⟨(R u45 Z2303 45),Z6078,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3198,Z6804,Z3198,Z3198⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4703,(R (R Z7663 u88 88) u104 104),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),(R Z6294 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3570,(R Z7026 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R Z7320 u88 88),(R u1 Z44 1)⟩,⟨(R u29 Z1057 29),(R Z4887 u8 8),(R Z7852 u64 64),(R u29 Z1057 29)⟩,⟨(R u45 Z1886 45),(R (R Z5724 u63 63) u127 127),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2773,Z6496,Z2773,Z2773⟩⟩,⟨⟨Z286,(R Z4184 u14 14),Z7491,Z286⟩,⟨(R u93 Z1281 93),(R (R Z5165 u14 14) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2178,Z5960,Z2178,Z2178⟩,⟨(R u60 Z2959 60),Z6656,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z497 76),Z4507,Z7564,(R u76 Z497 76)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5294,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2325 109),Z6130,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,(R Z6824 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z746,(R (R Z4763 u8 8) u14 14),(R Z7683 u88 88),Z746⟩,⟨(R u93 Z1593 93),(R Z5551 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),(R Z6354 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3620,(R Z7083 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R Z7402 u80 80),(R u1 Z92 1)⟩,⟨Z1117,(R (R Z5065 u14 14) u103 103),Z1117,Z1117⟩,⟨Z1969,(R (R Z5752 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2806,Z6535,Z2806,Z2806⟩⟩,⟨⟨Z315,Z4316,(R Z7507 u88 88),Z315⟩,⟨Z1345,(R (R (R Z5189 u14 14) u63 63) u127 127),Z1345,Z1345⟩,⟨Z2212,(R Z6000 u104 104),Z2212,Z2212⟩,⟨(R u60 Z3009 60),Z6696,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4592 u103 103),(R Z7587 u64 64),(R Z536 u12 12)⟩,⟨(R u29 Z1480 29),(R Z5435 u103 103),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2362 109),(R Z6167 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3375,Z6876,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4802 u8 8),Z7728,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5579,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6394,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3677,(R (R Z7110 u88 88) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4006 u8 8),(R (R Z7423 u80 80) u88 88),(R u65 Z130 65)⟩,⟨Z1155,(R Z5103 u14 14),Z1155,Z1155⟩,⟨Z2032,(R (R Z5816 u63 63) u127 127),Z2032,Z2032⟩,⟨Z2846,(R Z6572 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R Z351 u103 103),Z4356,(R Z7523 u104 104),(R Z351 u103 103)⟩,⟨Z1369,Z5230,Z1369,Z1369⟩,⟨Z2269,Z6034,Z2269,Z2269⟩,⟨(R u60 Z3072 60),(R Z6780 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z564,(R Z4643 u103 103),(R Z7631 u64 64),Z564⟩,⟨(R u93 Z1498 93),Z5476,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2442,Z6220,Z2442,Z2442⟩,⟨Z3470,(R Z6975 u88 88),Z3470,Z3470⟩⟩,⟨⟨Z962,(R Z4829 u8 8),(R Z7803 u104 104),Z962⟩,⟨(R u100 Z1751 100),Z5632,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2612 113),Z6430,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3716,Z7168,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,(R Z7200 u80 80),(R u1 Z4 1)⟩,⟨(R Z984 u84 84),(R (R Z4841 u8 8) u103 103),(R Z7809 u104 104),(R Z984 u84 84)⟩,⟨Z1765,(R (R Z5642 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z6440,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4020 u8 8) u103 103),(R (R Z7430 u80 80) u88 88),(R u100 Z174 100)⟩,⟨Z1171,(R Z5111 u14 14),Z1171,Z1171⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z5824 u103 103),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2856,Z6584,Z2856,Z2856⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4368 u63 63) u127 127),Z7533,(R (R Z402 u88 88) u104 104)⟩,⟨Z1383,(R Z5239 u103 103),Z1383,Z1383⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z6054 u88 88),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6791 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z600 76),Z4655,(R Z7639 u88 88),(R u76 Z600 76)⟩,⟨(R u29 Z1504 29),(R Z5482 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2458 u64 64),Z6255,(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3528,Z6989,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R Z7308 u88 88),(R u65 Z29 65)⟩,⟨(R u20 Z1002 20),(R Z4872 u8 8),Z7838,(R u20 Z1002 20)⟩,⟨(R u100 Z1860 100),(R (R Z5692 u63 63) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2749,(R Z6474 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R Z270 u8 8),(R Z4146 u14 14),(R (R Z7473 u64 64) u80 80),(R Z270 u8 8)⟩,⟨(R u20 Z1206 20),(R Z5142 u14 14),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2151,(R (R Z5856 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u113 Z2921 113),(R Z6622 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z479,Z4450,Z7550,Z479⟩,⟨Z1411,Z5278,Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z6088,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,(R Z6810 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4730 u63 63) u127 127),(R Z7669 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R Z6315 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3579,(R Z7036 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R Z7341 u88 88),(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),(R Z4894 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1930,Z5732,Z1930,Z1930⟩,⟨Z2778,Z6508,Z2778,Z2778⟩⟩,⟨⟨Z291,Z4195,Z7496,Z291⟩,⟨Z1304,(R Z5172 u14 14),Z1304,Z1304⟩,⟨Z2185,Z5978,Z2185,Z2185⟩,⟨Z2989,Z6668,Z2989,Z2989⟩⟩,⟨⟨Z502,Z4518,(R (R Z7570 u88 88) u104 104),Z502⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5302 u63 63) u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2331 45),(R Z6140 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3325,Z6833,Z3325,Z3325⟩⟩,⟨⟨(R Z772 u80 80),(R Z4772 u8 8),(R Z7705 u104 104),(R Z772 u80 80)⟩,⟨(R Z1629 u64 64),(R (R Z5558 u63 63) u127 127),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2523 49),Z6368,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3641,Z7088,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R Z7407 u80 80),(R u1 Z103 1)⟩,⟨Z1138,(R (R (R Z5072 u14 14) u63 63) u127 127),Z1138,Z1138⟩,⟨Z1975,Z5797,Z1975,Z1975⟩,⟨Z2820,Z6544,Z2820,Z2820⟩⟩,⟨⟨Z328,Z4327,Z7512,Z328⟩,⟨Z1353,Z5213,Z1353,Z1353⟩,⟨Z2237,Z6010,Z2237,Z2237⟩,⟨(R Z3049 u124 124),(R Z6723 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z543 76),Z4603,(R (R Z7611 u64 64) u104 104),(R u76 Z543 76)⟩,⟨(R u93 Z1487 93),Z5443,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R Z6186 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3412,(R Z6947 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z926,(R Z4808 u8 8),Z7761,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5600 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,Z6408,Z2575,Z2575⟩,⟨Z3688,Z7124,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,Z7209,(R u1 Z12 1)⟩,⟨(R u20 Z990 20),(R (R (R Z4848 u8 8) u63 63) u127 127),(R (R Z7816 u64 64) u104 104),(R u20 Z990 20)⟩,⟨(R Z1789 u36 36),(R (R Z5652 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2666 100),(R Z6450 u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4031 u8 8),(R Z7442 u80 80),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1187,(R Z5125 u14 14),Z1187,Z1187⟩,⟨(R u45 Z2084 45),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2866 u64 64),Z6596,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z406,Z4414,Z7537,Z406⟩,⟨Z1389,Z5247,Z1389,Z1389⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6062,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R Z3179 u64 64),Z6795,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z607 76),Z4668,(R (R Z7652 u88 88) u104 104),(R u76 Z607 76)⟩,⟨(R u93 Z1527 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2467,(R Z6262 u104 104),Z2467,Z2467⟩,⟨Z3534,Z7016,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R Z7312 u104 104),(R u1 Z36 1)⟩,⟨(R u20 Z1006 20),(R (R Z4877 u8 8) u103 103),(R Z7845 u64 64),(R u20 Z1006 20)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5704 u63 63) u127 127),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2757,(R Z6482 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z276,(R (R Z4160 u14 14) u103 103),(R (R Z7482 u64 64) u80 80),Z276⟩,⟨(R u20 Z1214 20),(R (R Z5157 u14 14) u103 103),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2158,Z5864,Z2158,Z2158⟩,⟨(R u113 Z2934 113),Z6632,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4464,Z7554,(R u76 Z486 76)⟩,⟨(R u60 Z1417 60),Z5283,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),Z6114,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3310,Z6815,Z3310,Z3310⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4753 u8 8) u14 14),(R Z7674 u88 88),(R Z718 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5531 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R Z6328 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,(R Z7067 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R Z7375 u104 104),(R u65 Z69 65)⟩,⟨Z1101,(R (R (R Z4900 u8 8) u63 63) u127 127),Z1101,Z1101⟩,⟨Z1943,Z5739,Z1943,Z1943⟩,⟨Z2783,Z6516,Z2783,Z2783⟩⟩,⟨⟨Z295,(R Z4224 u103 103),(R Z7500 u64 64),Z295⟩,⟨Z1330,(R Z5179 u14 14),Z1330,Z1330⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨(R Z2994 u124 124),Z6678,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,Z4535,(R Z7574 u88 88),Z512⟩,⟨(R u29 Z1472 29),(R (R Z5309 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2337 45),Z6152,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3351,(R Z6857 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z787,(R Z4777 u8 8),Z7712,Z787⟩,⟨Z1639,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1639,Z1639⟩,⟨(R u49 Z2530 49),Z6378,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3647,Z7092,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3981 u8 8),(R (R Z7411 u80 80) u88 88),(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),(R Z5093 u14 14),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1984,Z5803,Z1984,Z1984⟩,⟨(R (R Z2837 u103 103) u127 127),Z6552,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z334,(R Z4338 u103 103),Z7516,Z334⟩,⟨Z1357,Z5218,Z1357,Z1357⟩,⟨Z2241,Z6020,Z2241,Z2241⟩,⟨(R u60 Z3056 60),Z6729,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4619 u63 63) u127 127),(R Z7622 u64 64),(R u76 Z547 76)⟩,⟨(R u93 Z1491 93),(R Z5456 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R Z6202 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3427,Z6953,Z3427,Z3427⟩⟩,⟨⟨(R Z932 u84 84),(R Z4815 u8 8),Z7792,(R Z932 u84 84)⟩,⟨Z1729,Z5604,Z1729,Z1729⟩,⟨(R u49 Z2587 49),Z6416,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3696,(R Z7148 u104 104),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R (R Z7237 u64 64) u88 88),(R u65 Z21 65)⟩,⟨(R u20 Z994 20),(R Z4853 u8 8),Z7825,(R u20 Z994 20)⟩,⟨(R u100 Z1846 100),Z5659,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2708 113),(R Z6458 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4045 u8 8) u63 63) u127 127),(R Z7459 u80 80),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R (R Z5130 u14 14) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2116 109),Z5841,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2877,(R Z6608 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z440 65),Z4426,(R Z7542 u104 104),(R u65 Z440 65)⟩,⟨Z1396,(R Z5260 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2300 45),(R Z6072 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3183,Z6800,Z3183,Z3183⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z4692 u63 63) u127 127),(R (R Z7660 u88 88) u104 104),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6278,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3563,(R Z7021 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,Z7316,(R u1 Z40 1)⟩,⟨(R u20 Z1014 20),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),Z7849,(R u20 Z1014 20)⟩,⟨(R u45 Z1873 45),Z5719,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2769,(R (R Z6490 u64 64) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z283,(R Z4170 u14 14),(R (R Z7488 u64 64) u80 80),Z283⟩,⟨(R u29 Z1255 29),(R Z5161 u14 14),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2162,Z5954,Z2162,Z2162⟩,⟨(R u60 Z2947 60),Z6644,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z492,Z4470,Z7559,Z492⟩,⟨(R u20 Z1424 20),(R Z5290 u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2322 109),(R Z6124 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3314 u127 127),(R (R Z6821 u88 88) u104 104),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z722,(R (R Z4759 u8 8) u14 14),(R Z7680 u88 88),Z722⟩,⟨(R u93 Z1582 93),Z5537,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3617,(R Z7078 u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R Z7398 u80 80),Z88⟩,⟨Z1111,(R Z5060 u14 14),Z1111,Z1111⟩,⟨Z1949,(R (R Z5746 u63 63) u127 127),Z1949,Z1949⟩,⟨Z2787,Z6528,Z2787,Z2787⟩⟩,⟨⟨Z299,(R (R Z4251 u63 63) u127 127),(R (R Z7504 u88 88) u104 104),Z299⟩,⟨Z1337,(R Z5185 u14 14),Z1337,Z1337⟩,⟨Z2209,Z5994,Z2209,Z2209⟩,⟨Z2999,(R Z6688 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z531,(R (R Z4551 u63 63) u127 127),(R Z7580 u104 104),Z531⟩,⟨(R u29 Z1476 29),Z5426,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2359 109),Z6158,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3359,Z6869,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4799 u8 8),Z7721,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5575,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z6386,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3672,(R Z7099 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3992 u8 8),(R Z7419 u80 80),(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),(R Z5098 u14 14),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1999,Z5809,Z1999,Z1999⟩,⟨Z2841,Z6564,Z2841,Z2841⟩⟩,⟨⟨(R Z348 u103 103),Z4351,Z7520,(R Z348 u103 103)⟩,⟨Z1362,Z5226,Z1362,Z1362⟩,⟨(R u60 Z2248 60),(R Z6028 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3066 60),Z6742,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z555,(R Z4631 u103 103),Z7628,Z555⟩,⟨(R u93 Z1495 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),Z6214,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3464,Z6969,Z3464,Z3464⟩⟩,⟨⟨(R u20 Z941 20),(R Z4821 u8 8),(R Z7799 u104 104),(R u20 Z941 20)⟩,⟨(R Z1735 u36 36),Z5623,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2603 113),Z6424,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3712,(R Z7157 u64 64),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R (R Z7295 u80 80) u88 88),(R u65 Z25 65)⟩,⟨(R u20 Z998 20),(R (R (R Z4858 u8 8) u63 63) u127 127),(R Z7831 u64 64),(R u20 Z998 20)⟩,⟨(R u100 Z1853 100),(R (R Z5679 u63 63) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2734,(R Z6466 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),(R Z4122 u14 14),(R (R (R Z7467 u64 64) u80 80) u104 104),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z5137 u14 14) u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2138,(R (R Z5846 u63 63) u127 127),Z2138,Z2138⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6616 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z452 65),Z4442,Z7546,(R u65 Z452 65)⟩,⟨Z1407,Z5264,Z1407,Z1407⟩,⟨(R u45 Z2306 45),Z6080,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3199,(R Z6805 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4707 u63 63) u127 127),(R (R Z7665 u88 88) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),Z5499,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),(R Z6298 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3572,Z7029,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,Z7330,(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4888 u8 8) u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R Z5725 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,Z6498,Z2774,Z2774⟩⟩,⟨⟨Z287,(R (R (R Z4185 u14 14) u63 63) u127 127),Z7492,Z287⟩,⟨(R u93 Z1286 93),(R (R Z5166 u14 14) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2181,Z5962,Z2181,Z2181⟩,⟨(R u60 Z2962 60),Z6658,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4510 u63 63) u127 127),(R Z7565 u64 64),(R u76 Z498 76)⟩,⟨Z1440,Z5296,Z1440,Z1440⟩,⟨(R u109 Z2326 109),Z6131,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,(R Z6825 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z747,(R (R Z4766 u8 8) u14 14),(R (R Z7684 u64 64) u88 88),Z747⟩,⟨Z1606,Z5552,Z1606,Z1606⟩,⟨(R u113 Z2518 113),(R Z6356 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3632,Z7084,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R (R Z7403 u80 80) u104 104),(R u1 Z99 1)⟩,⟨Z1119,(R Z5066 u14 14),Z1119,Z1119⟩,⟨(R Z1971 u104 104),(R Z5790 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2808 u63 63),Z6536,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z320,Z4318,(R Z7508 u88 88),Z320⟩,⟨Z1347,(R (R (R Z5192 u14 14) u63 63) u127 127),Z1347,Z1347⟩,⟨Z2223,Z6002,Z2223,Z2223⟩,⟨Z3041,(R Z6700 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R Z537 u12 12),Z4595,Z7603,(R Z537 u12 12)⟩,⟨(R u29 Z1483 29),Z5436,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),(R Z6168 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3382,(R Z6877 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z883,(R Z4804 u8 8),Z7730,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5580 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6398 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3680,(R Z7114 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z139,(R Z4014 u8 8),(R (R Z7424 u80 80) u88 88),Z139⟩,⟨Z1158,(R Z5104 u14 14),Z1158,Z1158⟩,⟨Z2033,(R Z5817 u103 103),Z2033,Z2033⟩,⟨Z2847,Z6576,Z2847,Z2847⟩⟩,⟨⟨(R Z352 u103 103),Z4362,Z7524,(R Z352 u103 103)⟩,⟨Z1370,Z5233,Z1370,Z1370⟩,⟨(R u100 Z2270 100),Z6036,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z6781 u80 80) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4644 u103 103),(R (R Z7635 u88 88) u104 104),(R u76 Z593 76)⟩,⟨(R u93 Z1499 93),Z5477,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2446,Z6238,Z2446,Z2446⟩,⟨Z3471,(R Z6979 u88 88),Z3471,Z3471⟩⟩,⟨⟨Z979,(R Z4831 u8 8),(R Z7804 u104 104),Z979⟩,⟨(R u100 Z1752 100),Z5633,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2613 113),Z6432,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3718,Z7170,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R Z7203 u88 88),(R u1 Z5 1)⟩,⟨(R Z985 u84 84),(R Z4842 u8 8),(R Z7810 u104 104),(R Z985 u84 84)⟩,⟨(R Z1786 u36 36),Z5645,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2628,Z6444,Z2628,Z2628⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4023 u8 8),(R (R Z7432 u80 80) u88 88),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1172,(R (R (R Z5114 u14 14) u63 63) u127 127),Z1172,Z1172⟩,⟨(R Z2054 u8 8),(R Z5826 u103 103),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2859,Z6588,Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4388,Z7534,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1384,Z5243,Z1384,Z1384⟩,⟨(R u100 Z2279 100),(R Z6056 u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6792 u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z601 76),Z4659,(R Z7641 u88 88),(R u76 Z601 76)⟩,⟨(R u29 Z1505 29),(R Z5483 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2459 u64 64),Z6256,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3530,Z6990,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,Z7309,(R u65 Z30 65)⟩,⟨(R u20 Z1003 20),(R Z4874 u8 8),Z7840,(R u20 Z1003 20)⟩,⟨(R u100 Z1864 100),Z5696,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2750,(R Z6476 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4147 u14 14),(R Z7477 u80 80),(R (R Z271 u8 8) u14 14)⟩,⟨(R u20 Z1208 20),(R Z5144 u14 14),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2152,Z5858,Z2152,Z2152⟩,⟨(R u113 Z2927 113),(R Z6624 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4451,(R Z7551 u64 64),(R (R Z480 u12 12) u14 14)⟩,⟨Z1412,Z5279,Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z6092,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3304,Z6811,Z3304,Z3304⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4731 u63 63) u127 127),(R Z7671 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z6321 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3589,Z7039,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R (R Z7342 u64 64) u88 88),(R u65 Z66 65)⟩,⟨Z1091,(R Z4896 u8 8),Z1091,Z1091⟩,⟨Z1936,Z5734,Z1936,Z1936⟩,⟨Z2780,Z6510,Z2780,Z2780⟩⟩,⟨⟨Z292,Z4203,Z7497,Z292⟩,⟨Z1307,(R Z5174 u14 14),Z1307,Z1307⟩,⟨Z2186,Z5980,Z2186,Z2186⟩,⟨Z2990,(R Z6672 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z503,Z4519,(R Z7571 u88 88),Z503⟩,⟨(R u29 Z1468 29),Z5303,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z6146,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3333,Z6834,Z3333,Z3333⟩⟩,⟨⟨(R Z773 u80 80),(R Z4773 u8 8),(R Z7706 u104 104),(R Z773 u80 80)⟩,⟨(R Z1630 u64 64),(R Z5559 u103 103),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2525 49),(R Z6370 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3642,Z7089,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R Z7408 u80 80),(R u1 Z104 1)⟩,⟨Z1139,(R Z5088 u14 14),Z1139,Z1139⟩,⟨(R Z1976 u104 104),Z5798,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6546,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z329,Z4333,Z7513,Z329⟩,⟨Z1354,(R Z5214 u103 103),Z1354,Z1354⟩,⟨Z2238,Z6012,Z2238,Z2238⟩,⟨(R (R Z3050 u124 124) u127 127),Z6724,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z544 76),Z4608,(R Z7617 u64 64),(R u76 Z544 76)⟩,⟨(R u93 Z1488 93),Z5447,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2384 45),(R Z6188 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3413,Z6948,Z3413,Z3413⟩⟩,⟨⟨Z927,(R Z4809 u8 8),(R Z7769 u104 104),Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5601,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),Z6410,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3689,Z7125,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,Z7211,(R u1 Z18 1)⟩,⟨(R u20 Z991 20),(R Z4850 u8 8),Z7820,(R u20 Z991 20)⟩,⟨(R u100 Z1799 100),Z5654,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6452 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4042 u8 8),(R (R Z7443 u64 64) u80 80),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1191,(R (R (R Z5126 u14 14) u63 63) u127 127),Z1191,Z1191⟩,⟨(R u45 Z2089 45),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2867,(R Z6600 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4418 u63 63) u127 127),(R Z7539 u104 104),(R u1 Z408 1)⟩,⟨Z1391,Z5256,Z1391,Z1391⟩,⟨(R u45 Z2297 45),Z6064,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3180 u64 64),Z6796,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4671 u63 63) u127 127),(R Z7653 u88 88),(R u76 Z611 76)⟩,⟨(R u93 Z1528 93),Z5488,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u104 104),Z6270,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3536,Z7017,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,Z7313,(R u1 Z37 1)⟩,⟨(R u20 Z1007 20),(R (R Z4878 u8 8) u103 103),Z7846,(R u20 Z1007 20)⟩,⟨(R u100 Z1868 100),(R (R Z5707 u63 63) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2762,(R Z6484 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z277,(R Z4163 u14 14),(R Z7484 u80 80),Z277⟩,⟨Z1216,(R Z5158 u14 14),Z1216,Z1216⟩,⟨Z2159,(R (R Z5865 u63 63) u127 127),Z2159,Z2159⟩,⟨(R u113 Z2939 113),Z6634,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4466 u63 63) u127 127),Z7555,(R u76 Z488 76)⟩,⟨(R u20 Z1418 20),(R (R Z5284 u63 63) u127 127),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2319 109),Z6118,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z6817 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4754 u8 8) u14 14),(R Z7676 u88 88),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),Z5533,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R Z6340 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3614,(R Z7068 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,Z7390,(R u65 Z70 65)⟩,⟨Z1102,(R (R (R Z4903 u8 8) u63 63) u127 127),Z1102,Z1102⟩,⟨Z1945,Z5741,Z1945,Z1945⟩,⟨Z2784,Z6518,Z2784,Z2784⟩⟩,⟨⟨Z296,Z4227,(R Z7501 u88 88),Z296⟩,⟨Z1332,(R Z5181 u14 14),Z1332,Z1332⟩,⟨Z2197,Z5988,Z2197,Z2197⟩,⟨(R Z2995 u124 124),Z6680,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z525,Z4546,(R Z7575 u88 88),Z525⟩,⟨(R u29 Z1473 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),Z6154,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3352,(R Z6858 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z798 u8 8) u12 12) u14 14),(R Z4779 u8 8),Z7715,(R (R (R Z798 u8 8) u12 12) u14 14)⟩,⟨Z1645,Z5566,Z1645,Z1645⟩,⟨(R u49 Z2532 49),Z6380,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3649,Z7093,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3983 u8 8),(R Z7412 u80 80),(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),(R (R Z5094 u14 14) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1987,Z5805,Z1987,Z1987⟩,⟨(R (R Z2838 u103 103) u127 127),Z6554,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z340,(R Z4340 u103 103),Z7517,Z340⟩,⟨Z1358,Z5220,Z1358,Z1358⟩,⟨Z2242,Z6022,Z2242,Z2242⟩,⟨(R u60 Z3060 60),Z6734,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4620 u63 63) u127 127),Z7625,(R u76 Z548 76)⟩,⟨(R u93 Z1492 93),Z5457,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2397 45),(R Z6204 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3460,Z6956,Z3460,Z3460⟩⟩,⟨⟨(R Z933 u84 84),(R Z4817 u8 8),Z7794,(R Z933 u84 84)⟩,⟨Z1730,Z5606,Z1730,Z1730⟩,⟨(R u49 Z2589 49),(R Z6418 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3707,Z7154,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7285,(R u65 Z22 65)⟩,⟨(R u20 Z995 20),(R Z4854 u8 8),(R Z7826 u64 64),(R u20 Z995 20)⟩,⟨(R u100 Z1847 100),Z5661,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2713 113),(R Z6460 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4046 u8 8) u63 63) u127 127),(R (R Z7461 u80 80) u104 104),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),(R Z5131 u14 14),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6610 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4427,(R Z7543 u104 104),(R u65 Z441 65)⟩,⟨Z1401,Z5261,Z1401,Z1401⟩,⟨(R u45 Z2301 45),Z6074,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3195,Z6801,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z615 76),Z4693,(R (R Z7661 u88 88) u104 104),(R u76 Z615 76)⟩,⟨(R u93 Z1532 93),Z5495,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6280,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3564,Z7024,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,Z7317,(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),(R Z4884 u8 8),(R Z7850 u64 64),(R u29 Z1044 29)⟩,⟨(R u45 Z1879 45),Z5721,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2771,(R (R Z6492 u64 64) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z284,(R Z4175 u14 14),(R Z7489 u88 88),Z284⟩,⟨(R u29 Z1260 29),(R Z5163 u14 14),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2164,Z5956,Z2164,Z2164⟩,⟨Z2952,Z6648,Z2952,Z2952⟩⟩,⟨⟨Z495,Z4479,(R Z7560 u64 64),Z495⟩,⟨(R u60 Z1426 60),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2323 109),Z6126,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z6822 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z724,(R (R (R Z4760 u8 8) u14 14) u103 103),(R (R Z7681 u64 64) u88 88),Z724⟩,⟨(R u93 Z1590 93),Z5540,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z6350,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3618,(R Z7080 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R (R Z7399 u80 80) u88 88),(R u1 Z90 1)⟩,⟨Z1114,(R Z5062 u14 14),Z1114,Z1114⟩,⟨Z1960,Z5748,Z1960,Z1960⟩,⟨Z2797,(R Z6530 u64 64),Z2797,Z2797⟩⟩,⟨⟨Z300,(R (R Z4252 u63 63) u127 127),(R Z7505 u88 88),Z300⟩,⟨Z1343,(R (R (R Z5186 u14 14) u63 63) u127 127),Z1343,Z1343⟩,⟨Z2210,Z5996,Z2210,Z2210⟩,⟨(R u60 Z3002 60),Z6690,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4552 u63 63) u127 127),Z7582,(R Z533 u12 12)⟩,⟨(R u29 Z1477 29),Z5431,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),Z6160,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3363,Z6871,Z3363,Z3363⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4800 u8 8),(R Z7722 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5576 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z6388,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3674,Z7101,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3998 u8 8),(R Z7421 u80 80),(R u65 Z128 65)⟩,⟨Z1148,(R Z5100 u14 14),Z1148,Z1148⟩,⟨Z2001,(R (R Z5810 u63 63) u127 127),Z2001,Z2001⟩,⟨Z2843,(R Z6568 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z349 u103 103),Z4352,(R Z7521 u64 64),(R Z349 u103 103)⟩,⟨Z1363,(R Z5227 u103 103),Z1363,Z1363⟩,⟨(R u60 Z2254 60),Z6030,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3067 60),Z6750,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z556,(R Z4633 u103 103),(R Z7629 u64 64),Z556⟩,⟨(R u93 Z1496 93),Z5474,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6216,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3465,(R Z6971 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u20 Z942 20),(R Z4822 u8 8),(R Z7800 u104 104),(R u20 Z942 20)⟩,⟨(R Z1736 u36 36),(R (R Z5624 u63 63) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2604 113),Z6426,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3713,Z7165,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R Z7298 u80 80),(R u65 Z26 65)⟩,⟨(R u20 Z999 20),(R (R Z4868 u8 8) u103 103),Z7833,(R u20 Z999 20)⟩,⟨(R u100 Z1854 100),(R Z5681 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2742,(R Z6468 u88 88),Z2742,Z2742⟩⟩,⟨⟨Z244,(R Z4124 u14 14),(R Z7470 u80 80),Z244⟩,⟨(R u20 Z1202 20),(R Z5139 u14 14),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2144,Z5848,Z2144,Z2144⟩,⟨Z2893,(R Z6618 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z455,Z4443,Z7547,Z455⟩,⟨Z1408,Z5266,Z1408,Z1408⟩,⟨(R u45 Z2307 45),Z6082,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3206,(R Z6806 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4708 u63 63) u127 127),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1536 93),Z5501,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2495 49),(R (R Z6302 u80 80) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3574,(R Z7033 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R Z7332 u88 88),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),(R Z4889 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),(R Z5726 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2775,Z6500,Z2775,Z2775⟩⟩,⟨⟨Z288,(R (R (R Z4186 u14 14) u63 63) u127 127),(R Z7493 u104 104),Z288⟩,⟨(R u93 Z1292 93),(R (R Z5168 u14 14) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,Z5966,Z2182,Z2182⟩,⟨Z2965,Z6660,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4511 u63 63) u127 127),(R Z7566 u64 64),(R u76 Z499 76)⟩,⟨(R u76 Z1442 76),(R (R Z5297 u63 63) u127 127),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2328 109),Z6132,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,(R Z6826 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z748,(R (R (R (R Z4767 u8 8) u14 14) u63 63) u127 127),(R Z7685 u88 88),Z748⟩,⟨Z1623,Z5553,Z1623,Z1623⟩,⟨(R u113 Z2519 113),Z6358,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3633,Z7085,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R Z7404 u80 80),(R u1 Z100 1)⟩,⟨Z1120,(R Z5067 u14 14),Z1120,Z1120⟩,⟨(R Z1972 u104 104),(R Z5792 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2810,(R Z6538 u104 104),Z2810,Z2810⟩⟩,⟨⟨(R Z321 u8 8),Z4319,(R Z7509 u88 88),(R Z321 u8 8)⟩,⟨Z1348,Z5208,Z1348,Z1348⟩,⟨Z2224,Z6004,Z2224,Z2224⟩,⟨(R (R Z3046 u124 124) u127 127),Z6704,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z539 76),Z4596,(R Z7606 u104 104),(R u76 Z539 76)⟩,⟨(R u93 Z1484 93),Z5437,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z6178,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3385,Z6878,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4805 u8 8) u103 103),(R Z7731 u64 64),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5586 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6402 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3682,(R Z7115 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z141,(R Z4015 u8 8),(R (R Z7425 u80 80) u88 88),Z141⟩,⟨Z1167,(R Z5106 u14 14),Z1167,Z1167⟩,⟨Z2038,(R Z5819 u103 103),Z2038,Z2038⟩,⟨Z2850,Z6578,Z2850,Z2850⟩⟩,⟨⟨Z380,Z4363,Z7525,Z380⟩,⟨Z1376,(R (R Z5234 u63 63) u127 127),Z1376,Z1376⟩,⟨(R u76 Z2272 76),Z6046,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6782 u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7636 u88 88),(R u76 Z594 76)⟩,⟨Z1500,Z5479,Z1500,Z1500⟩,⟨Z2453,Z6242,Z2453,Z2453⟩,⟨Z3472,Z6985,Z3472,Z3472⟩⟩,⟨⟨Z980,(R Z4836 u8 8),(R Z7805 u104 104),Z980⟩,⟨(R u100 Z1753 100),Z5634,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2614 113),Z6434,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3719,Z7174,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3732,Z7206,(R u1 Z6 1)⟩,⟨(R Z986 u84 84),(R Z4844 u8 8),(R (R Z7811 u64 64) u104 104),(R Z986 u84 84)⟩,⟨(R Z1787 u36 36),(R (R Z5646 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R Z6446 u64 64),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4028 u8 8),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u76 Z178 76)⟩,⟨Z1173,(R (R Z5119 u14 14) u103 103),Z1173,Z1173⟩,⟨(R (R Z2055 u8 8) u36 36),(R (R (R Z5827 u63 63) u103 103) u127 127),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R Z2864 u64 64),Z6590,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4392 u103 103),Z7535,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1385,Z5245,Z1385,Z1385⟩,⟨(R u76 Z2281 76),Z6058,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6793,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z605 76),Z4666,(R (R Z7642 u64 64) u88 88),(R u76 Z605 76)⟩,⟨(R u29 Z1507 29),(R Z5484 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2460 u64 64),Z6258,(R Z2460 u64 64),(R Z2460 u64 64)⟩,⟨Z3531,(R Z7009 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,Z7310,(R u65 Z34 65)⟩,⟨(R u20 Z1004 20),(R (R (R Z4875 u8 8) u63 63) u127 127),(R Z7841 u64 64),(R u20 Z1004 20)⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z5697 u63 63) u127 127),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2754,(R Z6478 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4156 u14 14),(R (R Z7478 u64 64) u80 80),(R (R Z273 u8 8) u14 14)⟩,⟨Z1210,(R Z5146 u14 14),Z1210,Z1210⟩,⟨Z2156,(R (R Z5859 u63 63) u127 127),Z2156,Z2156⟩,⟨(R u113 Z2928 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4462,Z7552,(R (R Z481 u12 12) u14 14)⟩,⟨Z1413,Z5280,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z6096,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3305,Z6812,Z3305,Z3305⟩⟩,⟨⟨Z714,(R (R Z4732 u63 63) u127 127),(R (R Z7672 u64 64) u88 88),Z714⟩,⟨(R u29 Z1556 29),Z5525,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R Z6323 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3591,Z7050,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R Z7362 u104 104),(R u65 Z67 65)⟩,⟨Z1095,(R (R (R Z4897 u8 8) u63 63) u127 127),Z1095,Z1095⟩,⟨Z1937,Z5736,Z1937,Z1937⟩,⟨Z2781,Z6512,Z2781,Z2781⟩⟩,⟨⟨Z293,Z4219,Z7498,Z293⟩,⟨Z1315,(R Z5176 u14 14),Z1315,Z1315⟩,⟨Z2187,(R Z5982 u88 88),Z2187,Z2187⟩,⟨Z2991,Z6674,Z2991,Z2991⟩⟩,⟨⟨Z504,Z4526,(R Z7572 u88 88),Z504⟩,⟨(R u29 Z1470 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z6148,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3335,(R Z6838 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R Z774 u80 80),(R Z4775 u8 8),(R Z7708 u104 104),(R Z774 u80 80)⟩,⟨(R Z1631 u64 64),(R Z5560 u103 103),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2527 49),(R Z6372 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3644,Z7090,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3946,(R Z7409 u80 80),(R u65 Z115 65)⟩,⟨Z1140,(R Z5090 u14 14),Z1140,Z1140⟩,⟨Z1978,Z5800,Z1978,Z1978⟩,⟨(R Z2835 u127 127),Z6548,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z331,Z4334,(R Z7514 u104 104),Z331⟩,⟨Z1355,Z5215,Z1355,Z1355⟩,⟨Z2239,Z6014,Z2239,Z2239⟩,⟨(R u60 Z3054 60),Z6725,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z545 76),Z4615,Z7618,(R u76 Z545 76)⟩,⟨(R u93 Z1489 93),Z5452,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6198,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3422,(R Z6951 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R Z930 u84 84),(R Z4811 u8 8),(R Z7774 u104 104),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5602,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z6412,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3690,Z7126,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3738,Z7212,(R u65 Z19 65)⟩,⟨(R u20 Z992 20),(R (R Z4851 u8 8) u103 103),Z7821,(R u20 Z992 20)⟩,⟨(R u100 Z1800 100),Z5656,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2681,(R Z6454 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z195 1),(R Z4043 u8 8),(R Z7451 u80 80),(R u1 Z195 1)⟩,⟨Z1192,(R Z5127 u14 14),Z1192,Z1192⟩,⟨(R u109 Z2110 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2868,(R Z6604 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4419 u63 63) u127 127),(R Z7540 u104 104),(R u1 Z421 1)⟩,⟨Z1394,(R (R Z5257 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u45 Z2298 45),Z6066,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3181 u64 64),(R Z6798 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4672 u63 63) u127 127),(R Z7658 u88 88),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1529 93),Z5490,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6272,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3542,Z7019,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,Z7314,(R u1 Z38 1)⟩,⟨(R u20 Z1008 20),(R (R Z4879 u8 8) u103 103),(R Z7847 u64 64),(R u20 Z1008 20)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5717 u103 103),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2763,(R Z6486 u88 88),Z2763,Z2763⟩⟩,⟨⟨Z281,(R Z4164 u14 14),(R Z7486 u80 80),Z281⟩,⟨(R u20 Z1219 20),(R Z5159 u14 14),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2160,(R (R Z5868 u63 63) u127 127),Z2160,Z2160⟩,⟨Z2942,Z6636,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4467 u63 63) u127 127),(R Z7556 u64 64),(R u76 Z489 76)⟩,⟨(R u60 Z1420 60),(R Z5285 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2320 109),Z6120,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z6818 u88 88),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4756 u8 8) u14 14),(R (R Z7677 u64 64) u88 88),(R Z720 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5534 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),(R Z6342 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3615,(R Z7069 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,Z7395,(R u65 Z71 65)⟩,⟨Z1107,(R Z5058 u14 14),Z1107,Z1107⟩,⟨Z1946,(R (R Z5742 u63 63) u127 127),Z1946,Z1946⟩,⟨Z2785,Z6520,Z2785,Z2785⟩⟩,⟨⟨Z297,Z4235,(R Z7502 u88 88),Z297⟩,⟨Z1333,(R (R (R Z5182 u14 14) u63 63) u127 127),Z1333,Z1333⟩,⟨Z2198,Z5990,Z2198,Z2198⟩,⟨(R Z2996 u124 124),Z6682,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z529,Z4547,(R Z7576 u88 88),Z529⟩,⟨(R u29 Z1474 29),Z5420,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),Z6155,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3353,(R Z6859 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R Z802 u8 8) u12 12),(R Z4782 u8 8),Z7716,(R (R Z802 u8 8) u12 12)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5568,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z6382,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3651,(R Z7094 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3990 u8 8),(R Z7416 u80 80),(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),(R Z5095 u14 14),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1989,(R (R Z5806 u63 63) u127 127),Z1989,Z1989⟩,⟨(R (R Z2839 u103 103) u127 127),Z6556,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z343,Z4343,Z7518,Z343⟩,⟨Z1359,(R (R Z5221 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2243,Z6024,Z2243,Z2243⟩,⟨(R u60 Z3061 60),Z6735,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z550,(R Z4624 u103 103),(R Z7626 u64 64),Z550⟩,⟨(R u93 Z1493 93),Z5458,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6210,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3462,Z6965,Z3462,Z3462⟩⟩,⟨⟨Z934,(R (R Z4818 u8 8) u103 103),(R Z7797 u104 104),Z934⟩,⟨(R Z1733 u36 36),(R (R Z5607 u63 63) u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2591 49),(R Z6420 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3708,Z7155,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7286 u64 64),(R u65 Z23 65)⟩,⟨(R u20 Z996 20),(R Z4855 u8 8),Z7828,(R u20 Z996 20)⟩,⟨(R u100 Z1848 100),(R (R Z5662 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2714 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4047 u8 8) u63 63) u127 127),(R (R Z7464 u80 80) u104 104),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),(R Z5132 u14 14),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2133,Z5843,Z2133,Z2133⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6612 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4434,(R Z7544 u104 104),(R u65 Z446 65)⟩,⟨Z1404,Z5262,Z1404,Z1404⟩,⟨(R u45 Z2302 45),Z6076,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3196,Z6803,Z3196,Z3196⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4702,(R (R Z7662 u88 88) u104 104),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1533 93),Z5497,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6284,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3566,Z7025,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,Z7318,(R u1 Z42 1)⟩,⟨(R u29 Z1056 29),(R Z4885 u8 8),(R Z7851 u64 64),(R u29 Z1056 29)⟩,⟨(R u45 Z1880 45),Z5723,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2772,Z6494,Z2772,Z2772⟩⟩,⟨⟨Z285,(R Z4176 u14 14),Z7490,Z285⟩,⟨(R u29 Z1261 29),(R (R (R Z5164 u14 14) u63 63) u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2176,Z5958,Z2176,Z2176⟩,⟨(R u60 Z2958 60),Z6654,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u76 Z496 76),Z4487,Z7562,(R u76 Z496 76)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5292,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2324 109),Z6128,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3316 u124 124),(R Z6823 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z729,(R (R Z4761 u8 8) u14 14),(R Z7682 u88 88),Z729⟩,⟨(R u93 Z1591 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),Z6352,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3619,Z7082,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R Z7400 u80 80),(R u1 Z91 1)⟩,⟨Z1116,(R Z5064 u14 14),Z1116,Z1116⟩,⟨Z1967,(R (R Z5749 u63 63) u127 127),Z1967,Z1967⟩,⟨Z2803,Z6534,Z2803,Z2803⟩⟩,⟨⟨Z314,Z4314,(R Z7506 u88 88),Z314⟩,⟨Z1344,(R Z5188 u14 14),Z1344,Z1344⟩,⟨Z2211,(R Z5998 u104 104),Z2211,Z2211⟩,⟨(R u60 Z3007 60),Z6692,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4590 u103 103),Z7583,(R Z534 u12 12)⟩,⟨(R u29 Z1479 29),Z5434,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2361 109),Z6164,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3373,(R Z6873 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4801 u8 8),Z7725,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5577,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z6392,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3675,(R Z7107 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3999 u8 8),(R (R Z7422 u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z1154,(R (R (R Z5101 u14 14) u63 63) u127 127),Z1154,Z1154⟩,⟨Z2003,(R (R Z5813 u63 63) u127 127),Z2003,Z2003⟩,⟨Z2844,(R Z6570 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R Z350 u103 103),Z4355,Z7522,(R Z350 u103 103)⟩,⟨Z1368,Z5228,Z1368,Z1368⟩,⟨(R (R Z2264 u12 12) u36 36),Z6032,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u60 Z3068 60),(R Z6779 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z557,(R Z4636 u103 103),Z7630,Z557⟩,⟨(R u93 Z1497 93),Z5475,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z6218,Z2435,Z2435⟩,⟨Z3467,(R (R Z6974 u88 88) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u20 Z943 20),(R (R (R Z4825 u8 8) u63 63) u127 127),(R Z7801 u104 104),(R u20 Z943 20)⟩,⟨(R u100 Z1749 100),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2605 113),Z6428,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3715,Z7167,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R Z7305 u80 80),(R u65 Z27 65)⟩,⟨(R u20 Z1000 20),(R Z4869 u8 8),Z7835,(R u20 Z1000 20)⟩,⟨(R u100 Z1858 100),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2743,(R Z6470 u88 88),Z2743,Z2743⟩⟩,⟨⟨Z247,(R Z4140 u14 14),(R Z7471 u80 80),Z247⟩,⟨Z1203,(R (R Z5140 u14 14) u103 103),Z1203,Z1203⟩,⟨Z2145,(R (R Z5849 u63 63) u127 127),Z2145,Z2145⟩,⟨(R u49 Z2895 49),(R Z6619 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,Z4444,Z7548,Z459⟩,⟨Z1409,(R (R Z5267 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u45 Z2312 45),Z6084,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3207,Z6807,Z3207,Z3207⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4719 u63 63) u127 127),(R Z7667 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1552,(R (R Z5502 u63 63) u127 127),Z1552,Z1552⟩,⟨(R u49 Z2498 49),(R Z6306 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3575,Z7034,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R Z7334 u88 88),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),(R Z4890 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,(R Z5730 u103 103),Z1924,Z1924⟩,⟨Z2776,(R Z6502 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z289,(R (R (R Z4187 u14 14) u63 63) u127 127),Z7494,Z289⟩,⟨(R u93 Z1293 93),(R (R Z5170 u14 14) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2183,(R Z5970 u80 80),Z2183,Z2183⟩,⟨Z2979,Z6664,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4512 u63 63) u127 127),(R Z7567 u88 88),(R u76 Z500 76)⟩,⟨(R u76 Z1445 76),Z5299,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2329,Z6136,Z2329,Z2329⟩,⟨Z3320,(R (R Z6828 u64 64) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z750,(R Z4769 u8 8),(R (R Z7686 u64 64) u88 88),Z750⟩,⟨Z1627,Z5554,Z1627,Z1627⟩,⟨(R u113 Z2521 113),Z6362,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3635,Z7086,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R Z7405 u80 80),(R u1 Z101 1)⟩,⟨Z1128,(R Z5069 u14 14),Z1128,Z1128⟩,⟨(R Z1973 u104 104),(R (R (R Z5795 u63 63) u103 103) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2812 u63 63),(R Z6539 u104 104),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R Z323 u8 8),Z4323,(R Z7510 u88 88),(R Z323 u8 8)⟩,⟨Z1349,Z5210,Z1349,Z1349⟩,⟨Z2235,Z6006,Z2235,Z2235⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6705 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z541 76),Z4599,(R Z7608 u104 104),(R u76 Z541 76)⟩,⟨(R u93 Z1485 93),Z5441,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),Z6182,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3386,Z6881,Z3386,Z3386⟩⟩,⟨⟨Z900,(R Z4806 u8 8),(R Z7741 u104 104),Z900⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5597 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6404 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3684,(R (R Z7117 u64 64) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R Z4016 u8 8),(R (R Z7427 u80 80) u88 88),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1169,(R (R Z5107 u14 14) u103 103),Z1169,Z1169⟩,⟨Z2044,(R Z5821 u103 103),Z2044,Z2044⟩,⟨Z2852,Z6580,Z2852,Z2852⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4366 u63 63) u127 127),(R Z7531 u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨Z1380,Z5236,Z1380,Z1380⟩,⟨(R u100 Z2273 100),Z6050,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6786 u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7637 u88 88),(R u76 Z595 76)⟩,⟨(R u29 Z1501 29),(R (R Z5480 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2456 u64 64),(R Z6246 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3498,Z6986,Z3498,Z3498⟩⟩,⟨⟨Z982,(R (R (R Z4837 u8 8) u63 63) u127 127),(R (R Z7807 u64 64) u104 104),Z982⟩,⟨Z1756,Z5636,Z1756,Z1756⟩,⟨(R u113 Z2615 113),Z6436,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3722,(R Z7188 u80 80),Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33125 ok33125)
