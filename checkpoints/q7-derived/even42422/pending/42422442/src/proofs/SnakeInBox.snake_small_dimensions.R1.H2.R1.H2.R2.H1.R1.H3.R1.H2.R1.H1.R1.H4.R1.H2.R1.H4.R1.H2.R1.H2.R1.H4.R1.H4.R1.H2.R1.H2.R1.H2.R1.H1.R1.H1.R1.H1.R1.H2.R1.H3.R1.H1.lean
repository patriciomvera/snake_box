import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s37646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 11745435815) (lf 86871082516496) (lf 11745435815) (lf 11745435815)) (node (lf 4899512329) (lf 139648580960286) (lf 4899512329) (lf 4899512329)) (node (lf 15638257863) (lf 82472767504396) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760605864921497911300) (lf 963849490866397200) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877763625100) (lf 1080950779503951896) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309199059) (lf 9371909854331165917228) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735783) (lf 9445777882225291624468) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11745222791) (lf 11275624488) (lf 11745222791) (lf 11745222791)) (node (lf 16577454247) (lf 1144037459110920216) (lf 16577454247) (lf 16577454247)) (node (lf 9076798001593970114710) (lf 1008911876090331200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711438234930479196) (lf 118760544075846) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 48929945329673) (lf 963886874261880899) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819226783) (lf 123155772080156) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 8559955857719852957704) (lf 17114587295) (lf 17114587295)) (node (lf 3277077) (lf 134155988795496) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3228003) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 8855220860888101011472) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 900812289551695912) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 7231952416195958210572) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1006739467) (lf 109955995164696) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 1144008871808172056) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 7896071250339426730030) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584211053) (lf 91269531746326) (lf 7584211053) (lf 7584211053))) (node (node (lf 10134659219) (lf 11678277678) (lf 10134659219) (lf 10134659219)) (node (lf 12953526441) (lf 7084306414808068325404) (lf 12953526441) (lf 12953526441)) (node (lf 123159866687700) (lf 9372026958916594040896) (lf 123159866687700) (lf 123159866687700)) (node (lf 1153061708850118846) (lf 140753863966836) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 103364630315148) (lf 14362894422) (lf 103364630315148) (lf 103364630315148)) (node (lf 140750441922744) (lf 774706002426953758) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925349) (lf 129751499767816) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 7969885260326791331908) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3162487) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 109960827043856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7315496973) (lf 123156577386536) (lf 7315496973) (lf 7315496973)) (node (lf 16040943819) (lf 7969669061156398088212) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049483) (lf 900827138327379996) (lf 95118293049483) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 1144013269854748696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 123156980039726) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679219) (lf 134151425392676) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108525670547) (lf 1080971125838446656) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548349) (lf 8264925057125391384604) (lf 1548349) (lf 1548349)) (node (lf 122060556353738) (lf 14362001484) (lf 122060556353738) (lf 122060556353738)) (node (lf 141304358904001) (lf 8707908128071660404772) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1335331) (lf 17046986878) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 7896017198347805163550) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 129751499767816) (lf 7047258181) (lf 7047258181)) (lf 3391797))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 11068532857727317475340) (lf 711654505045000216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5167980561) (lf 7896071249239915102252) (lf 5167980561) (lf 5167980561)) (node (lf 1080994218402152620) (lf 108861583835156) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 25840603750407) (lf 864780749256523806) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002839869819446395028) (lf 116553870311448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 12080218164) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 134706416484532) (lf 2015350) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 47830836371475) (lf 13423370312) (lf 47830836371475) (lf 47830836371475)) (node (lf 12684992669) (lf 9371810766343270563868) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 139652339056726) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 129754720993336) (lf 3416479) (lf 3416479))) (node (node (lf 125905692598437) (lf 6420169578360718196752) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503909063) (lf 963857187447865374) (lf 15503909063) (lf 15503909063)) (node (lf 16443547813) (lf 9002902895471056437256) (lf 16443547813) (lf 16443547813)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 11745419399) (lf 756683907336044560) (lf 11745419399) (lf 11745419399)) (node (lf 7047159881) (lf 9371720700947792756776) (lf 7047159881) (lf 7047159881)) (node (lf 16040911015) (lf 101164465455116) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499207) (lf 1080971122617221136) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142112669538808283150) (lf 900812289282998296) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309182611) (lf 131952938975276) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735727) (lf 1228822) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140973581) (lf 94568939356204) (lf 1140973581) (lf 1140973581)) (node (lf 1107989974287270054) (lf 6198817663272125448220) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332287348809) (lf 7896161332227578953792) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711431637323710524) (lf 140750776959046) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10330573011789929414664) (lf 1080980471888609364) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047702584) (lf 139648446742556) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345490649) (lf 82472499068936) (lf 141302345490649) (lf 141302345490649)) (node (lf 3490073) (lf 134156391448686) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335525) (lf 7822230214356251344912) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262138234951729288) (lf 963862685006004264) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 9445705820233207054348) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476787339) (lf 117653515821080) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 1008901980485435416) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 9371810776238875213870) (lf 117112149942421) (lf 117112149942421)) (node (lf 8657969261) (lf 130851950936086) (lf 8657969261) (lf 8657969261))) (node (node (lf 14161207443) (lf 107214463926324) (lf 14161207443) (lf 14161207443)) (node (lf 499755) (lf 8855193845887406506012) (lf 499755) (lf 499755)) (node (lf 778333) (lf 1144024264971223112) (lf 778333) (lf 778333)) (node (lf 2105473) (lf 101166076067876) (lf 2105473) (lf 2105473))) (node (node (lf 990895282651824268) (lf 1080987068958376032) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 614467) (lf 94568603549726) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 90169080578056) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 9445777908613570691140) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3309943) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1080943082922934288) (lf 1400875) (lf 1400875)) (node (lf 16040681615) (lf 7895990184446622285868) (lf 16040681615) (lf 16040681615)) (node (lf 7315742797) (lf 108861583835156) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293049477) (lf 954848888547205148) (lf 95118293049477) (lf 95118293049477)) (node (lf 103916265447589) (lf 963875879145439256) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 864790089602433076) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880243) (lf 107763280150566) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136348821) (lf 13087801408) (lf 117110136348821) (lf 117110136348821)) (node (lf 532541) (lf 7084360458003596869660) (lf 532541) (lf 532541)) (node (lf 794717) (lf 16107044940) (lf 794717) (lf 794717)) (node (lf 141304291786944) (lf 127554489745446) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 417827) (lf 711647907975200784) (lf 417827) (lf 417827)) (node (lf 1026930679425286276) (lf 9371756724247253647390) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 7231952413996934955016) (lf 7315693605) (lf 7315693605)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 864776894657298456) (lf 95119232770189) (lf 95119232770189)) (node (lf 7584096329) (lf 9371810775139363586092) (lf 7584096329) (lf 7584096329)) (node (lf 1957999) (lf 140747421515796) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 954852741804097566) (lf 9731956875) (lf 9731956875)) (node (lf 12416606359) (lf 622616) (lf 12416606359) (lf 12416606359)) (node (lf 122610110881991) (lf 8855401024664405458996) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975260759) (lf 118759604551736) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10671546503) (lf 116561319460940) (lf 10671546503) (lf 10671546503)) (node (lf 4362592287) (lf 963856087936237596) (lf 4362592287) (lf 4362592287)) (node (lf 8523604055) (lf 139654083887216) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 118760409858116) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 702640711807500304) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 1144001175227039774) (lf 4899528773) (lf 4899528773)) (node (lf 7449944167) (lf 8707908112678497615880) (lf 7449944167) (lf 7449944167)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 7379472327789397770256) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 7822230227550390878248) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 127552744914956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261111941) (lf 1144003925214478352) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403384971407) (lf 810742494416699416) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 7822230230848925761582) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943791) (lf 118757322850326) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724190736521) (lf 1080958476085649452) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989973884518550) (lf 711654508132024348) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332287332377) (lf 8265105220901695832128) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093889002893308837950) (lf 134154915053656) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 10330573028832560971784) (lf 14228676692) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441222253865320504) (lf 7379454321087469649950) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1153045214564942040) (lf 90169080578056) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473693) (lf 8560172056890246201400) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160359) (lf 9371756716550672252944) (lf 128105521160359) (lf 128105521160359)) (node (lf 1925323) (lf 8265096200508301541416) (lf 1925323) (lf 1925323)) (node (lf 1049465172316979368) (lf 101164599672846) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 24740957921293) (lf 1335320) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 864790088797028376) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 11677564974) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363561) (lf 9002983967960930648086) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 29139004497941) (lf 12080930868) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414164371881738282) (lf 7084324429206577840156) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 680011) (lf 123158724870216) (lf 680011) (lf 680011)) (node (lf 70927023743073) (lf 130852890460196) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1288081174635470870) (lf 15033983072) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1663171) (lf 7895990176750040891422) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 7969741112153366380552) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 9445831962804215513176) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 116557896908816) (lf 15772000427) (lf 15772000427)) (node (lf 130856783528134) (lf 810742496027377708) (lf 130856783528134) (lf 130856783528134)) (node (lf 7584194605) (lf 130851816718356) (lf 7584194605) (lf 7584194605))) (node (node (lf 774704907479523466) (lf 1008913529384468508) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 134702591025317) (lf 1144019866924613656) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 8855301945472603127860) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 1507384) (lf 7852564565) (lf 7852564565))) (node (node (lf 954862087519248530) (lf 109956263641155) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094009373) (lf 98966515908636) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 117661971955796) (lf 6241820701) (lf 6241820701)) (node (lf 141303352131776) (lf 7231952430489609371686) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1466531) (lf 864770297587499024) (lf 1466531) (lf 1466531)) (node (lf 12027736550504451858498) (lf 8265006123018195828766) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906709733) (lf 9445561702846107680776) (lf 15906709733) (lf 15906709733)) (lf 3473729))) (node (node (node (lf 13356032135) (lf 878287698908119056) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 1080949679992307736) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271053890715720) (lf 1008900880974053420) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 13503584177088541573222) (lf 9002839851673342902292) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 96217938927759) (lf 1008895937332641822) (lf 96217938927759) (lf 96217938927759)) (node (lf 16577454265) (lf 1080980466318344216) (lf 16577454265) (lf 16577454265)) (node (lf 135804250415255) (lf 123157382692916) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783987) (lf 134152767569976) (lf 17114783987) (lf 17114783987))) (node (node (lf 963857191810515078) (lf 131948912148547) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341855) (lf 8265096193911231774748) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 78074452492296) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 130855172161606) (lf 3326217) (lf 3326217))) (node (node (lf 8412490009117514285188) (lf 9371648630159615164432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 8855401012569777553438) (lf 5973286983) (lf 5973286983)) (node (lf 7986864231) (lf 9445795890026731372552) (lf 7986864231) (lf 7986864231)) (lf 3293521)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 94567664025616) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147913) (lf 864783492532666408) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960349040680) (lf 118756651761676) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7379454313395251101828) (lf 107212852920344) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071952929991475342) (lf 963864884028997656) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762089264516544363790356) (lf 98967723868206) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718383) (lf 134150485868566) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731948680) (lf 1144021519279570988) (lf 9731948680) (lf 9731948680)) (node (lf 31339638497305) (lf 86871887822876) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441764553) (lf 8855446067257749012544) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304358953151) (lf 140753058660456) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1279072875734867988) (lf 1080981571400237142) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 106115624304824) (lf 92369580261406) (lf 106115624304824) (lf 106115624304824)) (node (lf 843877) (lf 107761266884616) (lf 843877) (lf 843877)) (node (lf 3408159) (lf 9002902921859335503928) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 105562780467216) (lf 128104447385737) (lf 128104447385737)) (node (lf 5167996941) (lf 8265105207707556298792) (lf 5167996941) (lf 5167996941)) (node (lf 7449976939) (lf 7231952417295469838350) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 734173611149213724) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638464533) (lf 963869282075574296) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 8855401021365870575662) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753663541484) (lf 1343524) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 29139004465157) (lf 954868679756505152) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564851) (lf 8855211860285916020764) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 1080980466318344268) (lf 1810635) (lf 1810635)) (node (lf 8657969217) (lf 8707691955289546227748) (lf 8657969217) (lf 8657969217))) (node (node (lf 122056462221454) (lf 16107044931) (lf 122056462221454) (lf 122056462221454)) (node (lf 97926681079912863791333380) (lf 9371729702649489375262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 107761266884616) (lf 1990819) (lf 1990819)) (lf 3457325))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 9371954874934276915216) (lf 1417261) (lf 1417261)) (node (lf 130856783495310) (lf 8855247897879028072492) (lf 130856783495310) (lf 130856783495310)) (node (lf 7315497005) (lf 9002749779680795328532) (lf 7315497005) (lf 7315497005))) (node (node (lf 17043571204107) (lf 13087506460) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702322458773) (lf 1008916274136809496) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 954862082686812212) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706483601589) (lf 1900648) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237015) (lf 1080973874818842696) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 7896071240443822080028) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 139652204838996) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 107764488110136) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414891845003001860) (lf 9663873040) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14430052551) (lf 7822320294045380313118) (lf 14430052551) (lf 14430052551)) (node (lf 16443613413) (lf 9002893888271801679880) (lf 16443613413) (lf 16443613413)) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 878307490117713936) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062952877763674276) (lf 783713199668314136) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396716473472743178256) (lf 8855392013067104190508) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 13503584177088541540398) (lf 9445624759837960749076) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10671480971) (lf 10603749406) (lf 10671480971) (lf 10671480971)) (node (lf 12013854871) (lf 14362001432) (lf 12013854871) (lf 12013854871)) (node (lf 8191327264458147414166) (lf 8265042170506912530496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 127556503011396) (lf 17114783959) (lf 17114783959))) (node (node (lf 31337759301641) (lf 622659) (lf 31337759301641) (lf 31337759301641)) (node (lf 17114341567) (lf 8855401011470265925660) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 81372987424776) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 134154915053656) (lf 3375377) (lf 3375377))) (node (node (lf 10847144907794660253730) (lf 7084261372214724771856) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 48933166964745) (lf 123155906297886) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 81373255860236) (lf 7986798631) (lf 7986798631)) (lf 3473749))))) (node (node (node (node (node (lf 90119) (lf 3539287) (lf 90119) (lf 90119)) (node (lf 96218610196615) (lf 9371657637358869921808) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745221) (lf 774711499985092648) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 90169349013516) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760605869319544422404) (lf 963877532305375248) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 10603446296) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8855446056262632734764) (lf 14295916691) (lf 14295916691)) (node (lf 16175194343) (lf 9003074038853966594068) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745353871) (lf 11274838056) (lf 11745353871) (lf 11745353871)) (node (lf 16577454231) (lf 16107044888) (lf 16577454231) (lf 16577454231)) (node (lf 1777753) (lf 1080969471202000960) (lf 1777753) (lf 1777753)) (node (lf 1711438234930479164) (lf 127556637229126) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 48932092846101) (lf 1008922877850550356) (lf 48932092846101) (lf 48932092846101)) (node (lf 17114325167) (lf 9371954881531346681884) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 8707529810309797806088) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 140753058660456) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 95667175669776) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044953874296258756) (lf 7896107275837910876200) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789388489) (lf 8707691942095406694412) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9597722763) (lf 5100822552) (lf 9597722763) (lf 9597722763)) (node (lf 11289920812058490978322) (lf 864786790262095896) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 134704738771155) (lf 8265006131814288850990) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584211049) (lf 101165136543766) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013707411) (lf 11677491246) (lf 12013707411) (lf 12013707411)) (node (lf 106115288703145) (lf 756690504405811228) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311374647496) (lf 139650862661696) (lf 119311374647496) (lf 119311374647496)) (node (lf 1153061708849987774) (lf 91270471270436) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 120956816359564) (lf 1144031961552699459) (lf 120956816359564) (lf 120956816359564)) (node (lf 140750441906360) (lf 7895981169550786134046) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990885) (lf 130851011411976) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 9002902928456405270596) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3211639) (lf 13221601413) (lf 13221601413)) (node (lf 8560118005452542083208) (lf 9371846788543219826704) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939107644646129676) (lf 131952670539816) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943787) (lf 1212436) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720901) (lf 85767007789084) (lf 86321394720901) (lf 86321394720901)) (node (lf 93091568025198314593337364) (lf 900825483422728216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 9371954891426951331886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 140748495257636) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283283) (lf 12885426211) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575925) (lf 8855220867485170778140) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 1144031961552699468) (lf 1810525) (lf 1810525)) (node (lf 141304358772929) (lf 101166210285606) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 303139) (lf 17046683715) (lf 303139) (lf 303139)) (node (lf 125907571875973) (lf 8264952079822667284510) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 130851011411976) (lf 7047258149) (lf 7047258149)) (lf 3424565))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856059404) (lf 774704900767711256) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7584096333) (lf 8265006130714777223212) (lf 7584096333) (lf 7584096333)) (node (lf 131957302050988) (lf 127553281785876) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 9961448974183116652550) (lf 878307491057238046) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857884217955877012) (lf 117653516156952) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 8265096207105371308084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1103514964915290292) (lf 2097280) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671546515) (lf 1144024264971190339) (lf 10671546515) (lf 10671546515)) (node (lf 864795044384964764) (lf 8855337961075482624028) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338135) (lf 131956428636256) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 130854232637496) (lf 3449251) (lf 3449251))) (node (node (lf 99517145063557) (lf 6641530507245635469328) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430036103) (lf 1008893184392658974) (lf 14430036103) (lf 14430036103)) (node (lf 15369543845) (lf 9445624753240890982408) (lf 15369543845) (lf 15369543845)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 92368640737296) (lf 15503581351) (lf 15503581351)) (node (lf 5973286921) (lf 7084333443002902364200) (lf 5973286921) (lf 5973286921)) (node (lf 16577781959) (lf 107761535320076) (lf 16577781959) (lf 16577781959))) (node (node (lf 110512261111943) (lf 10939924496) (lf 110512261111943) (lf 110512261111943)) (node (lf 11142328850567594852366) (lf 1008898681950502936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929188018558074372242) (lf 9372026947921477763116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194287) (lf 101165136543766) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973577) (lf 954857689941966892) (lf 1140973577) (lf 1140973577)) (node (lf 1107989974287270038) (lf 6346391615862070296604) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332287348761) (lf 8265096213702441074752) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089087) (lf 127557845188696) (lf 2089087) (lf 2089087))) (node (node (lf 10330573028832560988180) (lf 14227767331) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11806492703664705601592) (lf 6346436652957855711262) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 141302345474265) (lf 6789077433839769534472) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375389) (lf 140753461313646) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1409392645) (lf 1409392645)) (node (lf 92919941079177) (lf 8264952072126085890064) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874296258696) (lf 1008898681950797864) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080992019110461640) (lf 81373390077966) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624270987) (lf 131948911812632) (lf 13624270987) (lf 13624270987)) (node (lf 1466515) (lf 1080959575597105176) (lf 1466515) (lf 1466515)) (node (lf 121510599237829) (lf 109962840309806) (lf 121510599237829) (lf 121510599237829)) (node (lf 8657969257) (lf 134150485868566) (lf 8657969257) (lf 8657969257))) (node (node (lf 945853788350218387) (lf 954862087988478004) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516147) (lf 92369446043676) (lf 516147) (lf 516147)) (node (lf 761939) (lf 116561655005256) (lf 761939) (lf 761939)) (node (lf 8658083953) (lf 118758262374436) (lf 8658083953) (lf 8658083953))) (node (node (lf 1302559) (lf 15033172003) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 9371720695450234617886) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 7969732104954111623176) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 8560262136579375169606) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7231862348606289805445) (lf 3342711) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 9664299024) (lf 3154485291) (lf 3154485291)) (node (lf 14966907023) (lf 8264925065921484406828) (lf 14966907023) (lf 14966907023)) (node (lf 7315742765) (lf 118757188632596) (lf 7315742765) (lf 7315742765))) (node (node (lf 6346382602072256233604) (lf 954870333855924252) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103916265447573) (lf 1008911876090232856) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 7822284277342989189172) (lf 1761367) (lf 1761367)) (node (lf 1108019665060905138) (lf 118758396592166) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 117110136283269) (lf 1144019869408149568) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074925) (lf 810733699934355484) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 1144046255204073548) (lf 6510321693) (lf 6510321693)) (node (lf 141304291655872) (lf 129753513033766) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1351843) (lf 774698303697911824) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 864777994974527518) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 7305739390291907379208) (lf 7852564549) (lf 7852564549)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 85767007469592) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510157841) (lf 109962706092076) (lf 6510157841) (lf 6510157841)) (node (lf 69826572574767) (lf 7305739396888977145876) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 87420906365063) (lf 954849988058832926) (lf 87420906365063) (lf 87420906365063)) (node (lf 16577405107) (lf 139646433067032) (lf 16577405107) (lf 16577405107)) (node (lf 122610110881943) (lf 117659824472116) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826975162455) (lf 127555697705016) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118208171532423) (lf 117653516156995) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523358271) (lf 1008892084881031196) (lf 8523358271) (lf 8523358271)) (node (lf 6376054815) (lf 76974940848136) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 127556503011396) (lf 3178761) (lf 3178761))) (node (node (lf 125906229436549) (lf 7822122127965194256400) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 8855392005370522796062) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 9445777875628221857800) (lf 7986815079) (lf 7986815079)) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 774698305845559312) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 7896017203845363302440) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 129751768203276) (lf 1908841) (lf 1908841))) (node (node (lf 110512261177481) (lf 1143993478645571600) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384938639) (lf 864785690750451736) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 7896017207143898185774) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718439) (lf 127553416003606) (lf 17114718439) (lf 17114718439))) (node (node (lf 79724123619464) (lf 11544059948) (lf 79724123619464) (lf 79724123619464)) (node (lf 1515577) (lf 7895918118056491204636) (lf 1515577) (lf 1515577)) (node (lf 48933972287513) (lf 8855401031261475225664) (lf 48933972287513) (lf 48933972287513)) (node (lf 14093889002892771967038) (lf 140751984918616) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1286173) (lf 1144030864524427348) (lf 1286173) (lf 1286173)) (node (lf 1441222253865304120) (lf 756691603917439006) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 140752589668572) (lf 91268592222216) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490077) (lf 8707746009480191049784) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 864770298393133072) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663115) (lf 8855392010868080934952) (lf 1663115) (lf 1663115)) (node (lf 1080992019110232232) (lf 127552879132686) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 42333143965709) (lf 548888) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140480991253) (lf 900818886352863256) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 8265096203806836424750) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419347177) (lf 8707908120375079010326) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46731190542357) (lf 12080144436) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564861) (lf 774704902915325980) (lf 1564861) (lf 1564861)) (node (lf 1558297154291384394) (lf 131954818023496) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 70927023743041) (lf 134151425392676) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1288081174635470862) (lf 1144037461594194016) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1728707) (lf 8264925058224903012382) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 8707610875103090622472) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 8781713156148537688168) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 9371900831738748370960) (lf 11745452171) (lf 11745452171)) (node (lf 122059348295822) (lf 7822230229749414133804) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722466349) (lf 134150351650836) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 774704907278172292) (lf 1080971123422527516) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025301) (lf 109956263641112) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 105565196386356) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852564533) (lf 1605700) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087049461892) (lf 109964249628744) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499757) (lf 9371756723147742019612) (lf 499757) (lf 499757)) (node (lf 761933) (lf 9371909876321398472788) (lf 761933) (lf 761933)) (node (lf 3162371) (lf 8781541983078813581350) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 79169937670160) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 8855301933377975222302) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443580645) (lf 7969876220142187741192) (lf 16443580645) (lf 16443580645)) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 734173610343907344) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 10469212184) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513262256455483408) (lf 11543347244) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 110621361578709332567834670) (lf 9002893894868871446548) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671497359) (lf 1080950779504255006) (lf 10671497359) (lf 10671497359)) (node (lf 12416508055) (lf 14227767320) (lf 12416508055) (lf 12416508055)) (node (lf 135804116164807) (lf 131953475846196) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 140749837434936) (lf 16577880279) (lf 16577880279))) (node (node (lf 13745439023113) (lf 131954482479180) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581247) (lf 8855392004271011168284) (lf 1581247) (lf 1581247)) (node (lf 17114603743) (lf 8707502788712033533960) (lf 17114603743) (lf 17114603743)) (node (lf 3178765) (lf 140750776959046) (lf 3178765) (lf 3178765))) (node (node (lf 8412526037914533249156) (lf 6346391609265000529936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 117658348077086) (lf 7047028807) (lf 7047028807)) (node (lf 7449927751) (lf 9445840926023005159432) (lf 7449927751) (lf 7449927751)) (lf 3375445)))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 9371720687753653223440) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 7822284270745919422504) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807456308923179341512744) (lf 127552744914956) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900812293645844612) (lf 89620801110040) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176664260750) (lf 1008900880973791256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 9371756733043346669614) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372026984762366017710) (lf 140747555733526) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731932296) (lf 864786796906020910) (lf 9731932296) (lf 9731932296)) (node (lf 35737953443865) (lf 9371657643955939688476) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709622509769) (lf 123158187999296) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304358887615) (lf 135255768875116) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1279072875734867980) (lf 14362001443) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1153027620231151800) (lf 9371702681051725103134) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876647) (lf 108860778528776) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 9445624779629170049080) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 9371810759746200797200) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551710733) (lf 117659019165736) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 8707908115977032499214) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017446539126980612) (lf 878288799225069596) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864357) (lf 1008905279020367896) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206549) (lf 117659421818926) (lf 134705007206549) (lf 134705007206549)) (node (lf 140753663541480) (lf 101166076067876) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 46732801187861) (lf 963875879145463872) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564843) (lf 94568469331996) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 14227767372) (lf 1827027) (lf 1827027)) (node (lf 8657838145) (lf 8560262117887677497380) (lf 8657838145) (lf 8657838145))) (node (node (lf 122058542669974) (lf 16107724912) (lf 122058542669974) (lf 122058542669974)) (node (lf 97926681115941660810297348) (lf 7084360459103108497438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 108860778528776) (lf 1597603) (lf 1597603)) (lf 3506477))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 131951059927056) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770662473870) (lf 98967589650476) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057873069) (lf 8707610881700160389140) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 17043571204103) (lf 1144021518205829148) (lf 17043571204103) (lf 17043571204103)) (node (lf 6936804533563976614036) (lf 1080973869248479256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 963869282075770932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 1933420) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 17044108140563) (lf 13422362659) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953559197) (lf 8265006121918684200988) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 123159664394326) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 108863999754296) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414894044026257412) (lf 1143993478645219344) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 109961766567966) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 9445615746041636225032) (lf 15906676933) (lf 15906676933)) (lf 3195205))) (node (node (node (lf 40134926016521) (lf 900799095143686160) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062944631225090188) (lf 864777994168942616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 116559775957036) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 9002983966861419020308) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11745222795) (lf 13087522846) (lf 11745222795) (lf 11745222795)) (node (lf 16577355943) (lf 1144031961552699416) (lf 16577355943) (lf 16577355943)) (node (lf 9076798002144061571222) (lf 109964048269376) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 129755526299716) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945346057) (lf 1597516) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564847) (lf 117658213859356) (lf 1564847) (lf 1564847)) (node (lf 14967038111) (lf 6789068426640514777096) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 140751984918616) (lf 3408145) (lf 3408145))) (node (node (lf 88859811084653856798556166) (lf 711647911062257680) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 9371954882630858309662) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 7969660049559096819724) (lf 6912794663) (lf 6912794663)) (lf 3539285))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 6346436645261274316816) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166948361) (lf 8264916056523206393896) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 91268860657676) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605869320014209030) (lf 1008913528579162128) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 61026049810447) (lf 1144001175226662936) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309215443) (lf 123156845821996) (lf 16309215443) (lf 16309215443)) (node (lf 132507192058031) (lf 9076897043945958047764) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6420178585566483398790) (lf 13087604776) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577257623) (lf 1144046255204073496) (lf 16577257623) (lf 16577257623)) (node (lf 53332287348821) (lf 12885524544) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711438234930348092) (lf 129755660517446) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 48932092846089) (lf 1080980469741125716) (lf 48932092846089) (lf 48932092846089)) (node (lf 17114325151) (lf 131951865233436) (lf 17114325151) (lf 17114325151)) (node (lf 6510338137) (lf 9002677715489687502856) (lf 6510338137) (lf 6510338137)) (node (lf 3408153) (lf 134156257230956) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 10920724715757726105608) (lf 9371729694952907980816) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 972888033719779464) (lf 8265042157312772997160) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789388457) (lf 7969876222341210996748) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476770955) (lf 116559171977240) (lf 11476770955) (lf 11476770955)) (node (lf 1482931) (lf 95662612267032) (lf 1482931) (lf 1482931)) (node (lf 119311307530389) (lf 8855301942174068244526) (lf 119311307530389) (lf 119311307530389)) (node (lf 8657969263) (lf 108861718052886) (lf 8657969263) (lf 8657969263))) (node (node (lf 14161191059) (lf 1144009973803499566) (lf 14161191059) (lf 14161191059)) (node (lf 105565532881064) (lf 7822176177757792567324) (lf 105565532881064) (lf 105565532881064)) (node (lf 123159866687688) (lf 1080973869248512072) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153061708313116862) (lf 7969741127546529169444) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 120958896808084) (lf 1144031966183538774) (lf 120958896808084) (lf 120958896808084)) (node (lf 565315) (lf 8264916051025648255006) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 134149546344456) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 8560262135479863541828) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468488) (lf 954842291477512208) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040681671) (lf 139649252048936) (lf 16040681671) (lf 16040681671)) (node (lf 1071986469458493610) (lf 101165002326036) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 95117487743109) (lf 107212853313564) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973740197) (lf 105558217064472) (lf 101716973740197) (lf 101716973740197)) (node (lf 9002984002601856041108) (lf 131953073193006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662547) (lf 1359910) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626117) (lf 12886237248) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575917) (lf 95667980976156) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 1080987063388209228) (lf 6510321749) (lf 6510321749)) (node (lf 141303419248833) (lf 107763280150566) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 319523) (lf 17047249022) (lf 319523) (lf 319523)) (node (lf 1026937276696404162) (lf 8855247890182446678046) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852630117) (lf 134149546344456) (lf 7852630117) (lf 7852630117)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238057828838834188) (lf 783712100156669976) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510190609) (lf 8855301941074556616748) (lf 6510190609) (lf 6510190609)) (node (lf 130307833233580) (lf 129752305074196) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 87420906365067) (lf 900806791725080606) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424645268) (lf 123151745384472) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 116560312827956) (lf 119311441748167) (lf 119311441748167)) (node (lf 134705476960436) (lf 107764488110136) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 118208171532435) (lf 116559171977292) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 109961632350236) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 9372026976508780085344) (lf 8523620447) (lf 8523620447)) (node (lf 3457285) (lf 134152767569976) (lf 3457285) (lf 3457285))) (node (node (lf 125906229469349) (lf 7084252365015470014480) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 1080950779504328734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 8560262102494514708488) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 9371702673355143708688) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028745) (lf 7895990182247599030312) (lf 7047028745) (lf 7047028745)) (node (lf 16577781927) (lf 108861046964236) (lf 16577781927) (lf 16577781927))) (node (node (lf 92918464454789) (lf 9664225296) (lf 92918464454789) (lf 92918464454789)) (node (lf 96218744414351) (lf 1080956277062172696) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 139649520484396) (lf 1744981) (lf 1744981)) (node (lf 17114718443) (lf 107762206408726) (lf 17114718443) (lf 17114718443))) (node (node (lf 1140957193) (lf 963864884028997667) (lf 1140957193) (lf 1140957193)) (node (lf 1107986675349635222) (lf 6641539521041959993372) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 48934106505241) (lf 116561118134336) (lf 48934106505241) (lf 48934106505241)) (node (lf 14093889002893308969054) (lf 129756868477016) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 84628054252196339615170568) (lf 14228414548) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11806492703664705601592) (lf 6420223629252828135454) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564942040) (lf 7969669054559328321544) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391773) (lf 140753863966836) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 8855247882485865283600) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296242312) (lf 11274911784) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080992019110461608) (lf 6051207674188580175886) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 909820592747806859) (lf 131954482479128) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1990835) (lf 11677319192) (lf 1990835) (lf 1990835)) (node (lf 134705007239381) (lf 963865983540887598) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192107241) (lf 140747555733526) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 954862082686738484) (lf 1220629) (lf 1220629)) (node (lf 516139) (lf 9371702679952213475356) (lf 516139) (lf 516139)) (node (lf 761931) (lf 117661166649416) (lf 761931) (lf 761931)) (node (lf 8658083937) (lf 127554355527716) (lf 8658083937) (lf 8658083937))) (node (node (lf 1288063580368977934) (lf 15033720928) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1614019) (lf 7084333437505344225310) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 8707601867903835865096) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 9445840960107865620550) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 1143993478645645328) (lf 11745468587) (lf 11745468587)) (node (lf 16040648847) (lf 95669054717996) (lf 16040648847) (lf 16040648847)) (node (lf 7584194661) (lf 127553281785876) (lf 7584194661) (lf 7584194661))) (node (node (lf 702640716170477700) (lf 963856087936163868) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702859493557) (lf 1080969471201902616) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254355) (lf 7896071253637961613364) (lf 65426915254355) (lf 65426915254355)) (node (lf 2007157) (lf 127554489745446) (lf 2007157) (lf 2007157))) (node (node (lf 810733704834072708) (lf 1144019866924638272) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074909) (lf 7896017197248293535772) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 17046683724) (lf 6241820749) (lf 6241820749)) (node (lf 1157564758318907584) (lf 134151559610406) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1368227) (lf 783705503086870544) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 7822284265248361283614) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564517) (lf 7969822176946659196936) (lf 7852564517) (lf 7852564517)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 1335363) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125901) (lf 963856087935844376) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583899665) (lf 954857684640301100) (lf 7583899665) (lf 7583899665)) (node (lf 69826438324271) (lf 7969822183543728963604) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 96216999387271) (lf 963857187447791646) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819308711) (lf 963886874261880856) (lf 12819308711) (lf 12819308711)) (node (lf 135804250415303) (lf 9371909858729212428340) (lf 135804250415303) (lf 135804250415303)) (node (lf 1684411689229664342) (lf 129754720993336) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 14429708439) (lf 123156241842252) (lf 14429708439) (lf 14429708439)) (node (lf 4228243487) (lf 1080949679992700956) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 76974940848136) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 130855037943876) (lf 3211529) (lf 3211529))) (node (node (lf 6641602578041397330052) (lf 8264843985735028801552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 116558836432926) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 8781713103371979554824) (lf 7047274567) (lf 7047274567)) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 7822194185559232315408) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906183) (lf 8264952085320225423400) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129453998121) (lf 134149814779916) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 756683911430455428) (lf 1144021517400522768) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 855780147877691534) (lf 94563100622872) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 8264952088618760306734) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452463) (lf 129752439291926) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79724123619464) (lf 11543273516) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953542185) (lf 8264852999531353325596) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287234073) (lf 117660629778496) (lf 53332287234073) (lf 53332287234073)) (node (lf 14093884494345342271550) (lf 129757942218856) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1279055281468375052) (lf 1144030862041055299) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 141300197744825) (lf 7895963155152276619294) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668568) (lf 1114120) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522845) (lf 8781532985775163473976) (lf 3522845) (lf 3522845)))) (node (node (node (lf 78582687194285503361908741) (lf 3260783) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 101716168319113) (lf 7822284257551779889168) (lf 101716168319113) (lf 101716168319113)) (node (lf 5167996997) (lf 116559507521576) (lf 5167996997) (lf 5167996997)) (node (lf 1080992018976014504) (lf 127552879132686) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 42334217707533) (lf 1597464) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412517) (lf 98961147199512) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 116559910174766) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153054011731837160) (lf 9445777883324803252246) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 29138736029701) (lf 1144013269854871604) (lf 29138736029701) (lf 29138736029701)) (node (lf 1548467) (lf 7895981168451274506268) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 139651399532616) (lf 1827037) (lf 1827037)) (node (lf 70927023611969) (lf 140748495257636) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10551960982613777367054) (lf 1144037463741677664) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734412161093) (lf 8855220868584682405918) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 9445480638052814864392) (lf 1925283) (lf 1925283)) (node (lf 3457321) (lf 9003074085033454960744) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 117657408552976) (lf 15772016811) (lf 15772016811)) (node (lf 130855441318030) (lf 7896017206044386557996) (lf 130855441318030) (lf 130855441318030)) (node (lf 7315693645) (lf 140747421515796) (lf 7315693645) (lf 7315693645))) (node (node (lf 774704907479523460) (lf 10940022812) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103915996881045) (lf 954873077803057176) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003799) (lf 9371810779537410097204) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852433461) (lf 1622086) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957683957892) (lf 954873077803057219) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499741) (lf 864776895462899740) (lf 499741) (lf 499741)) (node (lf 6241755165) (lf 123159530176596) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 8560262118987189125158) (lf 3187075) (lf 3187075))) (node (node (lf 29140078370853) (lf 954842291477086224) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 105563719991326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 8560172030501967134728) (lf 15638241477) (lf 15638241477)) (lf 3522881))) (node (node (node (lf 1122313) (lf 774708755769425936) (lf 1122313) (lf 1122313)) (node (lf 130304812884109) (lf 1144000075715018776) (lf 130304812884109) (lf 130304812884109)) (node (lf 1513271052548505616) (lf 1144008871808434220) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 13503521126143666995246) (lf 8560181044298291658772) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745239183) (lf 1080971123556745246) (lf 11745239183) (lf 11745239183)) (node (lf 16577405095) (lf 1144030862041055256) (lf 16577405095) (lf 16577405095)) (node (lf 135804116066455) (lf 9372026952319524274228) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323415) (lf 108864805060676) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 31337759301653) (lf 622627) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953575599) (lf 116558702215196) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 5534689829625983565832) (lf 15101321375) (lf 15101321375)) (node (lf 3195149) (lf 127557845188696) (lf 3195149) (lf 3195149))) (node (node (lf 8412526040113556504708) (lf 6420178585559972954128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528713) (lf 9371909846634584522782) (lf 4899528713) (lf 4899528713)) (node (lf 7449927719) (lf 78074720927756) (lf 7449927719) (lf 7449927719)) (lf 3391829)))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 7084333429808762830864) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502109321) (lf 8265006128515753967656) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404873) (lf 134149814779916) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 900812294115631238) (lf 95660598911000) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1071961176664227982) (lf 1080958476085461016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974708232082422267924) (lf 864786791067549742) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1974385) (lf 8707601875600417259542) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 878307492130979886) (lf 1543675923) (lf 1543675923)) (node (lf 12953526453) (lf 6346436651858344083484) (lf 12953526453) (lf 12953526453)) (node (lf 123709622493385) (lf 9371954901322555981888) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310388959) (lf 140753327095916) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10478164998020038557708) (lf 14362632278) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1153027620231151800) (lf 6641602572536254922782) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 118756383326216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 9445705844422462865464) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 828755251310133384) (lf 900799095412162576) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7315497029) (lf 9371909852132142661672) (lf 7315497029) (lf 7315497029)) (node (lf 15906726091) (lf 82473304375316) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720907) (lf 810737553593761820) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864341) (lf 1080962874132037656) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 9371909855430677545006) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753663525096) (lf 107763145932836) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 83418980840614172431630340) (lf 1008911880586788928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466539) (lf 7084333436405832597532) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 1144030862041055308) (lf 1827019) (lf 1827019)) (node (lf 70926084087873) (lf 9002983975657512042532) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 122058542669966) (lf 1144046255204073539) (lf 122058542669966) (lf 122058542669966)) (node (lf 97926681115943859833552900) (lf 7379508364282998194206) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 118756383326216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359023))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 11068316684945203691532) (lf 9372026932528314974224) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6510190665) (lf 9371756731943835041836) (lf 6510190665) (lf 6510190665)) (node (lf 132507057823917) (lf 9002758786880050085908) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 25840603766799) (lf 783715955963707422) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759972) (lf 13422362648) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 1008905279020564532) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706416615636) (lf 1949806) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 17044108140551) (lf 13423108168) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685058221) (lf 8855301932278463594524) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 131955757547606) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 118759604551736) (lf 3326211) (lf 3326211))) (node (node (lf 99517413531813) (lf 5829873768000938803216) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512007) (lf 9371846796239801221150) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 7969885227341442498568) (lf 15906676901) (lf 15906676901)) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 79169938022416) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877763674252) (lf 86866519113752) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 8855401020266358947884) (lf 5839167571) (lf 5839167571)) (node (lf 16175194347) (lf 8707908119275567382548) (lf 16175194347) (lf 16175194347))) (node (node (lf 96217938911367) (lf 1144003926154002462) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577355927) (lf 1080987063388209176) (lf 16577355927) (lf 16577355927)) (node (lf 9076770979996205891734) (lf 954868679756578880) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050111280365782) (lf 134153572876356) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 48932092846103) (lf 139646433067075) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564831) (lf 9371909845535072895004) (lf 1564831) (lf 1564831)) (node (lf 2089183) (lf 7305577260705321746440) (lf 2089183) (lf 2089183)) (node (lf 3457297) (lf 129757942218856) (lf 3457297) (lf 3457297))) (node (node (lf 10847144904496058220550) (lf 8264852992934283558928) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286981) (lf 131951999451166) (lf 5973286981) (lf 5973286981)) (node (lf 16040927463) (lf 9002677717688710758412) (lf 16040927463) (lf 16040927463)) (lf 3359063))))) (node (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 11342766215) (lf 6420223621556246741008) (lf 11342766215) (lf 11342766215)) (node (lf 57729259970569) (lf 8855211866882985787432) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1146892) (lf 16040911047) (lf 16040911047))) (node (node (lf 92918464454791) (lf 1080943082922860560) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026049777679) (lf 810740295393411096) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 9371954890327439704108) (lf 14430134419) (lf 14430134419)) (node (lf 17114734831) (lf 9445831925420820168724) (lf 17114734831) (lf 17114734831))) (node (node (lf 1187857) (lf 878307491996762156) (lf 1187857) (lf 1187857)) (node (lf 855785096216887446) (lf 17046683672) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48934106603545) (lf 1144019866924712000) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711438234393477180) (lf 134153707094086) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 10330428896601853558792) (lf 1080980466318344259) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 9372026939125384740892) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450695256) (lf 82472499068936) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3424537) (lf 140753327095916) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 2483101701) (lf 2483101701)) (node (lf 10920940896786378440712) (lf 7084360451406527102992) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1044945627757707400) (lf 109962437656616) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108474212521) (lf 8707836057283482812428) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624254603) (lf 116553870237720) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 963865983540641816) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 105564793733166) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584194665) (lf 118757322850326) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013723795) (lf 1144009971319988270) (lf 12013723795) (lf 12013723795)) (node (lf 516157) (lf 8264898035527627112476) (lf 516157) (lf 516157)) (node (lf 123159866671304) (lf 13422395464) (lf 123159866671304) (lf 123159866671304)) (node (lf 1148553160883421374) (lf 8707610890496253411364) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120958896808076) (lf 1080987066810892384) (lf 120958896808076) (lf 120958896808076)) (node (lf 581699) (lf 8855211861385427648542) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 140746616209416) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 8707836088069808390212) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3277175) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962452104) (lf 1008885487811264528) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13624729743) (lf 783720898263105580) (lf 13624729743) (lf 13624729743)) (node (lf 1941613) (lf 107762072190996) (lf 1941613) (lf 1941613))) (node (node (lf 95118293082253) (lf 954852741669879836) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716973740181) (lf 954868679756480536) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 139649654702126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 101166210285606) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670533) (lf 12885450816) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575901) (lf 9371729701549977747484) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 15033172044) (lf 6510321741) (lf 6510321741)) (node (lf 141304291786976) (lf 118758396592166) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 352291) (lf 702640708586242064) (lf 352291) (lf 352291)) (node (lf 954873085387358340) (lf 98966650126366) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315693637) (lf 140746616209416) (lf 7315693637) (lf 7315693637)) (lf 3391803))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856010252) (lf 810733698323546136) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7583932433) (lf 105564659515436) (lf 7583932433) (lf 7583932433)) (node (lf 131957302001836) (lf 135249863294996) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 96216999387275) (lf 86866519416862) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416606375) (lf 131948912148504) (lf 12416606375) (lf 12416606375)) (node (lf 119311441748119) (lf 8265105214304626065460) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 108863999754296) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 116553870311491) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 954848888547278876) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 139653010145376) (lf 6510338079) (lf 6510338079)) (node (lf 3514795) (lf 140749837434936) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 7379400270195359711248) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 10603823134) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 8707836055084459556872) (lf 1892455) (lf 1892455)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 7084324422609508073488) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 95668786282536) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 118756651761676) (lf 15503777959) (lf 15503777959))) (node (node (lf 110510650499205) (lf 13087408144) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384971431) (lf 11274616856) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 7084360467899201519662) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773485231) (lf 108861718052886) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1224988445433233416) (lf 1080958479508570156) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107989974287171734) (lf 7084261378811794538524) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 53332287332425) (lf 9371900858127027437632) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093889002893308969022) (lf 130856380121176) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 10330573028832560988168) (lf 14227767363) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441222253865320508) (lf 7084306415907579953182) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 123709958095064) (lf 9002686722688942260232) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440925) (lf 140753998184566) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335497) (lf 98965710602256) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 1144006672785178664) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 1163278) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 286744) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 1144009971319816216) (lf 16308920467) (lf 16308920467)) (node (lf 121510599237781) (lf 1008901980485681198) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303419363565) (lf 7969822184643240591382) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 29139004465171) (lf 1008913530995081268) (lf 29139004465171) (lf 29139004465171)) (node (lf 417835) (lf 6420241642551826022428) (lf 417835) (lf 417835)) (node (lf 778323) (lf 9371909869724328706120) (lf 778323) (lf 778323)) (node (lf 8658083905) (lf 129753378816036) (lf 8658083905) (lf 8658083905))) (node (node (lf 1288081172555022350) (lf 15033172035) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1630403) (lf 783713201681711134) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 91268592222216) (lf 1892515) (lf 1892515)) (node (lf 3260711) (lf 8707908156658962727000) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 8265096187314162008080) (lf 11611234443) (lf 11611234443)) (node (lf 16040845455) (lf 7084360466799689891884) (lf 16040845455) (lf 16040845455)) (node (lf 7584194637) (lf 129752305074196) (lf 7584194637) (lf 7584194637))) (node (node (lf 774698310208405636) (lf 963877533110681628) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973625493) (lf 12885426200) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 8265006135112823734324) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679221) (lf 140748629475366) (lf 7852679221) (lf 7852679221))) (node (node (lf 954848892909928580) (lf 1144021520621748288) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 499765) (lf 8264952078723155656732) (lf 499765) (lf 499765)) (node (lf 761941) (lf 8855401042256591503444) (lf 761941) (lf 761941)) (node (lf 1157564758318907584) (lf 140748629475366) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1400995) (lf 810727101253746704) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 7896071241543333707806) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 8560117987306438590472) (lf 6778560549) (lf 6778560549)) (lf 3440961))) (node (node (node (lf 13355901063) (lf 702640711203520528) (lf 13355901063) (lf 13355901063)) (node (lf 103915460010125) (lf 1008892084880637976) (lf 103915460010125) (lf 103915460010125)) (node (lf 7584096273) (lf 963864884029259820) (lf 7584096273) (lf 7584096273)) (node (lf 69826438291503) (lf 8707691946493453205524) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731956871) (lf 963877533244899358) (lf 9731956871) (lf 9731956871)) (node (lf 12819308695) (lf 1008922871206674456) (lf 12819308695) (lf 12819308695)) (node (lf 119311441649815) (lf 8855446060660679245876) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421719) (lf 130854232637496) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14429642887) (lf 131952334995532) (lf 14429642887) (lf 14429642887)) (node (lf 8523341871) (lf 10469605404) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 7969624018563054534664) (lf 15101321431) (lf 15101321431)) (node (lf 3293449) (lf 140750642741316) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113757855906) (lf 85771570872336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 9371900839435329765406) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 9003074032256896827400) (lf 7047274535) (lf 7047274535)) (lf 3244369)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 8855211853688846254096) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502125705) (lf 98967321215016) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282160193960349040712) (lf 101164465455116) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 900799099506311300) (lf 89620666875928) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071961176664260774) (lf 954857684640038936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632900) (lf 8855247898978539700270) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911023) (lf 130851950936086) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731948684) (lf 1144008871808360492) (lf 9731948684) (lf 9731948684)) (node (lf 35737953542169) (lf 8855148809891132719132) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622509781) (lf 9371909865326282195008) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304358953199) (lf 134155988795496) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1279072873654419468) (lf 1080981565829988419) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 141300197728441) (lf 8264898036627138740254) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589652184) (lf 101164197019656) (lf 140752589652184) (lf 140752589652184)) (node (lf 3359007) (lf 9445615772429915291704) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160357) (lf 8265006115321614434320) (lf 128105521160357) (lf 128105521160357)) (node (lf 7315497035) (lf 9371900844932887904296) (lf 7315497035) (lf 7315497035)) (node (lf 1925227) (lf 140747018862606) (lf 1925227) (lf 1925227))) (node (node (lf 42333143932933) (lf 139648916504600) (lf 42333143932933) (lf 42333143932933)) (node (lf 64324987412501) (lf 954862082686615576) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 9371900848231422787630) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507124990184) (lf 91270471270436) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46732801155093) (lf 107215269232704) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548459) (lf 8264916049926136627228) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 1008922871206674508) (lf 1810643) (lf 1810643)) (node (lf 8657969249) (lf 7305739405685070168100) (lf 8657969249) (lf 8657969249))) (node (node (lf 104464276177038) (lf 16107462768) (lf 104464276177038) (lf 104464276177038)) (node (lf 97926681115943860034904130) (lf 95668115193886) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990851) (lf 101164197019656) (lf 1990851) (lf 1990851)) (lf 3391789))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 123154966773776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783528078) (lf 8264952087519248678956) (lf 130856783528078) (lf 130856783528078)) (node (lf 7315693613) (lf 8707601874500905631764) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171471) (lf 10469531676) (lf 1171471) (lf 1171471)) (node (lf 134702859460757) (lf 963880277192015896) (lf 134702859460757) (lf 134702859460757)) (node (lf 52232641372183) (lf 109963242962996) (lf 52232641372183) (lf 52232641372183)) (node (lf 13724904574675183108148) (lf 1769560) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 954862087519248516) (lf 1080973869248479299) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953559221) (lf 7822284264148849655836) (lf 12953559221) (lf 12953559221)) (node (lf 761885) (lf 131955623329876) (lf 761885) (lf 761885)) (node (lf 3227907) (lf 8707908129171172032550) (lf 3227907) (lf 3227907))) (node (node (lf 88255274378863047984037892) (lf 1080943082922508304) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504384708614) (lf 9371810767442782191646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 8707745983091911983112) (lf 15638241445) (lf 15638241445)) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 864780748316999696) (lf 22541666230281) (lf 22541666230281)) (node (lf 846771849111306380) (lf 774706000279355416) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513271053890682896) (lf 8265096202707324796972) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 13503584177088541573166) (lf 9002902902068126203924) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 96217938911371) (lf 10940039198) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577405079) (lf 1080981565829988376) (lf 16577405079) (lf 16577405079)) (node (lf 9076798002144061571270) (lf 139650057355316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 118760409858116) (lf 17114783975) (lf 17114783975))) (node (node (lf 48929945346069) (lf 1335372) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575583) (lf 8265105201110486532124) (lf 12953575583) (lf 12953575583)) (node (lf 1827031) (lf 81372987424776) (lf 1827031) (lf 1827031)) (node (lf 3244303) (lf 129756868477016) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 6641539514444890226704) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 8855446048566051340318) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 81373255860236) (lf 7986798663) (lf 7986798663)) (lf 3424597)))) (node (node (node (node (lf 1335443) (lf 3195235) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 783705505100316688) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 105564391079976) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 140746884644876) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 900812294115631236) (lf 98966985670680) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8781505959233624260750) (lf 11543085080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400518164) (lf 7822284274044454305838) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856946281) (lf 9002749780780306956310) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422740499) (lf 1080959575597277230) (lf 3422740499) (lf 3422740499)) (node (lf 12416622761) (lf 6641584557038233780252) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905638600) (lf 131954281152576) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1153061708850118878) (lf 134156391448686) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 103914386137229) (lf 14362001475) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922748) (lf 7084324430306089467934) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892581) (lf 127552476479496) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 9445777902016500924472) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3277173) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468516) (lf 8855337954478412857360) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5167947789) (lf 8855446054063609479208) (lf 5167947789) (lf 5167947789)) (node (lf 15906726059) (lf 6789077440436839301140) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743115) (lf 900805692213452828) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987297813) (lf 12080021528) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 8855446057362144362542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913395) (lf 127554355527716) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 1080969474624847936) (lf 99516339626131) (lf 99516339626131)) (node (lf 104466222563498) (lf 7895990175650529263644) (lf 104466222563498) (lf 104466222563498)) (node (lf 1728715) (lf 1080981565829988428) (lf 1728715) (lf 1728715)) (node (lf 141304358904033) (lf 9445705833427346587684) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 999903581552427150) (lf 1144046259834699888) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125908377215173) (lf 810734799445983262) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 127552476479496) (lf 7852597349) (lf 7852597349)) (lf 3277107))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856059428) (lf 139647641436176) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7583932489) (lf 864785691555921964) (lf 7583932489) (lf 7583932489)) (node (lf 131957302051044) (lf 107762072190996) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 25840603750411) (lf 810737553727979550) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424759956) (lf 1144024264971190296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 1080962874132234292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416615604) (lf 1998964) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47830836387863) (lf 13422362691) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058205) (lf 105563585773596) (lf 12685058205) (lf 12685058205)) (node (lf 123160135106716) (lf 9372026971011221946454) (lf 123160135106716) (lf 123160135106716)) (node (lf 3350935) (lf 127555697705016) (lf 3350935) (lf 3350935))) (node (node (lf 95119098552453) (lf 6198808649475800924176) (lf 95119098552453) (lf 95119098552453)) (node (lf 118210990497927) (lf 954849988058906654) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 8560181037701221892104) (lf 16443547845) (lf 16443547845)) (lf 3293509))) (node (node (node (lf 79791760533807327459983364) (lf 107212048007184) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 954849988058529816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430150867) (lf 117659287601196) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 9003056024455457079316) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671480967) (lf 1144021518340046878) (lf 10671480967) (lf 10671480967)) (node (lf 12819161239) (lf 15033171992) (lf 12819161239) (lf 12819161239)) (node (lf 9076798002144061472918) (lf 963875879145537600) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8658002029) (lf 140750642741316) (lf 8658002029) (lf 8658002029))) (node (node (lf 31337759285257) (lf 139651063988300) (lf 31337759285257) (lf 31337759285257)) (node (lf 2089151) (lf 8855446047466539712540) (lf 2089151) (lf 2089151)) (node (lf 1826975) (lf 7969660047360073564168) (lf 1826975) (lf 1826975)) (node (lf 3490065) (lf 130857453863016) (lf 3490065) (lf 3490065))) (node (node (lf 10847144907794593103878) (lf 8855148803294062952464) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047028805) (lf 9372026940224896368670) (lf 7047028805) (lf 7047028805)) (node (lf 16577798375) (lf 82472767504396) (lf 16577798375) (lf 16577798375)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p37646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x132601c8094898b131429b84c8a27b174c358907687970eb41e5513b8aba068a89cc5ff0c5944de29f853d09ed1f8e19e82948fb71f6c428805d0fc544d620f9124a2670eb402183c8a2630c941be82c785960b1c19f512f85a60542896c5972171441630083af082a4412895c2e9067d410e1d785ff082a410a180c57d0e4d0bee17d8301067d44a6428881f0b3921064278840a24f180420891258baa18c23f1c7e32125448e00c80d28ed70eb43b5512189fe197a88fc0f5023144763c68798a237113408c5085a10a1f6a0aac19f02a944660e285f903f91dae023876aa22f07142fd81fc8ed7106c1e54085838a05e43b58084a22b0e9c2fb84cf07a9444e1c284eb8b0206ea273c4eb09ce150227fc5b10db913f627e853b09fd444636185df0b79443e29383d90a411dbe407876ea21b018404d430f8c1601941f2430d861a0ce4187510b806e044485a51098ba618c23bbc8450eed441e2db85ab220b13bc1f25103800e05c2880c23b21ff108404e42e583c6052c170c2e5066a0b8287ec56506e243ee38890f99f9a06c287bc57707b213da87ac5590ade163a879c5710b2543c62be86870e3d40761c1901ca1df0d241a98c4ea1db14d4875c37f0e4543a601b80950022033a873d0e71c8a060477450e782fe06147254ebf862a437a75dd0e71d763afc10e8eea9d7708841118ebaa1cf367c6cb821f1b2143967908ec3057e3952871c1cb008207b2870c3690ace417a86fcabf0636334a86ed0dd1c963ba40ba8e90a1bb4374722817d1c7943760c181771d151b9636a8b748dc3156428e858e8ccf1b942d186e08cc7199c2d08662a1b7154c05a90610cb2098c86cc85b0f7320f43dc50d788b211440558104a1ab178c0fa50d389521502868c0a30195433e19990cd8aea06f2865c0f900450bc617882eb067d43263348450a18f0dec18350c5824205c2861c59f2183168434d482f8f9220ba85fc12102a542f635e90bb8c76199285cc0a3020942de2bb8540a16b028c06750b38282429a858c375204142b629a90aca15f15c42c790ad8a721142855c3ad0ab20f322cbc57f037516562cb85350b2942a61d685df079a157425e81a4a14f15740d250a58d0e1d2a851c2790502093c066501f8702407a850c5750b1d427e05180cca13b1204365509b839e093c01150999f92053284bc3750731425600a85bca12717ec1e9c3a707a542461d3805d07a91e963d2883f906e20fa847c2a5067d42360e686090b791dae0fe87ab0ed5422e09484e7091542262b88452a10f017c83447a38f464216428876c8fe3203c3f850838fc21faa840c24d052941fe42c87f7909a1fda83ec3ad083a00f41e5507b8b7a1b1c2a050798b061d4283bc5fd0c5921561b3838a8ec321543b088130b0d41d61a3838c87730e941dc43d1874e0f423f0c84f0fc141ce75c8ed9042a3b120ebc1c303ad41c60308096a0df0e942e083ff077141b62b8858ea0d71b142a05069849a02a408250678242053a06ac581070a1c92068c0d10012035282fd05f0b0d41962bc86f90e45418e1b3903ca0c30d4c32c8706a0bf0e3c82ec81710321f4a82dc5730e860de439244df89be41663b1879aa0af358c82ac72b1acd414e5fd872b17ed0e8e1d18d1d0e5634621d1c7390e5e35921d0cafd0e722b2a0abc587092606620a8c1510016055a04fc3a306660e8204ec09f000e0272828c0610139413e02383c6a09b1c4c825c86110211e1e4268786a0930e0c39350478baa0f12822c37f0e41410e27683e4851b02a41468104a0830ab419f503f854a0c2281ec349071d40ee00c8170a0730e445b780b5167540de1d681cb0092008a81ac5db078940ce2ed83cca063178c02483c8900321443d147a982460cfa3afc75f0f511e5e4008796a05f077c0115027a04e1e5a816c669053540ae2ad8fc0a053040c14d502790c62042812c1470282008a811c1032043093414d501f8afe040c0de501d8afa1a64392501b86b60e7a80cc3590735405e80b87430e7e340a80bcd450e8234023c0c8370f01405636186dca02721443ed47fd90c61ff2808c78d10251ede42b87b6a01f3f54409480190c6214a3b1c763100140361ad81a68fbf1f7c40787a6a01709347f850098fb6214441450078f86213442c5005849a0a5a801c5ff0c5518d62e986df0b5618aa319c6330b3e18d2800c79310b93ffe05786471fe93ff603b8d949fcf0d447f34ffb90c2214a7fcc35907310a7e188833d053d3fde0e781d1067d3fd6126827c9fe71f343c6c8570f191dfe7ef838a8ecf1d9c3bf4ff183ba0d7413b47c190ae1f027f7c3b1076615027f6c47d09bd3fae09686cd09853fa632882629fcf155c32887069fcb0a947f1c24d06ba0cfa7f0c55703313f7e7ea87cc9fbb069c0d1835f02a53f6e2ab8704903b1e843d5c84f0f551f5606e8e2e8ed31da43ea47558eaa20742ce47bd90c61ef27ecc12100453f5e23f84c28487078c1214fd590ae21527e9c1b31fa31f2c7e7c8630f2d3f36434879d90321e72430c86310c13f2e057827c9f930c8c7e3c35707313f161c78fc390c2218c3e54fc186c2069a7dfc3671f7b0d1c1c780b10fa6066c3c9c7670f250e4e3c688570ef50e461c88c73016628621c8c0b10172292a193c393064e0e427ddc54b068e06627dcc56706d206c27dbc43108a1) (ReplayFast.packedGroup 6 0x94432f524b808e4442924c5b10cbd3f1e1b9831d1f8d491e25a8666a48b01140f6524382b21b9c185524184020a5291fc3210c6548f62eb81eea477156c80652398ab6069a91bc5d7007607c28cac41923293f660338fd8a46b010408d518b80d2462a919c7ab03f948c602081f0a45f1f2c1c7521f8bc6487a3d1c7a303b148660229218a45b175c83b4155807e05528f7c5e3009247ba915cfe5041948a63ff84daa44f010c1e34a89881e2a22912c5e300920f32417c5ed07f6009c2e1882ea447095c19f52218c86095a90fc0490795009601285e9021a1a8c417c82f010113a627484e50a814876134833ea43712cc827444b888e112a90cc2370bae485616781f28cf30aec90a46778ba618aa2cdc6770b3619e290bc5cf077148562e681d8a4270a9418552118c02483e20a8630a3e301b48f8520d8c1e08323b9c06301351d4e3a987730175482e1af81a0a413108401d82392219481e3fb87c6a40b17840f95203857e305a900c2a506f60c2a8ffc53509f547f61ae8ff4a3f7175c20c86010c6147e62eb81f0a16f11fc85b51f78a76163a8fac23b0135467e2fe919ea3e700ec13d51f18c06175c8f7c20d03e63f940f851ed8bc607ca8f5c33b04f947a62f181f0a3cf018404a51e5807607b28f1c57709ed478652a8a570a0a29428bfc12122fe43128c5c293108d454e011816302091b268c58b90895f1224364812a87ab12bc8a9405b80b60f528efc26d014b18fc05251dd86e60e6a2ccc02d087e16628edc5870eb2204a2ccc4750fda1fac80987e10b313cc63518f30a3b30a9416d51d78c1a08328eac50b14a9474e156909ca3a309542de51cf8a7614fc22b44bd897a0f328e6c5a90cbd02960528256a39710d43ac51c9972210fc8df51c786f20e7a8e2cb030a1635728e1c377104547062fe85d10d5a18b28dfc7dd08e946f62e8862ca377118c52d51b986fe0cfa8dbd171228546d63c68fbaa3670cdc0d351b18ae21b82363c6c722b946be2c081bca0df026c611c037022d2e46016906e951312cc1e547579512308c0af8b9081c71d5c07151ad8d1611528d5c53d0b2546a615282dca34f17fc31851a586b606928d1c377036d468605380cca33f1ac4315519d8bfe4502427c2ab02551dde4278f288eaf1ddc3ab519b8a7a163a3eec7ef0fb946664138616a32f167c1e4519580ca20628c9c03d231146462c081be853f0dec14f518f867a0c422ccc599077118be2e886ad0c5d46360308836a31740248bd51898baa0f228c3c43308ad45ee2e0861aa2df181c1f2506f887e41ba888c5db0791436e36585bc9fd314ec29f84529e473afc31940bd817a008a75fc745013d218e4328fd51fcd215e2ad835f034d21462ad81a2909f3cb410c8f22909b41b42b8917c908f182410648458a46149441ec55921e51e062bf8385037900163c08004906f05c4412c37d104715fc0de48218c1e0f9240cc60107c9205e836857122dd055e2a58156901f104c8bd4085842e0212406c35321b5202e1a98fe88faf0eb488841db870e3afa0e1c1c303b507660e181d8876f0e941db43bd874a0ef20ffc1c503fd07e60e281f887af0e9c1eb479f8fae1e7a3cac7d70f291d9640c87648f93206440b478990321e223aec7c90eb91dc63e487708eb7203c3ad47e5901e1f9201ac83d00691fa641e87e88f6b20f43da477d907a1df23e1c84d0f851d6642b87588663215c19847bf90c61efa151c8370545202641b88468fdf21143f7477590a21dd23a9c84f0ea51676412859c900f208c2ce480590421672299c80d0a651f1e40485328f7f20142994765901614ca3acc8070a650cc63e3833085471efc15140358eca00d2002c75900091d5e3ab80048ea71d4c002475b8eb600123aec75d000946162d88660a143156c85050f58a2e43d2883c06f220d445e02e9116a1ab072c86a508b8766422a849c05d2125413e1d6904e9ff30dd47fc5035875a40d2819c3ad2065411e1d69046851b01a41464257839e095a106c1cd041907d60e581f483e7072c0f941ef839607ba0f8c1cb03e10f1e1d683c6879b0eb41e643e5875e0f92245c3b3091507b60e581ec9fb70d547ed43c9875a0f221e2c3ad078941262be904889eb182c27a506586fe4192818c3ad2061460e19e833b0611460623f84f6a2ff039401142818aba054a13dc27b066e0a028bec53908ad45ee01e83af0bbe0f228bcc68b0d6d45de13a833ea2eb053400c80caa2e703d408b430f882e0ebc276830ea2e314d48b7c53908a545b62ed91329fcb0dec7f247b38f921eca8b5c2e7067d4576302915ca2d300f420e910ca2cf18ec7db516586fa06da8b1c53f0a011fd642b87f4a2c33fcc1c443d5874e0f528afc1250a81434e25c90d283f7071414381fa87770e941dd41fd838a07f28aec7170df9456e2ec9014a2b317b41e944d181f6008a1eac4d107a9455e0538540a2ab18ec32f482f8ee220bc30d50498d324122882c06f2209454e25285408897112c2a044f5875e01bc27a83e4906318e440fc6750b3a20c4428881e88b3143c579445588aa14f422c4833908a20ca8a8c0390135453e33a914d8f661f2441d476b8baa1daa8a5c73f229315cc2c9476b89661daa3e2c8630f8a0cc28a3c3790e820e7a8a2c35d05c5450e2b8858ca2831b0c37e45998b320f4a89fc039012d)) (q (ReplayFast.packedGroup 6 0x4ace1b792b2a703158c9c0536b8b9a4daa4efc34f13bd4ed60769314a68b15ac9a2527b8ada49ea803c34d200d4a261ae9288905f088441742a383920a8a9d9c35126854e7e2b6939ea6f30d549bc52178066485a95fc54f257d4ec603090c4a5a70d4c969525586c24952935c55d24d52a260238a88a75f0ddc86641bf8afe06fa0fac5dd03e912f62ef84bca3d301248f45237847248da8c9c41f232520860388820a1ab012486a53ad86e23f3c430856d273e06c4373815909f54d0e2aa9342a75715541c68ff326854ea60d281a7014640929d3c20700be09029d2c14703514e8e42f93a18ed2418a9cfc3710e214a061aa85570f1a3f540cc92811fb54e762a7813306aa06629cdc201218d43ae2b990eaa7330d141c453778aaa4dda0dfc381020606fa9cbc60b09e60f929cac7350aca161a102c2050d0a40129c9c75120394e462b1854b0b0d4e3e0b6916489bf137c0d8538d86760ccc13c4005814200ac002538b8ad6057c0d853898aea4e1e3a28592a70b15fc9c1c0f30379412e2c3904b0e214e062828feca4830dec920537f8b020e14391537d8d0e03529bdc33d066a077413c527386ba49cc16e53798aae066a9bad37508ad4dde059819aa6eb42e40358450a6e70de467d53718c8e1ae2390c3830d121c829b7c1dd048d46461c2919083eb010413981f48ce718e4339512386fa06ea0aac03f033e448c0aa536d8bba09c40f844bd808e12f2890c5d922414dae15f81d8a12b00cc2e781d6939f005c84a402d8ba200b24e3c9c7139e04cc4f149c7827604dc4e3536980824da24f3c5d113cd4da62ee827303e148462e89210a6cf20740eb5365842602029b0d36101754d8e2fa86a307fe08543645361980602c4591535f8ada06ca9aec25b0426300a804c61720122e4298bc55706aa1c1a906cfd107192846038920c804b10342e18221004928263dc87d0827b0e444f74005800a04f2502c3af08a1000e21f800293cf1acc31649df826e4c5a3baca3d13ce02e450840bb93be282405c8a04805b18ec356865e80070fa401684750b321fb4001877501754d6e301862c8463180c118862c8b6316c4332482f80a220ba9acc63b2119020e10b818501054d5e2d48664a6ab1cbc67b47b1a22e0f5e3d887e507ad4d4e8df83b8a6a30ee48428080a69f1f9441c534d8ace0ca29a5c6030419116e1d7845aa6930da41c65347812609029a2c15f035d47be307807123dd4d0e05c819aa683143c520533f87660ebc27c533d8bb6176425f52a18e76152495046418c82150299dc55d0156150299cc54b200d05ae0b2816b00454cde27e850108fe149a99ac47f0a321302999c25305354cc61be857b02da06ea997c5630aca345a996c37d02d206da995c54b264a40442c350278a7e14f427d43298366099e813858684c3099c1948260a65321847e7837125e606cc33480d708b5458e2bb916308b54c9e23f857707b2146487b84f921fb1b9c0ac90fca64b0d44058819aa64715942b38bd69b970fa42008dcaa643080414c531f81de0f8c22a531d8b3e16a498dc6650d6d4c6605780d7022d4c5e2a786d50e1241fc24d5315810e046224dc47d0a0e126a989c57d0e454c4619b930aa61f0d1496a4f279b5a3d0410d8f268dc716c4371530d80d6140221ac531086a126214ec69905330a7419d8298a61703d4345829aa613080418653078e7e4c0634493009f1b199c7c65183a3060a5a982c72921e54c0e2eb81f4a6030e0c3924fc39f861c4297fc7450b294bf63de8288a5f7092c40652f986f20e6297bc48702554b2e9658858a5eb19ac979c3710ada1c4a978c43301594bbe2ee81f0a50304b4940525d86a2497436a879510be4b4a976c5530e0d4bae2ad906ca5d3156c97152e786ae0e72972c35724cd4b8e3a19148a05b035c81652e19e6a3e1c96fc5dd03dd0ace159819ca5bb156c87952598ab24962853c35b214d4b6e1008296a5b30cdc199833504020a5c38b83088f771eec3c9819ca5af1ef414552d58496098a969c6590aa61c22830c55320c14b4634580f508ad4b3e2a78704a59b15bc2c952cb8fee126a957c433255d4b2610490c6a58f1bc437b92c58cba196c2de52c386d61c42960c0f505294afe1a786d50e094af61908398a5771a1c35c52b1818a4ac295cc24d01ea1a641c1829aa56f1ca42ca52b583ba0b6a959c66b0e254ac605f8022a55f03a405652ad83ba08f2955c2a505bd4aa62ca858f0ae61d22953cfdf0e094a963b2885ca5471b9c0ac830ca5430e2c94fcfdf0e0d4a7639f859485870d3c1618704a537156c0d2528f86c24a3a94cc68b052d4a5e1559295890604aa949c20901da0a52948c7950ff54a3e2ad9254a51b17740f9528b86aa155c3238706a513077416e528786b2499a942c47f09f14a0e1f085bca5031b3416f52498b46492293ec55b24f949fe11a925685a70b4c333527d8e8a43ca92dc38124b549ee1b8871124f33f340d95277815e191c13e500782620662161d007058549d61719273867a09e2938c39924df0cec13c526d86f21d0c1cf526b82920692934d031097d499e1ba839ea4cb0dd414d526389461502930c55b2349497e15a8264a4b315bc92c525d8696153405c813b0339496e07890cca4b3145c2c852578076026a92ac0c7034d494e0cc92518f1a1e12927c277249b) (q (ReplayFast.packedGroup 6 0x1be417a82f728da52e47628e89068e17d402c87c5023e1b0415187af106a07fc33882870c7238bc76d8105002e4b1aa5dc6f90e4d52e63e68fd50f963f3c7ed946ca96b52d49ff8d66a96f1a1c39354b59da252ce57f831b188152c68318cc0a95f2e9486d8c4aa95b330486d8bf8a0531a2c81454aba19606f2a4fcb811a8e0d1ca4f54a98dce19a438a483b83ba09ea3afc1d90ebe20eaa53c2552831529629f84f8a85350a427c464588621a34322530f94124c3aa51c3d908495286a2293769ddf078c16d4eed83a60b7234fceed1dde1a7c775549fa2c24ddaa37c68728dd52761a39376a9371d2c77154998e5e3b8aa4bc0430981525629c9374a92352445d254938ea23b8a9e9d3d31ac952465fb93c316294f6e9ed886aa91f0f6422a5243a73e490c0d8548d86d25112a45c1d127ed522634480d4a90f082c802502da5e640b49af5485a0024de2a41cfd50f1a155c9bc8707015e191c8fe50238d32408aa40c33905b549de7ea878d06ba155c94093790e0e0cf493b474d87461d34771547f84a20cfaa3ed3d117c5436e2b690da8133017c04c547b98964f0c5a0546da8da2d02a1ac739286a32faa3cd4451fc146be1c280d7235d51de3669288a8eb03745d28b1517c61964a2c547398964f1c5a050cb81fe432aa38c1dd0c8e1b34939546f8afa1c92a36cb1528be2ddaa35c7cd28d31e349bb8d46901f203c26054678aae1c1aa32c36d0365134608084d0a8c70a9c7f154618aae0d54a2d8198a84f03f4a1344af86be0a9c09f812b05be12bc24186dca8bf03741b693d4a8bb4fcc68d545ba0023f6aa2cc0b1278e515e98794558f721e4230bc8331056185aa0bc1e7213d4fce6b38cf1282e4fcaa29d0b9000e42d2a28cfb708aa03e412b544380da083297ec36720c6092c97e87caa82f0dfc1a48687282e15f439287270e521be4a21543d8a0e3552a0bc58101aa4f9c3948a05282e0dfc152835d1fee0cfc4b68251287a2cdaa27c6dd05bd1c0e1258703278d513609f81450045512e36e82e0a8933f440d65447867a0a5aa22cff3071d510e5fc8d5b15fe0da49c594419fa20e3aa1fc6db166d50f631186b6a877188c59b543986ce0da45d9543782d606eaa1ac0dd17ed0c061bf8300a867105c22954319ac632149e18b80a85f0cf419b91d0a85b0cf419b82dca84f03dc011445b8762116aa12c2a90d9526a616e82df008a07c23c4c7890fa5269e4d389a90b7950763288c70a0470e0c8115419886219129fbc2a700454b5e1ae8fe31fee0aa42de4d378aa6153c69b42c5858a346a381d2d70f150b166b38cf127ee0b143819424a81717a436447038e060d241898687283a502a9eec6cd05c52cde37b93dc8e070c4c38193f5166d1c0e34487030c52506435d47038d120c4c38186b320391c0e1af864706921aec39483270f9a3f5438387030a86153c3669427029206a49b4942b854a0b8a3b3c7670fa550966b38cf127ee0b14a12868706920c4c35c941d8e52507419354298a7e1142a13cd3720c231daa12d4192039508e9e38c84a83b1f343db941ca8430e0c37b86f123a1507e0d29415034d47467fb91d1067d50766608c851a8e092c9df541b808247e2a0cc729282f32149e88d46a82b00fc0675413834e069401f90b4a8233fcc1934b3786920c9c3e6878d166e2dac9e38c70966f3f543c6906126ee2cda4b6c6870afa0dfc9638726858b0b1468d447183ba0902162c2c50cba196c32383130afa1a1c502847108ae115429f83db282250341b2833906921ca438c838d0f9a3f5438187070d9a154c365896d0b7950461ae8ff7258a0aa419f826d195f381c0848e2e88e34ffca0680d70c8e0d241898729195e0d941c687cb0f9a3f3c7ea84710e0d32be343857d195e1c9aa07d06921723fc2657c0d706920c4ca0783270f961f347e78fd50e0e14a42a98caf17c60d9c0d9540f85ea4012a06c687281715f4a04c37f0e494ffe34393fea80f0434703540587064082a01c2a9067d20e63f88838a1b703740d947e5877e1b6c2f2427f84fe0b8a238c5290aa606cc5f142c5858a0d7434e86870d721adc311861d0afa28149ff847106720cec38c827904fa072c16893750a7e10c486d44718afa1c9c17a841187ce3b7476d8ec50c7217d433888390fca1fc484984711daa10f42088ed2a8030cfc7fb82510b794ffe2be838527b21c9a502c3b114094ff60f4827a858b0d741c1824d04f20b147f153fb9fa20e229fcc04307994fde9f98d1aa7eb1ca480e53f38ea24fc69f48ee2a7df02a412b53ed83ce09ea9f5c2c5067d4fa639c8d62a7cf16041c28726a7cb1b5c41f8806a7c7194476d53e1829206a234ac6950b794f7e80e8c94a7bb1bc42de53a98aba4ea29dfc659277d4f6e3b4838ca7b30bdc0dd53d79fb604b436684c4a7ab15ac0d953d3a7862e0a9e8c34920c2203442f832d0ed20e3a9e7c37d067d4f361af82df05ba051497753cb8f724c3a9e4c35f24d54bb632792eca78f155c99253c5a3d207c401d842ca7873f9c2ab900126494f0618d832684ff0cf413f53bf816a098a9dec6591c254eee33e86830b794ee61af81a4a54315dc22b468586ba07a433fc24d04f1166633f86850b7914b61f48598886b14b421a51f186924a82041c04f010508b611691f08d930ffc3644085809e02129dbc5df0789) (ReplayFast.packedGroup 6 0x3f549674c778d9a318c643872f0692418c3e68fd50e0a153c9e48c7698970a949e742a180b2027c660951119660a845e88bfb0e5e51f2150cc4b00b2027c6609511196609741af8353054202d46a342a184960a843cc90db1acd0a863db82a10661312e02c809f0d9a09749e48c4b2a2232cc125951f1a8d32ce6318c87069233e47e894ae9897328c6258cc319660d143978cf90a9e4a9a8d4cfcf2689137e2b5850709bd434601c814e87435154131425d9702155c12e8cc107425464a2c8fbf0dfe3b7a67cc36b0e5e0e3a12ec3a100b20ac412e8ca318c60d54058824b278e0a94868833319f2035c06e882317a133e63c8877d2466043ca2e8cf8a1a30d4416e82df03a604b4868425d99820d5c1d083552a3202c412593c70f221ee412e81d32351516e0a190caa86b0de4a874eed84960972150c2a11dda0972868d51b03292d060c481592a2606da412c05f0129061e03b81868ebf32fca5f947a87432e04a8e86cd00b2041c412875f16823b44a1a8e2f2a2a02c470390d1007e00dc7218d9502fe0e84a2d551598c6320c1a383670e7254aaa3acfdf071d50d606b80dd0f022f44a1a94908ebf54744128cc12a321b3402c947505621d7a67cccf91595530685c800721a11d7e12580b106a21a74385945b278e5174a6087290f161e44360946f0f7a1ee41b2828b0512098c12e86390bea195c013875f0ce151d606b80dd0f0251d45e84825aa3a1b3402c952d2a2a20946b380b106a20ac49e3923386de092c3c587910f7a1df43dc828b0512043c131825d0cde013c10985c9004e076491987a0904b1b34a8e80592a5a545406e952f01ae2092a97cbd117f61cbca2d5515994654543978cc2aa5b318c6258c87068e0d9c397952b871e54a67ef8fdaaa4f10f490b552586ee06f2a91c78f0f0e0622a90c5290e25547e1a992d321b24efaa8ed5190d9a2e0404f872928b535961bc946e96ff21849f9480baa3a5444829880b170651b45bf480b849602c49e3878b0f223f3c3dc90db10163592829d053292154766438ba528da320aa2dd45b278d546ea2a825caa3301646425473843e3d225a0cb41189632fca39855706aa1944a71c79529c5545e05894c0aa2b2d04a2d9472aa270a94a74860d061554461b6836f17f5488e05584312445543e3a0946e84c31e443dc8260aa1b1e2c1b78fcf21b5088e1118d971d8e086c775550b8b023fbaa6ac5fd29a954267f9838ca4a349440c855038aa2540aa83d0b9000e427aa58d4db006e52c2a82c551068e540e0998198a96752cc68d5501a4de0e6aa7fcdc71e9e084c79a54fd8266126aa5ec35d03ce52f2a7dc00f0042053aa7cc57d0e4a1c8c3468b36a1f71b9c0ac90faa9ef02cc0cb54f586aa4ddaa79c68b0531539ea73879aa9e30d547f054cd87b6115202cc0591a360dcca6654ef847e1acc04f5419a58a50642de54ed8e8e027aa75c729013d137e23e84dea1f30dc42b690f925e53f361b88fcca9070d54a4154e9854a0c1aa73c787031d533602c94cd1a351ebe1aa87aea9cb39a40b98eaca9c7217c38454cd863a5332a70c1bb00ce06f2a6fc35d028a03240d054dd9d8a38bc1438edca9b700dc04a54d98f3206c2a6bd0770c5a53562ff8726a9a741a485c827ca9a30f642bb8450a99f0cf413b54cd80b20d741cc8d1aa99700dc04b54c98dba0b8aa14c577285118363068069041951b61b6872b28d9531e02f8095298b002408254c389161502a60d3790726043aa5fccbf0e56330a75bd4bf043a085c75b54bf9b2608446c842238446086410b8d9e84473b341118d9289771b742de84bb1fdd33e603c8cf8a4ef0d5493b54bd806e09daa5cc6e70e293f361268295200a035c3348fcd26bd52d60f49272a9630044066549980720b82a36c66b21b63f367e692f280b30e1c02c47558dce19a43874059869201643aa836b0e5e0e3c3e68fd51ac64bb46a353f38ad24aca814c24d20513f8e1c08fe28d0b197434240599fca0162814c38120514f8606482769fdb141c7f64d378d0e1aea4d5c18f044b05640dd40598eaa1cbc69b87550e5e08941a489ab00b134de42f8769296126ae18f835d03ba0a9416d814925121b3469b87048eab0ac49f9805915fe4f242938d3113563b5a112c7550e5e1c2c62081070e96089404e8aff27bb01dc6e351999a6226ae2898d54844b33041a4836b0e5e0e3c3e58fcf0d3a436c1128bf88f6b15749f0422595fe0f9c998807706920dac397838f0f9652cc3e887b50efa1f347ea8861135626bc6ad85690e221c4c2f886e90cda0894143810f044e351a3aac10705624fcc04e8c4115fe01dc69887551ace30962bb837f0df252da3aac5251ab614346ce42278aa611043834225844e08942e1875523312b667f484f8906b01dc03c8c248f5f3f847ed87a5825a4f7202cc05929320164385874a80b301646b38729281a4fa2360c07700f62b62151c7a50dad01667f28058823f0cf41714059a926041ca5887cb0f7a0164771874b023e15f4343831f054510461a4870485470a941bf92890e4e1b3437c94b8823f07741ae831f070a16040de80d70376019c34e8cc1054a0d9c19f82db04920a2434381f7047a08fc01c86b30822025a02cd4b10f963f3c34e810706ba0ac4a5994b528723b441528d6706fe15f43438ff7067e3b743938249049e)))) (q (q (ReplayFast.packedGroup 6 0x563e13b863b0bba197aac6c01b002a0412ac5d5851a3556269f493d91de5561e1bc9182ab0b1d341248b8106f20d648a3839f0e52358ca348d46ab07191c13d5581a6fa33baaa8c34d0262554480355598afa16f459b86930e4d51a61aa9558a61300fc0a6474d9ace3104124874d28d24c24a2c8fcd17f155fe15683089f9b08041bd8fcca2fb14d48be557d840255ee1bd9004aa5b0daca96557989121b2aabbc2af067d55d600c800b019955ce00c80ccaadb077c12054698e9a0924a348b8106b255b493355719f9e2184816556d8e520d641ba956317f10b0e36a854f026e0b0aa34c2490e9a09340819240a57b0dcc95e474da612359c660874d17020d34a888bf921b651a43cc5309a6121d2cab654a1868e5282ab7c3d9085555b698494591dc52dc609b8b70a9770d3c9765455aaba400495f5447862e542480354318396073411f5309a6123102a11c151026639129ccc03701994d0e2cf869aa61309241bb922186b24af28d7c37723070d641cf514d8df24122829c15f0315346631486bc997f04c47214c8786ea4af25fbc37f297520361b9832107350a2e8d7828a90174b54a2a93428e9b0164678429f84020a7a147c20124820a6419e828e8ce70dc42b6837504020c84339874d0f3a1ca4434839b066a0cdc18494a9052d1d7e1bf880c849309245c0474d86f6080419086730f3a21a49cf92f30dce19a48c1467386420dc42b692170362035c0ac880b24810e8e0d7815926124e6c38b944684933214620939907461d7c3a6869d06aa4f1c3c687cd19f21e443dc80b106fe2fdc141868904023b7414b8ec5049217d41318673229a07e25fbc37f0e9a4f1c3c687cd287220349e7475f870e48823a6c387278e1e343e68bf706d236449e743a398820e8c3a6875f1a352036394946e90170cf49cd475f86421d0404f474da78e1e443dc80b106aa1d7c68c874d0ca24b549c98cbe8ebf0c84a18809e87474f1c3c58fcf273231041d1875f17a2347490b80d701ba328c34593208ebf31049cc93c70f160dcc190875f02721ca46b3956517f11d7e9e38cc12a2220321d1c80b20a61d7c1d18321190d0e8e1d1874c990f53ac1bd9565190d4a0e941878ea73355b45c0805919e24e649f4cd1b062e2bfa9cccc8524424f1c3c687cd1a364e64193836727d23302910c3551ace346ca1187cd19f145d601f9174857b0d5415e4cbf99461ce465f429185224882ab6cc411702321409c8729278e1e5442f90611a8d55ae19b8398a86350c43a341398642027a097c12f02721d72386c6690dce1c32a18c7290e8250c2ab4c2772acf177401d81f2aacb3f3c430825d067a40b2ab1c24d1ffe21943cc902c901b1e2c7e7880caac3174c31685ab0dbd557e2eb827a857b1e347ea8fe1057a3f6aaaec34d0aa204ec0cc54238f1a508a7ffc3550aae1e347ea8ffea05b0dc4816555b80720532aacd4f520024bb2aabc59f0dbd3ffe9bc8fff0e0d0ade15b80af0c8e1f14124827c84c302c413093c6aaab1e340cc5553809247b2aa8c78f0f860b02aa7c03900260532aa6c3750735552e42e8793200d552600580130129538e2ab835529c64de2aa3c01b001a0332aa2c3b3075a12faaa1c041007e0b6aaa0c10b1b29097e1a2825e8d2b1a3c34a553f8c52091aa9ec34504c554ee3558dbeaa73001c0a754ab85be011416e5491807208f2a2ec4810a814d7e0088007019d48ce2b683710361485e1b8935e84ab18741ed842680b3016480f8254858b1b74919425584aa3f1c02c939305891d3663193c31a310b167e3874d04ab3f1c158810704aa0c7c16294908d830f9c90b42559f8e01641bd82a505625244385868928ba1b04100939b06120a5ca8f951d0df20cdc12a8171218a00842f08b368d83041c04e94b30d8152467e394aaa333466457f4bf797a22fdc39c94908d831b046cb55378b5618b2a9ac74b1de554ce1ab9096aa63198c78e4d458cb23512a97c5d70ba60b829e9c3d915b1321e9e98c8695b315dc56c53e9a7d2346aa79c10329e5522633480d705314fa6394948927d154b69ed8712936724f439789b2851f1c5c147552b84a64bc2a8fc1cf039a0a5aa8ec2092592019c14c54af89a252baa8dc431216d385e7b08f2904b6385a918c35f0f6a05249185519a5e649e61b8856d24f1436616d85e103e11a5e86c8264851f0a3c18446918d221a5c2de55158cd24bcaa89c16902c6008aa5fc33d053552be14c93330412008aa56c03f00820b8202cc059020e0c7418f82b129560b1638582c49b273b8c6c8d3e91a3520d66cf8d93042a3642162c8351b2a0b1404e4835820e0b14360c6c1106a2a2a910c0a9244152aea2c949aa8fb165c03094daa61f4c3c9e7547b8c521aeaa2ccd670e5e346a777c35f028a3bba9f8c57f1fde52aa9e7c345071d4a9e3cd92838f0e062a24dc6cd025a126a921c45708aa10c494152318bc248c416d480da95a359a12ec56d06e2490a02cc25d0e5201646428cc1049620346a352439f9e2184921425da54e09749f845e185b6178416f425da81a0972967c6631db531de373850085430df4184425d854231dc12e857f24660d7c4d882a506fa0b7c0de8ff7027e432a953c09f1a3548ce1af814505c201040d04cb38866033a63bcd671982097402c809f18ee4f2436683531a361cbc67c87cd1aaa) (q (ReplayFast.packedGroup 6 0x4784af1c6b70846176c33251e18c52188c59b8ec51dae381c76881cb23c211949b082111d7157860598b30abbf40c416884c4ab773fdc9fbd3f7067d2eb65cf95bb175957767ef8326abb747841ec9341a68229428f0c58323c157661b495d0abaf16ac2cf86dca8eb0d24a3a8410abab2a0c2888becaba73f3c3e595d186920e32ae7cfd520c1573670c825b1e55287e21f8a1eab9734342878cfaab9341845d455bb93f24bec5e551d186ce0d1412591d1279d4ffe56785111a1949ae1b6934ca3a31f143e542c58a0a34320f5c35f24d60b148e8857d0d0e116c1bf81eb06be3fdc9ff813f00461a1c61285830a4211541ee95c6a7ff47442be868708b60dfc39386f70de20d7c7fb82a5067e247418f82f505324ffca3f92c5166e07a4a28c2e30ba61ada8e8c43323a14ffe12b85a127fd0b161af837f054a0cfc05486870afa1c9c0f586f70de23fdc61282c528a204fca4a95bb1fca51fcae480c7023557262c185211906197435b86232b8f532476b54958d0e15f402f8a05004551461af837f054a0cfc05486870afa1c9c3788ff7123a514417b8fe52b8e0684a4a93b8ab8f1a1c2be80c701de2814adfc1a9004614dc09555bb83d61a1c2be837f0e4e1bc41af8ff7054a0cfca28813f2b762814a5755bb8d0e15f41bf87270de20d7c152833f1fee07aca28813f0152095c2d9802300d63edaa64c4af126d5146152835f123a0bdc18f93ff0b4a16849f794af025614dc9dc53ff83e253220f5c14503d6474429c93b8a3a31a1c2be845683d7003c343857d06fe1c9c37b86f106be3fdc0f592c503ce032413d41eb86be05140f5910b034107ae1af86870afa0dfc39382a5028a1bc400786f7058a4ffc8e881eb05c6456c2e991788eaf3a4477b8f0b20e63c041f68756a7ff001c00481050186046a194c56706d20ca249bcaf90a122b7248ec2df0d86513a153c2a725290b1648e82c506be0e147fb868727ce15f415286f10dee24dc19f947f01fe51449ff944f027e281484d544f8bc2513aa28c35f02921ed42ae82691fde0b8c36d85bc923b537c16244af8a1614446a842c5a03e0b141af83851fee1a1c9f3857d0e520a9419f891d126e4f6425749378d0e15f422d95ba895f03e49f785b30b42432ca8984ae923b0d7c1c282a5067e1a1c9f386f70de215f461286e72b5200240038145126e095c189831f05ee16848c880d72b8a24741a48a2306ce0e343e68fd52b7d24761af891d0f6a02bc19387d10efa043c2328077185924762c185210dba0b8c19391e927be1f2c3fe9451084a0f3c2328d411a76141c23e891ca8a30f94a2855c593b22ba4ae1d3d1153d57063149046ab7f292c8308a18ab7b11ac2328d26ab7746448c39512926f0d7c0a28eef0bc20b7c91886dc923b158c26d49078a16345243ccca725f63412162c35f070a3fdc34393e72b521d042be87290f02407c0dd94e101f221e48a982a50de20bdc0a285e1058a556243cc91d120e24dc97d8878ab732a4c55189d125f62b12162d3c90b6616841629152ab6f21847e7902d849a0dec81655b58aba4952ad9d3b31fe64f3aad7c37d27092fee1b5836917f556a60798780901702e4329880a84c333c41308379203656a2ad5c36d271556a6130901d2b564e0c8328bf92b520db466055a9970256bc57f4261a5c20982ac1c27d008a4a32970c35b1fc109861308cf0a0af075479a42619ac604e47f083591702415c1304fe186e60e7a130cfe104c21d349704fe1869a301454581312b523f82860d0770bfa4302a33c3550f1a3f549bc9467015e560aad8c15f254e4e2aad7c557200e1e2c7e7938b1ab556b69598ffb25d94e0e2bf8377270556ae1248a56ab5340047f355a784024b02acacffb0e0d539e2ab954b1fcd09861308cf0a38f438c92281a09b27057ca7342499b2609241ad91c72b29569614682faab4715740d34c83ab1a320c2de54c580be531404b55a19fee432a9f0c1df27c1567e2ae84c08493364c12495872b294f7e01d8094a0f70064009810499df3fbc83d4c83939e00740824c57889a108a130c1d519090926aca805904c2092462b8b4f06a619449e380b10f221ee496a93de84933214124826180b233bc6418d63049309241308b8090ab3f7c42a42258afe0892a1bc57b286d09860ea865104c1558e1ac83752ac5409e81392a0ab3b0c5468d559b84363d3aaccc3251ecd4e962ae836101924e926aac6d51aa9565e1bb8596a1b70dbc86d4b7182622dc2acad0571dc555961bd95649cab04cc72a559383aa3ae2ac5c2871e9d56261a48706ab0b010c85a5581a6be532aa35c60b20f550761a78708a7d3002400c8152a1f70dec10083710ada4e6c87d83089a8b0d6c406474d8e9a193ca0e474d9a8a320a124c24918810ade18b9411200d09263a682b70492325634c957c856f2e0464a82b706824fa4394958b287251aa9f4c74d2b0a0adc19993e8a93f04a42a053e9a8de364a64ac2b70682561402c95810e524fa464a8ccf20c61f343c6937719b94fa6ac293e91982346c1b3949eab031d34ac280592b12333c77187392b01562615b874d2b0a4df419985810e463644ac442b79702016415b8cf0a8d751ac1c742b7998209243a695852b160adc394940d1b210ade1b38347071e1f347ea878d0f964de47f08fdb056e519aac8c68727cd) (ReplayFast.packedGroup 6 0x24c08c451f8c2e01fc0f5868708aa15f450284570866046420c86b7011e045c279c0d305ab0d74849407f8d0e15f461095db0b06147c38c95db0c2e01fc10780e901de07ac2be8687140a1a7416a86b3206a57c47db8f2524ea044461295f32b8e1b2216ac5830abe041c343857d0d3a1adcae08625202a0b540888239046608ec04684f30a5a0b8422894c920ce529216ac6870d6e03bc07a8625202a187c2be8687140a0a9418f95f10de24a242288fb72bce488c59b82d52bef073411e55db8c2e01fc3438583012618a435b95f72bb557ee069811aabef443c08d934f084d576e314842d244a49d618f8246a2b715f48eb8c209e4b072c2ee93f70cc91d5e1ae9274814b0034069407f8c2e029408886870afa01fc7928ecb1f6e1adc81a80ef01ea1a743ab833306ba1c9c33291d70bba57aa3abc6170d0e15f403f8f251d96114435b80f5140a0a941bf90932445029679285830a3e185c343807f0d6e046c9b4857d03d63c94765903501d203bc07a80f3014a0ccc1ae872701a6475c8ad94ad20e6309417b8c270ead029630b868700fe1adc08d80f52bb602946d855db8d0e01fc35b857d140a424aae3cf0b0bda3c02aa3cfd52b114fe637786f525894fde1ae826b03ce4fda849c37f1fee25b2792c6170d0e01fc35b9093011e4fe481985831e4a108a9fcc3d9082e57cc76b50938c2e01fc34386b702364d3c213909308594d3e2ed93f8a127160c8874c2186fe1c9a03fc61701de03d42be8687020e1c2c34e86b300fe411c76584510a7e551c6108111212616ac2cf94d50dba454419c833305c5424e2c1820d269e149c2964c218afa1a1c8238ecb08a214fcaa395c70c06424c61055c78d0e15f407790471d96114429f954701ea160c10685271843308476b55478bae18c42ff85830a4e13dcae3534f9daa0fc46fa4ecb81de57c2610cedb1d8a3ae47698d9507fa10f41098c2080ff185c07780f50d0e07ac3a087290d3a1874311820d00fe3b2c849c5831e4b30942904ecb8afa114429f8fb701e6035c5028ed71e4a023c8c995d527fe3b2c2b38369069216f40d9801f1f9e053c3e595e706260e32792c11b27f210926facedb1dba3b5476286390bea37d48494ecb820e109479281112be614b677b8ecb1e02383c02e852c9e4b1bbc87b47a386fe1bc4abf407f8c2e03d4077861d041a0f9c35980e90b0607ac2af857d0d0e281408382b1224e0f6420a841902363c9476d8ed71d8a3b4c6ca8eb9095e171c019804f00fe084c3d14f258c46187434381cb0082008c22591f9091209a4a0c4df5a69e19c24f9d0e113ea27ec4ee89f306ce56ca6b8cd710212042c6b54d719bea04346b846179e4a07ac34386170afa2814aa386b72bb657f434386b706ba15f45028277039e25b2aedc68708aa160c0688caf2bb657daafccc25104157de8878ed6aa8f57dc79281eb0d0e185c2c1857d08ae10c422a8a050d66180431486250a3e57ec1ae883b26f6428c13c9547007e57e2afdc0d1195e576c76b451f984a147aafbcf2503d61a1c30b857d08aa2814afb8a1127d657ecaff811f86ba1acc300811f0c6157ee34381eb0c2e15f422a8f252bee4fac508845708622814a6695fb2bff1adc8398a0b195e57f6aa3896caa83550471755fb86ba1acc31190a304f609e4006803f067a57e619d85bd05c61b0c39355f78d0e11541c190490532082414d82f52be250b48ad943aa7d703446578a11143e53748939073140d3c960f586870c2e160c2be84570862115479281dd03ca03443328caf0d6e576c31485271dad3c960e586870afa185c22b843108aa2814792904905320824af88b370bba50ea792c57d0d0e185c91281eb08ae10cc22a8a11143e079c0668caf2bb61a1c0f5857d08aa284450f81e91e4a1adc0e58a0512d946e62b3826703613c963008631082a3b5a50fc0d1195e381ca6e8a1f1da52c465d48f25016a02c45884f5586d23f4a79dcb370e4d3c964fd80b913b90b2616493ea9b630a948dc4dab9e7636ac10a82211b6136ae6d5821b1e493cee79d8de504263d52613ca8f0a2a309a13fc35d0086011c13f55f5870a3fdc15293d90dee1f5c16e55f3895e2be42828af28d933c2c77b86c91c1d320e03587190c16320c37783e4abe31a1c2be8c2506fe0f9437b8726abdf0cf419b82e2abdb07c4af55407a80e3652af5cec51da641cc7038ed90bde1b22162c2c51a2947861ae86870e321bd43778ff7258a320c8f081e92a0e09eaaf4c3e50b56122a279c06b0c1613cc1f24c838b7a547c641411f8ba6428c13d8279007e047aaf3c5bd0dba072c17044f389e6112aaf2c5110a2a34aa8f0c24d0d0a547ca0c4617984a185c8f0545180ce01a4a7451e18b06147cae3461783d64784343857d06fe1c9c37b86f1184a160c2af870b28a250ec359915b05060f9c34e859b9dbe3b7476c859b0b7e17a430b543b8d0e0dfca8f857d0e4e281435b94a728755146343857d20f6122c2a0844b0862435c641805f0c461adc2ed8426a3c31a1c2be837f0e4e1bdc37882a5140a07ac8f080d1213e551c1ae947f007e079c9629451166d4786343857d06fe1c9c37b86f1054a28148f0835d28fe3fdc9628b372abe1ada8f0c6870afa0dfc39386f1184a160c0f5855f140a06ec18282f702c614842458541089610c4ae385830a42))) (q (ReplayFast.packedGroup 6 0x2e2c5c7930f171902960f5802504ce046c34380e90afa281420a861d0c463edc152837f0e4e1bc459b94010149099e343857d04ce114403f853f0a723edc23a8a0505ad099e1338ecb0049086676c8ec504323b42338c5a70b6a199225bc59f26ad11d61338687004a03a4077857d140a01fc0f586b308ea114429f85391842183431894d506660cec13c84b70236034c0a59496896f464c8a884c088eb180489386310b4e1b6c262814b2789099e343857d140a11d47db82670d6e0b54af142678d0e00941f380f51bea041c385869d0d6612dc8c98266896f187403f8687004a15f423a845118421acc29c853f1f6e03a40778a0503d610941e0811b01a60d7425b82790676073c84d872702861f5c26144b78a7214fc0e5903704d250640a18f0e88eb1a1c01280f51bea03a4077857d140a01fc34e84750222023c20c84130d6e0b54af685a70db64f62253c1cb0ce21b649624475888e009407480ef0afa1a1c502807f03d611d421683c1096e434c253811b26d2034c1ae871984da0b8c19c95ba8ce3072c9fb92c506721c6484e44b78d0e1ada253c4b7094e112a23ac69d0e161a1c012810701ea37d41f386b3224e099e76e8edb1d8a3b4c31c85f5087a19c441c8474835f159c13381ae8c230da41c7460da06251422cdc2cf2bbd0b6620b809c8133203c26140258132009408fc583010500960f580250132047c343845500fe103c1ee86870afa115c219843108aa116c35b82d9039a28441c1904905360a9459b8f2505ea0cdc256c6db05b90b6634386b70afa116c14c82d5143d047e34384550c02105431895f90bae0a6408f93ea813300940f5807f01321a1c2be8457086214e429f845b05af1adc99e82d50cc90266343857d08ae14e429f84550d6618048938c21098212fc318814b05b20b5c1ee90a30c1a4faa041cc250a490096256808300fe1a1c2be8a05004a017ca5280990706412407d951f28fa0c3c7db8f250b360bd4a1f82e08b37401414b8665067a0cdca2d409980be498c86b8417013100962be8687140a12b40f5858300fe184414183832092547c4e786b7004a30942cd8fb7166e176c21385248b371a1c2be870b0d3a111cafc83b707ce166a012c0fb0202281480282970c7e3c940688024939f1a1c08090490afa1acc82184510a7e14e41c1857d29aa1a1ca8f8a05287618c488485d5098e052c0a194ae8c2315f43438a05095a07ac041858300fe498c6fa8c830d6e3cec7db90d72a0e456c01286870afa17740f891e10e4e184419c89cf23f31b6484e51e1a3c214928adc6870afa3edc35b8a05084e0b5498d4f3b8d0e320c6fa808324c615f4223806b26ea041405486870d6e00949b68db099071a1c6fa84ad010607ac3598c829beb01a48ad4c83a4c656342be8687140a320c7db95071bea175c8fc835d04fa0cec79d4c8380d61054af84937926e142c28a8d2c895b01fc256810126ba529482480830d0e51f43598c8305ea0c1486e93df1da22a3c76c821f1d71320e1c190490afa401414b833d066e18fc9b0857d140a320ca2d8664a94b052c04a547d8d0e0e0ca8f8101209215f450286b7294e51f417a943b166e4544a97547d870615f434386b729aa04048028297246e0cf419b943b0c624544a2dc6db05c5514626082d9097d4f6626293c58286008a9aec07f095a040430680fb20920e0c2be8687140a1adca8f935d060a0a949e284511f6e14fc29c933d166d4f162be8687140a111cafc842d0782434c94a8022a6bb1a1c03f84ad0202183435b83830afa401414b863f26ba4d86228853f0a724cf4332535d80fe12b4080860d0d0e1adc1c19005052e18fcaf89093885a0efe1df8664990717749e28c828c1b1acc34383830afa53543068451184250ec3184c218a7214fc36d85d5097d1836a1d95f0895b020c93188250d0e15f4610860d0d0e12b404181eb2a0e424c012ceb91db23b1476e8e07004a3652849c6870d6e498c2be8a050bba4db484981f0895b020c343857d095a498c02f80990832435a256c6870afa12b461052638012001c08244ad8d66020c03f81eb0e321834a838df520f6563434384ad24c547568ea89d8a4c73094a28817129d137d613d8eb91d8a3b6c7038d9508824d72256c57d140a175c16782d1166e13148938fb6876f12b49314083870a15f40de868700fe020c6fa93e7070a15f41db8fb726c240c498d835d2be94d860dd8451140a160c9b084f10a494d8629c853f098212fc0a5814305ae568298dd31b210b176c35b43b78d0e15f49f38385076d009602780249beb15f450293e7070a535431885a70db617541db84510a7e14e4263814b28b50ede27a81ba81071a1c07f810322b60e1403f869d01060edc04a83c127be51f4af543b781061a1c07f810322b610641db4083810607ac34393e701fe040c8ad857d070a4f642be8687140a1adc16a80d10446365476c8ec51dba381c9b0804f004a10fc75c91e91da5020e03f868701fe040c8ad86b301060ede34e868707ce1acc3858df481070f9c34393e7091a449c20a83850afa4f6476d8d951dae3b147698ed10b8e00a421e83b7210a020aa00c35d28013c3e36c84c28d933c2c36485e91e1d3ade75b8ed08c2f0ccc393451f9a0a319c9d98b5e80ff1a1c28f807f08aa185c03295f08c2f01fc08c8616a447) (q (ReplayFast.packedGroup 6 0x54021dec6790fbe0ef29b6c377286d3f5e2ac85171fad4476a78911d03614dae803911d27154d861a48651253e4f3a965d2bf0daa4b2a9aec069269506d61b881b4984f309c22a535786de07aa9a9c55529ed4cf6017936a8463174c1185339869a4ce2994c0fb2a554c6e1579578a61f15b4994517f80ce45fa8a9c06722a542761a3909ca5af174ca5a504d8aca41342c34ca189de32828f0d1e101a5374e6e983ff1bc949d654f850b18fd47e61a98704a3c300640a751d58866034a8e8c351033546a68308b30a2b7004400380d2a1472ea49d98b18a13b54240cd50939b723d1410b8f58a0eb15942b3856317e941be2ef83cca09715942b38a02a06f0da49c54fcba5024de419e8fca9f430da483a4f3ba0c2283a792c82108a93c3e06e94649d971ac422a4cf98aee13e225ec4bd2859328603783e499072c1c28a8d34984f4a841f24c2186e60e6213fc27f078d166e2de8251283114b62968dd30b363792605cc21098d2eb62cf83e4971f0ce419982dc971b41741934a438032002c0674a1f824a053a2d8c1cb0b6127ce1ae8279282e09f23dac35f0f6927a650f8a408f47152c2a389e88437365476c821b1d890aa615491f88e330d449d546dba89a069236cd5bd17191b261a3819a8a5b14b47d283ef1f5516c60e782788b370fb46ee452d87f6101c7d044ff869233e2279ca4d08ba290a25dd4ad2169116e1af944d291656fa1e5d3b30f2a217c83043bf8a8e151452243b7a0620f1482785df05c10b9681a86b685af176427f866485ab174c2eb82dc854f17541e5428d86d651d213fc04904fd07ae2b2904a823f168c2d84099804a160c3a54083887a171c9a9407f86be522c16f82dd03965132025c0250b063f1c3a540258d0e009408f804b08aa046404380932be1012e343811f08aa15f4343807f004a047c02581eb0106160c0328097001a052c01e845b08ae14fc29c8099098e149436d86d92485020e107869d0c52024422b84550866104c20b83d9019a32bc8ea86c88097160c0f5807f023e009402580830f45050e1b691b880971a1c22a83dd0c5215f422b8433086214e429f845b0d6e0b5406890930096103c16b404b8782012a08fc58303d601fc012811f0286020c2be8687140a03a407780930c521adc08d828d084e0efc25884b307820d740ee8718851b15f422383b709e60c7c17241438afa1a1c08f8a0501d203bc012820f00fe07ac34e828d0286044404682a706ba077441d82770d66444419d81cf0d921c9c9fc8936854f07ac08f802501de03a40a1808d022201fc146857d0d0e281408382a708a23edc29f853909761adc88882d689771a7411991930b3614b2153c1eb023e009407780e900fe0a34af8414383d601fc012828d0afa1a1c50282a702360314af884510a7e14e44f986b7097644440e684c102864ac24f9c1dd06ba1acc31282790792426c0a184c0854f07ac03f8025051a1a1c2be811b01a6052c02184c50db61b64605800d0afa1a1c50286b70c3e2e3c2de428d8afa1a1c50280930c5210b435b83c105aa57ea08fc2a7023e0a3241cc24d04ed129e0e595f6854f0a34012807f03d61d04343857d0e5218a450286b7094e0a9c02f8091083a105c2288fb721ae14fc29c84330706547c268946305ad0a9e34386290d6e15f450282a703ba196c32e824100d2503c1c1820525ad0a9e2be8a050a32140c06b80d10ce220e482483bf054e0bdc1008244877f3edc1df8426854f111c20783d500960a9c268483981a2152441c8bad0692381c6ca810d13e5129e34380250c521adc2be8a05070a4f9c07c80ff03760c14253809105aa19c4a8944a7a4ea09142538f24984340c417049dd943227749d989fa897712ec1204c0b8cca2e3eaf88fb6971b290422e8a4a943f14544ec404b8296078c025428d851a1e8e76b859b984a24da25dc59b04890a360f5807f004a1a1c31486b709761e8c1468091210e287a146c1dd085a09041e0828d143f427c7f847a38d0e07ac03f80250c521adc25d857d140a083c34e80d10ce212dc50f805f01222e3426881430f463edcaf147a38706104c10084c5052e0c7c3d186db285d2e3686b84131db2381c76e940b1da5287e343807f004a18a435b8741097615f4849842d085610c431f90d307b2287c1c192da943f10ac035872920f605c418f90dd2b8a56e225dc57d140a0e149f3810301f203fc0dd83050976077417b823e89770c141c28671097602448a944bba12649d412284a78c7e0b22052d54301a500963438025014a115425384bb0c1b0464032906e8977105c08c44a78d0e15f405284570a7214fc22a807f094e57e430684bb20e6309c76b44bb8c02308431844a780fe009405286870afa115c21984310a7214fc22a8a05299a0f741ec89cf0d6e4cf4332922b094e04642098099097e41cc36c89010975273e8ca81189073159c9a6832906da161c6508aa323522042407cb9f27662c3a23acba30cb22f82133c2a506fe0c1a052c0a5023e099a052c267004a03a4077857d0d0e281403f80a5011e107420b842108a23edc35b853f0a720b5416bc6710cca008c36d8143098d029601280f30e82099c281868701ea37d406b87290236029435b936920e6152432380af0afa1a1c50282d505ae0cac23a832906da302a23acb8b171e47445c642d7a69a) (ReplayFast.packedGroup 6 0x233c9a2854d1d1a15ac23e91cb0f31055e438887f0b7622244dd81570d523b6a444c5ad0b4a22244ac862b1341222647a94850042005c28e851b29f622b44c48171133204cca1b487190fe5214007801d2a160e149c28559019a21c4a7d8889111e119c4bd488992e626244568889016604cc6fb487190e223124ddc5b30b4a197a4dac369279d269639b89ba92ff1ca4afc495386ce0e3a471c35924d921fe43f89bb2b76269246dd407111d21fe4d88549136a16b42d9869b12fe16ec2818669075e0ec443f80f508a615843a388e306ea406cb0688db06e24132471c9b10a9252542c3881110c2254c82692f311c558360ab88baa6a704cc9a948e386d6238a4dfc74724cd202e1a8880a91b7055c46d497f875e0ec42bf810308a5254e4df846312fd16ee46889b112a616ec43fc87f111211944b9495391a226c4abc8952aa8b1574aa2560b86b60e62b04c369068e0e3a720c17f1c81581e078878090ff118c43f56058692417ab01d0371fa24d22b00c34727f1250639b873b128157c62a4834921c128fe1b095f0947b28fc2318a3cabff540c0999250abfb1cec20855eb870657aa82ed05d071957ee012946eabf3055c46c55f786da4daa0c5c1310315529e1d783b10afa529aafacfcf1e1d5206a40839aabe3031c7fa55ed876a391a247c48f1c9516de2d285b70dbd57ae344829aab3f0c8c04f43b3875a0eccacf51dd863a477216fc35705bd579e1f78d9eabc71d3c124537ba6f64a22aefcff303310b7e152831d05bd576e152831d06e60c1a4a9c95308c6256243fc46f10fd571e44c88cf02be22eaae2c1590dce13f2ae0c8131faa4afaadcc565282d34e639789c491a32344adc8d390b2956fe11c81f290e3234c233887091a341b42ad85950e522342a42c55b290924664bf9061123156ee39589c4ab7355e41d783ad08462582ad0c56f09f142061ba9080ab1b08ec3185579aaf20ff41d783ad2af20fc477a5579875a55e4ac6428f86fe0a3aac6c3af1e0155e61f48f68aa730d648a35495a92a250439a89bea92b1cf4a4a54ad8af215024dac5b30b5a16942db94ad134e1cac4da54ad8e5a1cdc4df54958e62253aa1bc15f1c794ad603b888e8b7716942d683af075a16ea468c157134a234495a88d2a67f0e040de52b588c623124d2c15707620ecc46c855b134934e63588a058ae228124d2c5710a81055e0ab83af134a0fa476a49a5875a3b4a4d0c3af075a268477a83f31df126861f483ff1e05260ea5694f0925f0a941ae92b48663071c0e4833092530d5c152831d250116ee21289a50845055e4b085bb02ae24a4497898291ff0ebc1d8857f11fd260e4d8851d132124be0ab8929125e140c1aa8557134211f445a9503026625a63c787f7093124be28d89b09253055c281855712f6540440985870aca225247fc0f308a5225638689c491070d5c1cf45bba96a25ea0abc1570b2a0ebc1d684231106055c314869d112a1f341aa873f0e8a16ea442c36b071916ee2dd85b30b4a16dc4e29437116a25241b5831b0719055e0ab89b09107055c1d683af084610940c985ad0b4a008400785b70c5a08ec04982391106221402c88ff0dbe0534a2a84c51305220e0c985b30b4a008400785b7003a34e40a786dd05c2197c066888312d251544944883a96a220a47fc88500b224ba441c3ad110623be2208efa91070eb470541579106055c4098895aa0225ea441c3ad075e10942b085670aca220c44a88ef0b760ebc010800f07620074a4a845291df4cfc0b688fe912b15841d788830aca0eb421184250b5a16944778895134b024c316489587660ebc27b86f9112923be23789ba910715942b185670ac20ebc1d888ef134a1144229868701e62664237888282af055c2ab85872a57268428588b48e1b0ebc1d8897b08c615f4a5389ba82af055c386550186aa53de3c68fd527af089c9bc470d92f6118c1d894d1138a1a1c4dd4157875a055c4c8870d0f1a3f549eb94f082af1c341aa878d1faa055a386c86507620ecc87b870d29a153261b78712a96b10fc21e916aa95b400498b54a78d0e114269cc3ad0766156469c84c1294b1b34a4bc12d28c134e61d683b31a7152162b98feea2d7521498b4c1185da45aa592c63b0c7e0a6a58fc13702622c92543cc11163e04cc543547d80c645422e1c5c30c3551ae1ad9266a8cb0d4c32885490e0d518e1ad93a8a8b7516c78583f31e01123ea318e47091e394aa31c49309223bf27adc21f1eb5516e20483f11e0551462ac858ea87f3b6410f8ed08fb70fa43ed9526a68718ec9a1865ea87731046b186151a610eee01983ba8eff0d543bf9316a2b311946a4500980ca105c04d45ed8c9e194463945c18bda1704804405780ae4562a1bcc430c3a24142de5215aa92054a022c045242950be3c3818c9f870ebca3546198e5e3f0a2dfc5bf0c3150663ca94f48bbf177c7eb54178e6a4b0a524c6510cb22922a07c35b0341502e2fe860904814fe609992832a05055e0ab8fdaa7ef15d41bb81baa7d708447a753d980be025a9b2c02726c942462fd9090838700cc0e14fc386d615a47e184fe9a73156425f4d2586b6568a63ccc790cb234e229dc53b0b1928fe6928a3f08ba2922692c46b08ca349210ec21d1e5d28f6234846f14793cfe031820c9e7b3cf437f8f3ea78b004ca9c53ab86b2))))) (q (q (q (ReplayFast.packedGroup 6 0x584615c9610ac3316d42d383612c2f197c2d848fd86d20dac47e561580ee3612b09c36b0e5e3f7e95f8fdf11f5584615d9460917b04cc09b88bca54f15ac0af92a6a88f0d34a23560f8b5e07342dc81d1060e0c341bf86fca8b7516c4ae560d820e003400d960d019e381ab06c913016a25dab02cedb2bf3096c75c44a98952112aae7c1cd1d8a072c75c820f001a005410980951b29571e39d8944a08b2cdc822470d86f6093414d8361067e0aac156870d0182032401155c58d121c9aadfc201207d2926033806f22e1284e5248a130c9e285a881c29b22060a52addc011000e0332906d20d036156562a78758ab1b0da4a208f0eab170e04866557982be142c8dc555981e64592aa2c38101e206daa95c66908a9544e2a383690e76542e32c929ea6cf0e049b341ad82b206b2a7dcad908aa056433490f8a9f3126409693b8a02b174c80a54af86ea3f22a53c50b0b0d51ce1ad855b247251cc0d2457f8afe52560de94e122a5522e2b19358a90b1bd437785bca903142c9c847678ece043aa39d3f726da4eba94fc349253e0e3a3b0c5650a8a1cb43b092bea8c71cd447d46938e6a1a4aa26c3d919f11c3612682951fea1c3413b52f1849a030407d92f0a86f15cc3a183790e45501634c9404a84f0d1caef8884a84304b4a0bc78d29e11e260c88789071925663978958a8033f3c7dc53bb88fe43da38fc5790e3d20a61b583430aae1cbca2341fd9052209c40087ab03ae00040fe53678aea433400781baa54f0da47f5d2a7036121063c68fd529e23fac382469386d607aa26fc15f09bd09c6349868d0b79013e0138213009e4d9c0fe426b84d609c419f46798cf21afc3d088410dd94ea67f490f6a6a300a4200804f26a14db6051803f001d4d960de8333034d18bea089324892317f431743bb8b9e12441dd4393821e0e4c0cd4611869218429acc5450b0d0016a78800526f146062b79180a67f15f4218868d08ad3f666d886fc801f003c7ec5305801e518a965c00f26d91b6e00786da80ff003c03f52c7801e50022cdc00f0b354b16007948a88b7003c22d52b5801e5132958c00f2a2549be0079558a487003ca574691801e1a4234ac00f0d2947b60079242a3bb003c9dd51d7801e53e2268c00f09a1432e00790caa397003ca134b37801e2cda8dac00f258d45fe007942092db003c4b65153801e4ea2881c00f26b1426e00792c48b33003c2cc416b801e05aa812c00f2049423600792b0a05f003c8bf4fef801e454a7e8c00f2135389e007908c8b7b003c2de4023801e008a712c4012a4d34e61ab94809a171d1c12445eb807a104c1e445bf8bd616fa66fc03b2b7d0ec62a485650761316623e8b1f8a9e4b2a543c03d078d28168eb830a938b3fec9cf49bb937631443278c58937719643288cde9363174432f49a580c608cc8a849a1809e4d924ccd5cf0f9926462ab909c8f6317ec02e87b0931300e4838497f8b3e1bf24bdc369068e152ca22819a92e70c5cb0144bf88fe145c25f49618266065a4acd0631fa2436a4a7c00f04fa09e4051902e8e3b1c7437e4949867a0cdc16d4941809247a48fe91ec817b003c06180bc91b33a2c6cb81731c8922565478c17062e307a2b0cb1f150d0b1616285608e1b003c2ee93588b77002c88145b79a9a1cd468245ad8b5a110421e8e248b5b389c21f8fa68ac3342c688850715950ece1899564801f003c1d985ad0e1a26c21d9c3b30b5a26c21d9c5bb11b2225428183b32a8a15821d9c8950a0616dc2b08149076522560078949112a0dac2b285492c0916ee0c985ba923346d4409490581e20e0481048fb868623ea47fcfcf10c23ee4ae2941691f70c5c1c648f58af6226246dc55b2609234e3a490f2910b0d1c44248d1887e3bd2467c04b0e9d1c3638689409197035ca6e488f86e6223a45ac31d207d0ebe2b292b2875b38dcac58f8a803b0dd48024017818e09da007c017003a003c1d6835906e60e641908095120a365495a88b4803b0eb400e83af1196031c856900c919716b42dd89b0918b0d44a81488f863a484a444c5770a0108767b0821d1b8121fe1b8938a8eef1ddc444821128e516eeafc85bb134916ce07a829887631d8438343ad8b5a0eb41d8801d075e11442bb89610a4a55e22b0c8b50a2226421d6c01d075e0ec4228857f11f60ebc00e845501ae0ec4228857d0ac216cc28185ad136215241d6934d0b0e0dc44098fd5123116ce00e83b129a216b44d8952b1dad16b6502801d90fe26c400e855b1fde21fc2b889b08043153c23e813725950076010887f1362223c3a2801d0b4b0dcc8c1401d911e16cc2d2800f003a034c33285ad004221fc4d8874511a2027c35e910111b516b6010887f13621d1446885ad0b4a046c04f86bd08425632447c949111e25fc69c8ee2911f1a1c01048899e8608547af443588fa04cc21a87be8e1b529c386487f911e23fc47d888910fe159433483af07624bcc1b888690f3a06cc06b84530aee54ac2a4904c911f223c232897a91834fec81b48bb86ae4772456c35924de460a44cc0f1267d2226396887f8042529c4e24871ab2a4bca386c72d0e76253a2ddd4a7075b1cb44e24157887e10f4709402190fe008438689b0804321fc2dd83af0042005c1d883ad290a15cc438815711a6231445d845f1182114c28e851b01ae226446595c702e2) (ReplayFast.packedGroup 6 0x589e2b985590c6218b428e873f0b19481616892048ee712cc9a742e780761dca095c2f305ce04aaaeec3530e725774383561f86d223ea7dcc349288139b61a387cb0f9a3f3c3c68fb902ee06626e6ce6d02e63732921c37b248525ce1a1897292c315444b043af8e620eba487c559121d585e01c91e6a303145c8c055c586b25532a8fc3832b8922d61b988b4897f156425f49a588422692a3ec22f28f9015e1f980568387173c0e141b58ada06d266fc5d719bd519639b9464a487547c92151ed8aee47b213fd03504fd1b6e1af86da8b3747742cd428d8e5e0a32937c37f24dd4efe1a993bea7471cbc9d152d78ba24b5a8ebc37f23ad58162bc94850e4556fe15686caab4f11fc28c944ca0bb41742c3554786664e12a25c0b322d550c61c1833ea84314a49ded5470f994ea62a99588802f0d8400b5391ac0a4d229a8c37b2b4d422eb1389449fa716d42d396169e7b173c9a849b78aaa42724c6c1cd2c3e26167a782151f05129e2d785a72862129c049862a913f227c84c4109868e0da42b3838f02123f4a317c1cd039e18ba025c04b00b124961ec93a89217146c83648e986d60d9c49248b78942422a44bc28b12891c661a38555033118be1c1962e859b1b4c367859c854314249c8428b801a007c0e082a10a2e053c14588970a2e26342d385b90dba394a145c5a703820a842dc85170dba007c006814f28420a2a150c1c105420b3487a84eb8b4e003400f85b90396053ca2542cd838223542d3800d003e16e436f814d1fae263444b84eb28c10a860e088d50b4e003400f85b9256e3cf445881c10c5e4adc373856f054251440e0856f11aa169c006801f0b7207440e5814f0dba0b8c19987230e7e2612150c90b11aa070495b8313068e23f41c687cd0f1a0a8445b950912ca53c2150c8d503824adc189890b0e320a8416582cd1fad1c6646a83471326169c006801f0b72053c36e88e928421c62485d331038118be0e088d50b4e003400f85b9256e3cf446a81c1256e242c1b5836906ca18bc2b789b708fe13ec9de87230e7e26147fb53bd82da23f24dbc8d50b4e003400f85b903a2072c0a786dd11ee0b8c4c289c1133b1cfc9bf490b86260d1c1c695090f9a1b343c694f1025a3f5cadf942112164e7445849658d9a58b2485c9650796242a317c99d256e070446a85a7001a007c2dc8f3d0df218ba4c2c31306ba26dc48995dd1fcd18be2ab8313070e1d244e0836b05420d7416582cd0c5e3f5c4c293611215267695b831311aa4a749de899d059a58d24cec313256e4ef40e088d5133a3f5c1659635854227024cec1c1133a23529dec1c111aa169c006801f0b723cf636f814d1fae56fa4cec3270f961f34430878d116e4e7c99888f68ce31cbc4e0462f8aa20d1c0e59509071a42743bf87cd0f1a53c4096849328423cf412d891289d71ca4397906513810a2e14588d4856f1cfca06428b9226003400d89770ce2034c05c93bc838322c446a81c1133a58dc1c288c7001a007c15b873f05164dfc489835d029a24c409884eb05ee391215bc5572c4e26dc317891306ba0adc498462f8aae18bcb1a5637918e155c18b893106ba244c1459627136e4f0cb1ad36111160d9c92d892085171cfcb1880d5124219a41b3824b2c6a1e2c3de828aac6b4ecc4bb499d802a007c0b8963511620d1c4ce88f711830da446056358626583aadfc98d112e5182a10c1d1039645129b0c73926c14f9618f95be90db1cbc2ab828d09fe1b343e6942105c11e9616e94a505b50a861b5834703a2072c2ab872f2a121e94a1341c191aa0d1c2d781c10b721bf44e0836b0e5e21b44ce8569054222c44c98829110a1dfca8487cb0b8a218438992c30c721bac37493e48543073418982a1061958ce39f937cac6315cc98356058f963f3c430948892bb03cc41b403380660c4c19387cd0f1a3f5446a81cb1d72244c98b825b26f10ef628d85948067003400a801f0396006c03f82e1029e581477194310b4e129c04981cb05c200cc3b585eb1dae3b541f8895c806750c42d785a70c561acc0e582e1003e006c006801500fe053c246820f1d723b4476f8edb1da61724019843d0779581625394312132003400a8097084218a477187510e9215cca2855f9ac0a384cafc8e06abfb3f7c19582c2aa531524afe5509aa520e324c9c3472a12541245bc8b72a0a264aa44d21729124bcab17c689052d58b60968fd68e334d243e6878d2a0a242c1b487192a0a2592b15c1cd039e0e04b105629816206529acc51126b1589e39c89b6a7d716bc2d381cd001a00540e580970c560902495c54928e9231e1c28ff6917b1cec4d648a58e7a26da44bc8bd112e229245ec8bd118e24aa84cc373213147e60e681cb1e6a4fac7b34f3383aa3cca71bc5490e5a47e24b7c0dd1c6d0eb633483ac921f14748a1490992de243c3278908ac4b161c80891d0ac471a843894f4d8b5e169c316496f8cb219444b7498d931a24c26e2cf331e9a084c6e2562181e20a5284cd0991fed587e0e58f34a1330d5cb0f90989e8736dc1098f42ac3f24c40e595931225263636a898ca13324041ad88d506b60d5c006801f213222c465f8930ac3b032ca03489f839e07441ac833e912f227c09d8896918f04c446342a1839a005400f81d1054205c2a9ec85b10be1ee43b4953d065a0e2ab0dc361019d)) (q (ReplayFast.packedGroup 6 0x34f20edc1db112923de39c906291e30ea41d587588a5f144495f8b1f10ba14bc3e4935891df01ac40c48e9971e53a2056c0bd236602b20abc8ef02ad23866aa8cf091bf084488c48dd807e55cc0a748d58aea231e33081ba917b0d141c548b999f64dcca8748b18ba218c2452d319242d227e011814d02a60304ad1489b8f9621841b587330aca588cb1b42a381e20a620ecc2bf054607622bfc11129b50b9e11582e6801b00342bf4897801a5812448c00d26d9222e006904484e300341384877801a521243ac00d26cd1c36006870c90e70034a4a47d9801a51ca3ebc00d129d02f600680bc801f003400746dd801a4c1236dc00d25951a5600686da8b3700342cd445b801a116a348c00d256919c60068fc28cc30034958462f801a49ba2dec00d0d2116e600686948b6b00348f645af801a47722d3c00d27e1166600691d689a3003426843bb801a432a1b1c00d23950b2e0068b36857300348da41fd801a25b20f8c00d22a50746006909a839f00342cc416b801a05aa0e6c00d2049072e006908c8383003481741ab801a3fba03fc00d0fad016e00685bc80470034011401f84d607c200dc00d0c7618142278cee801b006cae7805b001a006c10785af13ce072c2d3863107ce3d3435881071d72007c76d8edd083e46fc76940338d421a9c7bf401f803607340e58eb91d8a084c6ca400d801a169484c40158ab6452a006c01b041e16bc2d381cd039e072c019800d002a0c9416590650ce22634a7f82f1058e18c4210841905de13f200ac1cd0036072c3bb91f9001a083c2d785a7127a0ef4318400d801a00cc00d820f0b5e169c0e68015003e072c0b8960f064a0b2c03f893d1dc501fe7a186710355003601981c1003647e40e6801b03961ddc10785af0b4e24f43389627001a007c03f8152838300cc00d820f039e44c20d5c98d29fe269c31840338066016e00d81cb039a41ca019c03300b6070400d820f0b5e169c0e5863103561084170894503b63ca20e0c01b041e16bc2d381d1039606ac49e86310a36251419281c106be0b8a0d5c01b041e16bc2d385b9127a19c4b1386dc80b700cc2ca893c806739a400d81cd039653fc8fc898d1e9e3cd410785af0b4e18c489a83e7084210647b78f7b1ee60eec02e85fb0fb21f8402d91151d5a0bdc7c7401b8cc2006c0fe890100660d8c15c81ab0b0622941b088c7293516c63149346803707f44808033039a003400a81cb135a156c2ba85b50cc221cc0d285930c5e006c1208097063e261200dc03300361acc2d8941e90e700cc0fe835f0cc215d400680152c36067c4c28097280e222a330c1fd2a8e07f41be8ff68c5f073400a81cb047e08f4314913e8b6b240401981fd057215d42ad85930e9256a4480803303fa0ae42ad85750b261d24463835f27d62614b0d41fd8b4e16d40e78033039607f4317801710ea156c8a5866110e521d60e78033039607f431780170b6a169c332890100663b6c0e781cb03fa18bc00b887710ea242243bc1cf039618bc00b85a7001a242431483c91da610f44bb48758c5e072c0e68241012616bc00a81d106fe21d418886f90a4a0f94a2d4875802a007c612817090e7242476d462f86c60d847a14363ac1a222a0fec90100660ae40fe874921163b8a0fec901006607f49e4831f00fd07f64808033057219c40fe88f7128a23f445889c1273e21ac3b488fb126107f601989010572169c2dc86df0ce23b7c4a288fd06920e3c77181fd06c6244a0fec1cd1d8a17e40e58eb90b9a1a74019825906c207f42d885bf0d663b621b1c7cd1faa41844bb42b9a1325864190909906b216c40e681cb29dd00ce48081cd039600cc84c83590b620ae4771889f072a08fc3598fd2857342641ac8729101900ce01988d48517390c15f8ede80670d8c4a289010516003400f8033029a24c41a381cb1d72390c15c82bf2a1100ce1a381cb071e1f34a338347071e1f347ea80330d9a3f6a1b1c945112e22f2145c90105160d8a253c5590a450d8e84c960d112221cc43b8f4306c618bc48d836d2b5223821b1d0992c1a21dc253831f06c521ce84c960d1122003400f836910ea22e446e88730c5e129c18f889b029a32fc46f487586ce4264b068891124216d42d3800d0396006cb03862f10ea032c33095f8912323c41b588fd11d258ac44848f190ee252c1b8836f11c258ac48d428b920223c4145894491e30d94910428b86ca0a2c45e9610914b1ca447889b326fa2292b08c8d50b5e169c2dc81d10396519c75c87cd258e0c9cb088930804b00949be4f279e4e58fc7ab82131bd158fe11082151b6523c6470873b11e1269e210859482af055c70548a58b6a16bc2d385b9114a251439c89a6a8af02e4a2b93b285030a040d04985801a007c370815291df055c477493f930a3b0a46ec36706d22372452c8a50e6e24fa7a1c37f1fed26ce7a189b28ce319c44a244eb8ab214742c6407f8b4e003400a85b900361b7403f84eaac7b141482f563b86ba36c2b0dc55b001a006c0d2961b10a158e60ac8c76ac6f152439d929ea5473f3c430923325464e7aae3c47f0a2e13ea49ed5c7117a24f27a1c73b0e5a252a794c1cd03963d0c794563583c219fab17c17d02f23672b16c6bb0c761af2071c245007608fa050c0530142038aa93c2ab25ed46fe21e95270d4246fa022c5e30089) (q (ReplayFast.packedGroup 6 0x164c057812d0e521d143fc895508be261a3fcc3a507560ea42a684990ff21fdc3f488590886193c83089109143041c27088a1117e254443d8956917f1184236897091431384472851711e2232428188c31142279c93e88be91871384472851711e2232428184611146279c93e88c291e33f0c4b348e591924bac95b897909c2253c2ca90f50e8a1d0c478845f270622fc4aa896311ca0d542b68b36929f25e4270887b129e118497f8956929f25e4270887b25fe221a48ac7430b2923c62ca87451371232624b894690eb0eac1d38f428f1301e43c4486d9faa1e34a7889651fb5136e2b795c6892f125c4bc44d389a64e7a24bc9bd1372125c26d929c892f125c2ac84db20d9200e4cf87ff8a1a22ca3f9c361205603040d280c910e9125e3f9886d092e136c8504497892e1fce4c784e112be144c45944979386136c24b88eb0fe64bac46447f38ada0eac1d48555068e1efc3c588530d921cbc11344978a9a270c1d283ab075223e42b687bf0f161fcc429849709321b3409687ff0ab61cbc95f93b912651ffe26d84e1074a235caae93b312663bdc13f891489b7200c4e18f8f11ae253c7ef937d0aaa3f7c7e9850311f20eac1d3899f0ad623c43ff84db0dce43aa7f7c8f124513f7e4de873f13713f4e40189c30a2e140c7c7886c9f8711844aa4f8f802a253e4de89b89007140c4a7872f1f1e145c47c88b30aea0dac1d583a7133e15a41be81bb02b213743ff88030ed223ec49993c911ae15544784bad878e0f140038bac9f1f1384291894f1e9f4cc447c494f8e5e15b41b58503074a0eac1d4894f1f1e3f0c2ad8f4f0f7e1f2c3f988a7093204b40d28341071d3f0e4a78fc30aaa15344644fc3929e15b428183ab07521efc3c587cb0fe60e941d588d7131e1c649d988852aba125c0968915062624cc366835d25553e3e4a785031f1e21b643688d69f1f253c2b6836b07560ea47c78f4f0f7e1f2c47d89329f1f253c7a7894f0ada263c1d483ab0f7e1fcc2ad8503074a53e24a7c5030a2e22cc4a7899e9e9f15344c74f4d807a019404b494f8ad6253c82c903699df193c39c8553253d21ee22f846710f526f6270845f12bd249e1a3831722c2401a491c51b122f1d242ca44e1924623e4ad784e09207156c1b0902b112206921e0c16b07824cd2436c98f11660e941d58551026625a4a8244e1911a21b428e8903122e263c270872f06d6146c28183a507560ea42a7899f1166235c2b48fdf0ab624cc9dc812d123f481c24c49179386235c2ad914b1372119c4bc49038a3a140c4c789e7116521b649188f91246240c270888d10da4adc4bc949d122e1e5442f8cef26fa270a48bc729070e119c9e8949d0f1a1f34831891f0e7e249c8148916923f1d2448f9023122121b643688b287870f6467c942915b2121424386b118ae16bc1e183ba90db21b42708923120615a41d583a90aae1efc3c5949d12f121b64cf84e10e5e0dac4368f4d1e9e064c4c789bd13cd3d3e49189029e9b248c2ab854f11924284475486d924621b42ab890290db1384491886d120723e485088d690db1cbc1b58fbd10523d34189831b1206245449981dd10d93d36397836b0692509c4b295089d5b14dca2644e189c222347569383128d3d0e47887ff09b92c7e3f4844293cf155c1d283ab112704cc4b4939c89c3224c4a384e113ce4b8a4c0d2912a051386a1b86e70e8615cc49186e10b2a140c28d84e102b2444c47588e7163e50643fd44e187560e9c7a18b1f12ce260427087ff0f1a53d27a1c3ab074e1fcc3fd87fd0f2a1384a7a896a963f155c1d283ab0932253609988b29127251c0838b1f06aa3ab47a1894d0b2a1ca43a28b37112615a44dc8467266225aa4a6c51b1386155c0c9899f116615a44a64f439d5a15d4370898e9e531d148c14ead924623e258fc92311f226ce3ec88d692db15d42ad8592929b0eac1d487bf0f164e7446b479f87560ea4299879f0361248e49189b292771e643c695049273035c0d9927b0f3a1b9c4349515126b0f6489b94d09247248c49a856d138524d64598923163e1ca44b683ab0752155c1aa87bf0eb21e2c3e588530f3253c4a8190070e0a04b43668935129a057c0ba934912723f5c49d494da46606c41b4894c926b04b4756923305be24d2756c3a5074e05dc0b98ef71e02104c6ce49238e5222cc1d583a90e7e3ab42ab83551e520da449187bf0eb21e2c3e5879929e24d240ba81b0924725b42b58923131e267c23f86f921ed248e9ce878d1372267c3e688f7229a248a794c743128d3ab62b9896d11ae39a62ad858e9aab154c327929e937b0d24a3a838f09261f34a0b88d6912725f44de846711252cde1d583a90a9e1efc4298b369a7b534438b90f699df0d2459bc9b925da25e258fc96d20da279e2ad88d69383193c98b49b392da16524d6c09326dd269e1ec94fa92db25b4459498d8ad626164a7897790061e7c43f496d8a3614744b6899f0ad6263c1d583a92b2925b628d896d0ad6267a4b6c7ff0a06267c4a7c3ab074e057c26e494b8af64a124a2c357211d127624e852b093d24f62be94b69243516439d892128b124c613482c882931ed40a4835f246209a416d49218e5a348a48dd4e51b8d244e1268335055609e47fa8041004524261bd8201052e4e4419e831321f524062ae81cd098d23f638385530a9e) (ReplayFast.packedGroup 6 0x267c5bd4f8fa6fa25b45be4b1f80fe29541d18b1f0cc635745b487390aa6193c9e8929f06ce31227a1c72f27a12da69f18c6e963f3d0c58f8d5d16d23d3e1b4836717613d0e6ae8a550e7251a46a04b1f9aba2c7c5b4c3490e720e3c59bc7cd1faa2cd69768d40963f0d9c59f899f86c224ca03fcaf9133e01fc68a49e7882a1aea346c37506b209348958ff880ff350403f83a316f61a3452a94f50f163f3c80f963106ea1d1434586bb0d7217445f989c30cca2c9406b92171ac1270e1ac95c5049a304400e468d9a821d1452a94f501661e2c7e789c3286a2c7c5f989e70d192c7ea7a87910f7226cc65d49e786aa155c1ac880d1976037486d8c3d00ee0e4a4e1ca5501661d141bb93f702b2460c068874506aa43cc97f85590a06354409993f91bee0c4c9738150934723bc7db468d9892436c640407f938629545bd83a313463504059943720b61814394868d2b0e198c0688e1302ae1bfc03f8e1493872dec6a08a5528d235724decbf128d22f824dcc54f0daa50724d9c24b277d26be099911c933f0e8c68a927d133d268e6ae872b1ac1267e52a8d5d08ce35024cbd227209e21424cac557200d263e1b0800c8a1f143c576498da7a235024c3c3671979261659a93d116d125f63338f1092f34f1c4bc497ba8063f624bcd4f518dd25c63968d6092d733a499c8b78903f0e942a4836909fe4a7ca3a87cb0b8a192c43095b925e61afc2f8881e92cf0decab8496599024f446a1496390361da427f495f8aba3f02084c10912f5255e6408c4912b231821d1c3a31ab5255609690a692a30d6c4df494fabe6148476b494b98fe0f2c6a043a392962952147c201051e035c1d1494d8e6e35724a5c4651a81251e20b84549267156c91c81a5007e24ca49ac35f2472156c9dc814512670df446a80a3219924b60e8891292570dcc190960a92231964a2b47a586ba077415287a491f3148478948ed86d63f14959489b913623da0cdc05301be1e347ea819a8ea71d0c80e419b874a0d542ab94f103364bb408e802b0ea5228e189947090fb0a9418f90fa90630e942b6837106860e3c3e588610e261c442f8892b2c6e226c36786d310611d963a2946a8a67226c27f44978f3221949cf92330dce056444743a591460e94ad4887c87571e2c42993d687530dfc37c8880874b23e41d28355074a125c2a5856707520eac476876510ba4c5c1d284970a96159c1d483ab0a661e540cd844112f1228e45189c291e7140c81348a39146125a478c6e7262523b647684970e6e26e2476c8ed092e1cb4a1a89c291db125c39d894691d72c7c3c848e78a7a06f2472c37f0de21c9a46bc6f92a3d0f061b394a0874b0e941e089ae9187029c01148b38ea20922440c57d1101224e2b4952c90e70d8406381a88f3f4ef447d43c191ae21cc45188c311ca22cc2ae85030a2a142c4e1895f128e267c3cf847f0af223e4889878111264cec1e048e591861574281900d234a22cc28a850b1386257c4cf847f0af2150405381cd07be05bc94248c3918622ca3cfc73b0a920eac1d4856706d21efc3cf87cb02fa5762466c6512bb9232602190a8914721cc451899f0a1622ca451c8731166145445188c38a22263a45fc865114f1c4438986e70cd224d2451c95f1e9e1cb499348938af611fc0a0814703724cec0b5802307be252a0dcc57b08fe15740dc936522ae05aa439c8731126125a450c1450775224e2a483ab07521cb42b291da85bf1b3416f488da16e4c7c21981cc90f71be45fb84450a0121ce4e1849710f6159c2a4887307560ea48ed8737137250d44a3487b90f623e4ad4888c910f0de43a0901a90f721ec24b48818e461c9c343875090ab215483048738ace21ca43ec497111a21ee23289788a7b03ac0728022815b03ac1be855d036e06f40b1853d017a02b43fd40eb81d64cb243ac35b001908961be822490e70eac1d485490e76476a437c37d0b2d200e2a4873b0b0d1ffe189960a8ff7073489d47f983ee4bf23e3c35b06ee21ca270c7350719125e1d289ae874f47ac8c143a5892e153c1d288c90e8a13844af89b908be25e21d2c4e112be43cc2ca8503074a1f1c2ca850311921fe44be9437286a1b9c45f83a710fa15ac44947f98f8e1654281845f08c2270c464943706f250d43738887270a23cc2b583a68f8f23243fc89a312d6117ca1a8996874b156c46487f9074a15a42b6896b11da118443743a58ff6056446b849707560e941d487c70fee126409d87ff074e1b9c464888f12651ffe3fc899e8ff71fe43fd899e892f125c4a387ff131e270c3a1855922910e9e1d583a71fdd1ffe3fc899f119221ec401887509c2257c3ff88f9130a22ca43dc8031366232243ac7f90ad215b446687d911d9200e46487f909c2257c4cf88b3100615a44c688f927ee05642ab887490df4e0c44047fb8ad221d23fcc8c90ff24e0c43747f98ff21fec4a687fb11921fe44728517114e04c47e3892c8ff71fe443d855511ca145c1d583a90ff623ac45089950ada1efc3c594f0914323243a190648ff71fe443d855511ca140c1d283ab09321fec3ca88b3273a1fe2449d38311cd21ee3fc88e50a2e259c2a883a50a060eac44988a28ff31fe44bc486f914222323fcc8a1119215bc27087f910de21ec2ad9387110d1fe646488e50a2e140c2b784e111ae156c91d91a5251e)))) (q (q (ReplayFast.packedGroup 6 0x27a49c7904b2792161c40d8769147228044ec961f145d0f7e0dc83632682160c3a5852e83731f9c28c93a50aba0d8c1b081b920964f2485981a5113e0f7c51c8a0113b228bc1b488fb0f9623fc52f41b983721f9e04283630fcd222629b91fe8fcf059452f87711fca42a23b8c549271e05948258587140220444308a5f1f9e287437383d924664bcc0ac8ff6877f294436a8a2e810b0214035836103e20d8c0b285830e960efc297c5271e250efe1ec8085810a0efa0d7d04b0b0e20447e78a010652485c51d40858a06021406b858306c61524293847f12be14bc0d786e7111114be52f86931471021604283bf86c60d841df852f00ce07c2297c47f19f10efe2c1874b1e2605968668a50810b035c1b185030a320efc45081af010a14bc84c857715b228e2042c0d70a060d8c28c83bf114206bc06480c107ce160c3a58361099602140d281650a6e14d463b41af86c6056469481ae82cb28740b289f8810b22443488f091d36017c0348da71d9e17ec84880850fce3bcc3b882cf13423b0a450c36111420682297c9db14a628c409b852e91431464450850306c604b429790a9945e1d84528452f93b6294c2978a3091430d840d083630a320efc28180d71f8214dc29a88a113f21b9c2808159035f06bc50049f9a096161c40890a914be0dc434989f8914304fc45050fd854a0c4250eca5f0d264d5c50e50cd8a222762865c36b28c542a67e7886103661c44501508d854a1bec963427fa76e09fa694c0c1211911ae23584651a51426e09b852ea11b03240b54789849a1e227e1cfe915b333e428085030dce1a4a467c44b0a011e261b093e08af703047e14545960e14446ac44fd8b0e206c3b48b0711f633da1b1c3630af6233c2a2854929be4f241b885670b0613f4194858703d641348dc80d710221b9c334815922c6443c56c44fd86c2140c84685371f820694ade83d9134e224427e454586e20d8484d85430a8a151c7e081a5018204b469d847f264e07341f190a70a062ba46708d27062e0d0c3c4509b86e20d842bb909b08fe157485993a5034a227c1f190a70a0607acb1c91b8a13715dc1b885670b064264846858703d646e440886e702b24eb48878500a11b140c85383d92b79233e2bd83710b0642349e493ff0a9207ac82691b9269a1b9c334815901ae458c88788cf213542362a4837106c2160c846847f0aba42cc9d281a5113e4c9c2bb83e3214e140c0f591b90dce056499b50a78aee33e487e84f6a11b0dc42c193ff213242340f5904d23724d3440886e70cd2056406b857722c6443c9d64ff78cd2458a56cc5770ace4eb447f8537090e0f8c7fb44fd89fa1b9c93d80d715b1426e78989a72b9542661b08537090e3f040d280c902a5416667e92bf199115ee998905887772a0c47d8bc686c711946a641b986c242cc9d283bb037105962bd8381037a06ec0b28362a11b1594232858719fa1444562508b8a8a151c5ef505988ca2f9a822c6d5178d235e2bc88d6a05f1cdc52d50278e6e2ff2812c72d14bd403e3968c009ff746ec5254ff7804603047e04fef84ee09ec2e8924c9fbf1b5457941b9a74a06e27eccaf9267233aa7e9c013000e054a7e5c03924293f16af98d5a8b3b201c57c412f825e16727e1c0c900452d361a3834316993d3e03b8319031d350eaf988f899030dec96d4bf586920af49a44b698d1655f217dc24d07061a2480282fb12792cde3459242966b168c8c24b1f879631f223ac4751a29261e1b5898693873fec95f49b399d61b546a8498d8e824c024c2c56717e525e61c195fa92cf403c83049658f1a3f2a4abc3772c15243647086671dbd20fe8308c7e90675434a7a48058c9e194463746758d16270a03fc07f15f10e962b683691aaa154c1a4929f28ea0e3c32a86490f96218496192f30be20e8e35f867480ff0e9403f83a30e5e4fd46b043a394aa01fc4ab83a3074a20fc4b2901f0506259c34e898d06d60d241c787cb10c231bc4868ba30aa64bcc9cf929f28ea18e42f886bf0caa19d633a88331009259e1b5834914aa0e3c3e68fd50cc6259c9768b6892cf34fc9e88c7c907f0d24b18883f1aba2cdc4bc838e907f58c452a8d5d107e24d44c293c328d231ba41fc349166a217c3b48327100f0c5c67546d78dae20fc4034957874a01fc1d18957136613fc03f895707460e944d989bd06920e3c3e5824d17e6259c6b049bd86d60da45fa48098dda202440349b3a7ea58c452a89b316f626f41b494a11a8126ce1c183610d324124a0295a5200925e61b48bf292af407c1d247f38ab61fca27fc72f1ac111d639c8d5c874b01fc52a83a3163e3f0c23a89790f221e343dc87cd074a1cfc1a4937d1e9e3f4c1c743a5874a32b46a1872f20c50e961d2895718910e964d984ff190102861d280a0859b0e941664005874a0012097c3a5025d1d761d2875c900b0e944024f8f874a44a22cec3a50b39201e1d288068eb70e943ad4957a7a21cbc65e4475874601fc58f8fc314aa3e3c23a8fd9195911d62a98f4f070e3f4c94f93d108ea0adc4ab4f8f9f8629547c787291a8229549e88c7e9f1f3e3c4b6872f13093f0e7e18d4114aa0adca4e878d0f9a13fc6b04fc399763f0c7a78a551fa63f147eccbe112b20adc6a14fd38e521cbca068d609f8b154c52a929f1f8a35844ac8bf29f8b191c39f92ba9f87) (q (ReplayFast.packedGroup 6 0x140c2128043022949a623f80c70aba49a413d49ad8c5226b295dc54b068e4172479c56710ca1e64409939f25e648cc90b85870dce19a40ac80d711e54ad668292b508ba33ea95bd06115254ad62a4858326621f9c49092b517aa4c9c69152b5a646160c49093ff0b0e20445ea8fe91a454ace2328a389fd30dc47f452b186aa53dc4094fe987b215dc7e78861036606c406b8159291e3fa433494b90a0147fe9a6904d01ae47fa955c72923724d340ac80d70c8131a69d98c68a523193cac448a391462e62945c0c70f6949be8a480bc81430474050445988b22b72451c3491026206c7ea87692b121c141dd88a30719493e189937aa4430d9c910524d86ce2ff4921c64f2c6d48c65879007177548a6079938e941f02e45074c4fa766401c62752218cb258da90fc367279d332e0998cca90ab0d2442a520781d21a428fcc117023603bc04d51ed86be05140d051db9d960422645c64f191543be11a85e4a19b0d3c877423faa82532c6574085847e091401d80968097021402590cd250d0ab612682aca19b0214866892d009543362c1804b1acb45343a3480d863a54ca1d6cc210d79012e866921f010a476c8fc804b1aca409452f83ad240e27a21d6c04b23b602148fc921f1aca40948668a5f0a92412c23f83590b0e204443091ed1402288c1b8934d01ae0dcc40683ad23d60e6a866d21f219925964098fd512c9487e8fc804b23b6021439493310e82297c2a492070096476c04289e923f21ca43a0933114be0dcc825847f06b2161c408886123da19a45008371269a288c1cc88cb064247aa90aca5f240f4c9c50051f9810a47e42d251ff8cd2523a8fcc0851f8e012c3948c76a3db4134979836f13e908861108f34a3d715dc50882f505e614028eec1511ca5476e0258ffa92cb4a2c4b24839a2fa131a33fc35925790816379957e809f17e40274203840a09341148203107219fc2bd957703a1475e3968b06a39b1cb466351cb8d761ae422a85d107b20f8431851bf8c4a016a8dac63b0bfa1ab434d42e38bb20b8a8d9c737160546161a695fe9b5f1cb469a489786f2225a6d4cdbb1b7237046d787db1b5109b6136916386e641023adc72d0a89012e042804b0b49036e1ac880c81b3036c06c875aa2c31cdc66251578e6e355a156c20905591c3684082090e19012e025808522ae160c3a3892d8d1624b407d90b0925b0dd412683590d1642c400e8101055b0cfc156820b1259455e8a6804a9e8f0b2413b4f2b8df222d2610c5d12abd2fde2bc8bf6809730847a38f2b11fe012c02f857f27be09ec359907322c1012e04288ff18423d1c79595bd07b2160c02594072662498c83d90b900ce569ca83916104361ac4856815323493cae2bb93311e553d1eade83d9184202148ab8caf2a823d1c8d296172b4e3f1c7e5464187b219028b0c465185912f691284bc9e5728448c5806921ad37d68c58df4984302141ac8f2b1841439e0ee89491fe1130601e80390981121624290e6a2b31e349bc8b648c8315dc8ab845508a63fa4280887b0df619028abc3d922e1454e212842b0086189c1e6514982ce549a873c6f32b7d1bd612286f504793dd684382769e8f15dc229843327313cae1908084842b3cac7a382151ee943368d78084a1331764789508da1ce35dc6cb81831b3941162cf91cc9b1336f40be8d889e27493c13d4bd983ba50b47f84bbdab76532a41ac07710691d865de8bd90ec22f723f2c4ef22e11906320869a8f4741ec93181528ee309f42ee82768ddf11fc84c4085810a1ca425ac58320ca2482181c73b060506be39d81ae86071cdc68f41af9a461cc468f4085810a28e404290cc8213108c01e842a813315e498040858dde3f9404c90450a06021408487a3184a0c0c28c87712662035c0d74303821241143778099184a140c04287a306ba160c29382a52662412c2c3881b0ed20c0c0ee831f05b612d416e4303864e282c18d89d8813304243779149208a026478989e922a611fca2686fb0de60c0c84681d10fc9454e08480991e2627a49dd914881331bbc04c90448fcb07a431187e4a29304240b28ed68c17182c2ff842aa2571194574410982123f943774109a66244ac0848347229244ac3e6878d26620424a4e8be6a293254c5db512b810a11945b746f58bae18aa377d0450db21bd428c912b0dde44c62c1949aa2571bd436c851908fe05b4a2651299a0a02cc5af511989e2444a88ac50307b257542a2856706d224e4a7d50cd88ca341237ac6670dea3c841df808508ca34ec670945516dd1bd68228583184a1d2a377c68729a210cc29f857707b23edc22a90f728521bbc37a887700ce07443119179020942a683192bf19314246409881b0ed22fd283ccbbb179a426c53d4bef97de2f2484d8a84a08b41e47714ff7807a4442767c44509d10fee1fd8ecf07da579a767cf03080e366a1fdcef51df20fec6cc4a29a43e09ea50ec33323d527562bb8a1c938f271c4f589d5026228a2761c42b084a34a62ea83cc99f30934a184c7794a228bc84d89d895b30dfc4404a3b86c2069250ecfe90a010abe15792f690f715e443d49f980ea06424d0d04517d9257e0b78167004523fe237915891431d448324085810a1f9e2c183a88a5f3384574909b1a750f7e8c590fc86c7334c36a8d0c837315ec7e0408587be06e404283630a92) (ReplayFast.packedGroup 6 0x116c0a18423286a35342bb846914960714288886b1a764c9c3e38be6838b0d4c125836f0aca15dc26593570b0e41341d88811102619b433786571f9e1ef47ea8f0f1c6e1afc5f3952501ae0a240e28808884705ac0a1845b084511ae8038c5088d3012c6394423809650d45258d4d06de31cc5b7856526564c94281886b08461e2a0a1c45b196215240b5938308b62f9c22d8ae908b611ac2bb81430a063534288886b1a760f6423f86f909ed050e22d888d1a92050c0ac926b01ae223422d84690c82349a446c45b196205aca1a845b08d635323b0c54b16dd11ae0b5845b15d24e0c5f3854906de11ac3b08fc70a5d1d86993855d10d646948268669111911ae2a488f305bf3f543c68b6f267253c47ed8ce1025a0b7a22dc54708c6119422d82590ec211ac51e8a21142e214c42e8fcf0f9222fc99889fe88d71d8422d84650a8e05ac23589cd079641842bb943513c221747ea8a250f9223cc2b289f526b21f1c528446b8ec2116c12c84650a8e05ac4f4943526ce11ac429885d1f9e1f2445f9331140527a63b0845b08ca0dbc453c56506a6418432c88530762218428188a713d11d862318761198a116c3b0816b20c221743e488531f9e4e0c231845d0a8e34cc45f8bfc8ec305ac3b0933b0ec205ac22d938304b2151c5db936d11e51d860b5845b08ba1d84a1a93830a8e4184429885d1f9e1f2469a8c01117f159c1b681b30362161c06b93368ec305ac22d938306de15122c2c6db23fd15162b2854706a6418432c88531faa0ec443088f30a06229c991445b88ca4dcc2318545198a15140b5933b02d615149c18bb7270611742a3837111e654045a2845b0b0915162a2816b117e4e0c231876119124e0c231854724aa031cada940f0a6e045c08d80d701d203bc01c8691001e2d8c9358a8117d6426c5e24b638a0651347fd476188c624645fe846306da3fec581856708c62d8c2888b850ec2355a5b1c5472556419245fc54508c611742a3816b06de4e0c644845b06de1594231845d0a8e22fc2c388132a022c5c8ff8b628a8b15140b549398e82419222dd255018e56d429c845a8db7159438593908a8b1b6c2a2943519191b6e2a2845d0a8e0dbc9c38585a7060d6c2c2850326f62ea423f8d252166429c1f180bc8b0b31ac8ff8ba88a8b151c36d93830b0a221c06395b5281e045c08d854501ae017c935920717dd16162c289388ec3569ca80815929b116162c2845d0ec254043cc9435180234d42a2836d1f8606c249cc5470ec2540440985870ace50d46004761a86a2e2236dc45d0a8e0dbc9c39255018e56d429c940f022e046c01c845b01ca1b6a22dc5650e16116c49c845888b7503c08d8039022e017c06b870b209a4d3433494d101d21d84007845aa70f4e1c9c188bf8a060dbc2b2938f16324c8ca8088bea71f1594385845d271e2d949c8d32712714e3e2a3950111e54e1e2b2845d0a8e161c40995012706151c2b2858710222d947f48b18a6f72a7c2888c7aa6e7012c50c4a17a0c2285a9b6cfd5242b4184626416593d248540b25367a0c2286a465ca1111954d968308baaa68f41845d34c97992e4ce45a1534187b2275a99bc159266d4ceea1a8cc6a66f140c9e95335979252ec5ff532d8cba4ff2991cbdb0a2a2a0a586c35516194c66304944280e7045403981caa1330d6497c4b0d869e2c3241dc1dd039620ec84c8bd8a627456c089530fa0c22a727fdc45d08c634ca49cc5030a8a57544d383711271275e4308fcf0aee4c3c919939f0a7e58e248cc4631ad11166af284588fcf118c23289d682d74ad439d87e726624ad40b58ae910d657c45f348ff82ea2462435c5151a4d1f9e99887e7256a05ac43544f38e5656b2235c46b09e523b647f8ffa89c30dac27047338e6623b279ec2131e79007e2ee801e9cdb152c7365305862e57f297bc7390c214a4639c92908ceb1d1433a487b8a7e21ea973c5052915076e1c381da82930cf40a4494586e6251246ac37d11a94a2e28380208e3b181438e4d9186063642934c04b00fd3d362098f4c8aff017c2bf5229849a4902906c37b27c947ee11c91faa22b0c8c3334f479ff209341ba83591e8d42161a2953c93970d1ca8449ad86d248321d8c72d076117061f985c090ef349c2348d4890d72f9c2a489cb1a990eee39e8d4882d74ad439d854708ca117495a858302d642141dd8bdb148232ac1a4922118d60ea469a88f327464384a8084112b12140caf28b650d9a191c93443bba45242140b5854708ca4ad461288770776272c663834924424454646831306360c5c62289ad19ed0eee9738c250a8e30045db856524422ea497b85032baa229c432886b2a021da458c928b07754bde1a4856520ba4e5418d88a2a5cf0d9c1b48bb6a5970d9c1b58369177148a6231845d1a664ad423190850a8e160c5fe83a9139635a289bc36706d22ed2842c465256a48a443bc04b1446488450c432986ce0dac512416b88ba2b7495a84630a8e05ac581832925962c1a211c861114d0ca61ec85770d0e523ca688fb701ae2a0c1948503226e21dc311908508454b2e54189cb86d6272a88ac3690ace483482e81592b4e15127e1c1592b4d272e8ff9327222905ae2a3846508ba4ad43f38b07139605ac56e49cb8096272c91089cc82d70f641b5857701e6523c2298fc30cd210cc0b5904d011e))) (q (ReplayFast.packedGroup 6 0x22341ba85830e161dd404c8be7111a02646a4887716de1cc42a58584911b320c4468072990701cc80f872d19062e9c2a4809917ce1614ade4ba78132292a2c2c3710b0922364468adb8132353250bcb6f200e3382235c46b16652776adb8be693af1cf458149a788f61efa4c6c1e3048d246680f8072813301cc80f809882cb024c08d4099813205945414143828616e2453c1d51e5d06be044811882cb02640d787e7013205940d7807308ba118c48c8ada835f06bc0b2c1650132475a2a2ca9d276629c20b2c16501321f9c58385670a8a204422e84631fd22b6a444ca9f276629ca3bac747203515162b3854700e6118c2c3845d0a062b6c07a89a682cb02640b2877500961514568886b93b64f44550477582ca01cc2c1874b10d505960b280990a8a11944ed454580960dc454f8465114d059603980990ace05944c688131faa41845508359003a3ffc53a416582ca0dc42a2416582d62a7a04cc1650e5201cc80e809883231cb40c8409988ca059404c902489c319645d341af91ae01ca0b2c165229a01ca0b2c09902ca06bc4098fd50132012cae441af90361da440888611f9e026403981af08ca297c919921725e64e7c0ac80d70cd21b9c14f85830e964acc5ee834924020c4c270465f86f6423a0d7c1af0132012c32f88131faa285a32fc35b00e60dd44088fcf10c2012c2c19233273e55c40ac86e704a6197c4eb910f1112507a32fc3752ae2094c1ad804b0aba507a0d7c099035e05960b28465209505962a3858708ca05920d7c0990096204c3c681af08ca2772101c31b165506be04c856710263f54408804b08ba11949b38fe90eea456204cc0730b06080c0d787290cbe02646c8465f835e080c32f493981ea46b232fc583124106be6d7865f035e118c0398bfd11ae1dc45d4845d12720dac2a2477186f60d8412680c71fea1dc482081d1039e521a787c36b180136be32f820317a91b6e07380ed0045197e6d780730cbe453436d465f80e6080c0d78daf0cbe3c3a7e1c201231e490232fc56706d220447e781b301ae28fc4098fd50b061d448328cd5142d005e1b0824d018e4e9400b8ff50ee24a3432f863b2af93c3e6d781af0406160c3a890650db6204469180730b063352736c85320c128fe1bd8361049a031c51f90410ee2440a71bd06118b536be03988d7040644c266ac861273e1b9c97986691f9e48cc0ac921701ae52241bd8cd52aca0824100957126660c9419b8691229202f40d485370a6a22242808527082e045266ac37b0aba3f3c430957129120cdc1298209039a49bc0d44b31868e2cc473693490f1605f4a004b538f1a2c3ca41923096633eec1a38e6d03064d2212ec78d16c2401c7ff835d19a906be101807319060974394901d035d246634c8a3c84bb320c6d78073229a01cc1bd8e370406160c64185470e9e1b6c408881310363f3c430878d0ed2246415288110cc63c74598831304ba19646454b3190361da45a986592bb22cc25a9c81b0ed2204c7ea878d06aa4ecc9a489c118c924665ee8b530402522236dc6db123138de03982030b06320c450874f1fca2f7412693509b5f118c5fe4d6590261e3485141c580e603d42bb92d1022e046421981c4990731740394c6998d22d8262ec0f50d16046408b8a3d26424c7c628c03701352fbe1b4899296a723cc5b0961f16a52f761928ef3053b225418c90de84070a74101807306ea406c5ee807297d701d408c4bdd8b0635925cecfc712562d8e1268510840701cc1ba829d2c1603d4345917d291e046414c947d2349007612689ff0a220dd4b05901b06b628fc10186af003928f607a948e94430d6c69290b30179285e8308c8c93ff031c7a349f58d16472a4f4d0072766316a36dc5670a8e161c36d8ffa927324e45ee49e1a00e4ecc5ce498d8a8e161c641893981ea1a2ca4743ab86aa0eaa479d0072766317245fc3cb08c63222446c579131921ae07a868b2642472a14ec073053a1ca4396886b20ca0642435c729250e21aa14ec073111a0dd407a90490d320a7414d833705ea425a446c0730b0622343a392870cc63c74327865919112236039816b10d70dd407a868b2666202608b8119038b00dc069416b86ea0934985414383961dc2039c16b038a050c039943522c107160a191cd00e715240a1816b038a01cc22dd435101101ce0b5814300e607142329435205d071622d8d4d028601cc232902480e7050c03981c510131cdc6a441c580e6116c0e2816a8f7b4ecc05c83a08eb70d4c32c93b301721e2c3c894e30f8a1ee492f40738286116c03981910caf1ca483241918e6e35a2039c16b028601cca1a81908c8302341204191a706403a039c16b0286116c039836d0ace1ca41b989391176406c67b8b8906964ecc05c878b0f223f3c3dc845d036606c46d780d702b20f64a4789d50de616bc31186bd0c8e4b52039c16b0286116c1b685670e520dcc49c88bb2036475c5c48cf70c82401c098875b02a21e2c3c791491f9e1e1c22e81b3036236bc06b815907b22754646837306b20e6c189819100ea0bd4039464186da159c803878b1f9e06c40ac95a708ba36ba288c35b018e005cac1940e88d302d40598b3a88b71cb40a1442385223edc9f7414388b632c42a48142838b50d46a6414388b62ba40a1845b038a292c2378d4885134f0c5b741c582d6) (q (ReplayFast.packedGroup 6 0xad400686eb00e623cc34285470fa61f2447c46858a8e223c18d8685102623e63ae93948dd70ad400680730dd523d69d0881a8dd71bac479c50b0a8e258c9ca422d845a40fa375c6eb14a9223e1b595d08dd7151c37593c10f9a1f4c3e4939511e654045bd46eb8dd61a1444748f3818e1ed4257488f86d615941c388650e2619a461d85830e9651ec49b46eba72a204c342cfd5054a0d7461d81dd063e0b743669528856b119415a40fd8c8e03f215ac00d0a8e01cc342850b272a206c3b490cb145e00342a380730d0a142c9ca881b0ed2432c4098fd51c6e003403986850a160e1c2c182b50a8e142c9ca881b0ed2432c409950116a11a161b5854714aa1a14375846319d21e7cb0986591a9e56d463e416b8aba031c1b0816a84bf0d0c0ea825f065e0b02375c3870b061d2c2ce8ceb06d615942a383432a5a19a49b8879e8d0b33ac4148b7a82bb1ea40a940fd849a0df41b08ff501820ab419f829501fa244a01ac37d131d003601a92b3006a00342328a5e801b00d4006815c80db223c45a85bb00da431486c400d88ca01cc03f8547092e0dcc5008fc706b6003463b415d806a057428584650aca151c2c388132a0227ba0aec07300fd00d601a86850dd605742318d2082bb4e0c039835b0b0626fc0ae48998a16414a0aec54702b91bae44c80732b5e151c37548998d0a00d43ba425d81e209723bac58306e61dd241fccd129063192342d5af006a151c03990750d0a20fc28585871132204c5b08d211faa270244cd0750a8e142c2c388130f1a118c5c390071f8e33d241fc4631abd1a160399075006a151c3428497107e118c5e9483f8a8e142c2c388130f1a125c2318b17200e3f1c5e246858d0a118c68946858eba1a12407cb1f16f11d7623191c48d0b41d42a385871022204c3c68fd50d0a2fc44e08b128d0b21847e79233273e0564373888f08c625aa12ec37d037a06dc29a80eb015a058c05e8fdd022600e40d141a98072046a0b5d3a5035205040b581cd1fa24aba0b5c0ef0112045201ac16b203e01cc01a816b0d0a3454691854704b91a1634280f11132551429a91a5201a048405e868d80c20462342c3752c160c4c00e854720ea1a1428585871022204c40a8fcf1faa1e1c346936502be4d140c780d717d51a362a3868c8d0b41d434288131faa007441f416bab5e05aa15ad5b50e9623e20b5c54700e605ac15a86eb9a2a097624b8bd482d700d403993830a8e41d412e850b0b0e20543c3816b02ba151c83a850b0b0e204c7ea868d892e572212ed0750a8e097428f86858a8e160c2c38fc5126e28840d7c0ef035d147e40983819faa20fa12ed0750b0656d47e28587102a1e1c0b5c0c7281e04b41b9960b062627e408d4035806a01cc12e8b5f27062e2483a854702d62dec28584970b0e259c585425d806a01cc12e868d0a8e4cbc483858710261e3480380f10702147c126902119a61a141ae9403039d1a369c1825c8b0b1a34aa2425d806a151c03990750b0a241c2c388130f1a1bac12e8c688dd71e342a38d15092e2d4c40745858b0a520437588130f1a151c0b5892911e51baea4088130f1a151c24b816b125227822c2c07302d6252a24bc3712af10b3637586d6856b2f5c65480991a2d0a7e5a28b7b01322c620e2d3831a2905760ae8c00806b151c0398035053e0ad40e2429f8a8e252ca4088130f1a27a4494851e806b01cc01a829f056b4e0c5af429f853e4e0c691429f8aca151c9c18907050b4ac42c340358a8e01cc01a81c5838a2df45a380991635071658c83712af22dea01ac07320ea00d4600807320ea00d42a3815d998e358404cc36d2af100d62a38035013252045f9409990261e348038bd501322f1a01ac54706e255e465d8d1513360714a5a83ab06aa21943cc8813092e4e7c97992330366161c6758fd90be219b40ad815d01be0a140bd81770f221e543e2946110be0ad41668227006a1d720e2c78d1fb2345404cc31d24ed01ce04c8ae90b0a0264039829f0389207e2a49360838b24640e244b5a0ca235c3a841c591ea160c0e28585009612d404c80730506198c3a88f1d20ca284c237881e91eb01cc25a81c501320a0c34e88d7103f012c6a68c7312ea207c5f341c580e623d425a81c50b0a02642c188ff0ea241946a6836b13ba31cc2a493611a91277603980991fca005c29748ff838a0264039877111ae353463984b506d607142c2809900e6160c5f38cd5111b1f2c9e744b58b0a4ad20e2c09916de02642c28073053e02640e284b500e61d3c80f854b009627ec5d08fbd06d645345f444b58b0a0714025809900e628cc62f888d0e52161425a488d96aa152c992878d1026407c4468bca8e9f0d1c2a5856706d22cc42c3905d11fe46e21ddd007199107162c2809900e6071414fc7290b6e15e498083bb1a0907160e288f500e5071603981c5229a2b6a0e2c09917ce0dc42c281c50b061c2c3a7856500e602642a4888d1022206c7e788610ed206cc0d8939f0e26035c0ac86e70cd20a7c5ee9201062634144428b6e838b0714039809911ae3532446c56713ba161a0e2c1c500e640a42a4856501321614446858717ce27765b78b311a09223640880730132277243bc1d50ca23cba2c2c073203e161444680991a9211bc5d347318e6235222c2c88d013201cc2c28d4d0d3228f443b458580e6) (ReplayFast.packedGroup 6 0x97628f87cd0eba0974649885d0f264ce459f475d86ce23dc47d8ce887031d7428a85470ac6142c2c388111f9e40dc409878d0f5e408c1c047af8a8e158c285858710361da43d78b4506ce23ec5a847af8a8e158c285858710261e3480384fd19311d7603f92b90a2a151c4038cbb06ce47c4220909d16f51bae2b1850b0b0e20447e7903710361da41b393c11145147e2a3878d1faa4a444b544e397621d3c59f429f86b20f7c18e91d8838b11940e2800d00e6147c375851f09c60714039800d053e142c2a385630b0e204c7ea851520c2118c632429f979e31842b3906108c60a7a342c9eb2766285228fcfc709c50a3e1bc828f2a99138e0e2800d00e61a1428f84e30dd71bac2a385630a16161c4098fd52b523cea375d5a914a9138e27186eb038a1a1428f800d0b064e4c2a389071225138e2a386eb0ac6142c2c388131faa0714342851f001a3cec34385630a16161c40887fd11fe2f5407a904902be115437383cf09c51bae0e286850a3e01cc68a429f90ba1f2414f451f801a01cc2c1851f0b0250d43e386632be6148478695a91425147e00688f906b6003428f86eb212e1a6407a904905ea0a62375c88708c6151c2b1850b0b0e204c7ea93470132485228fc073001a2614443875d0a8e147c2c34685838a01cc34285470dd6158c285858710261e347ea8c4f23511bae5ac83cb18c11a160e2854700e60034a1a86850a16158c2c388131faa1e34375846317091bae80389bb262d1a16231880e856b4184585429f8a8e0ad42c341c5838a3f940e2854700e60a7c3428d150ac6142c2c388131472151c37580c70f6a1ebc28587f508fa158c03985830a421d4471484392b291fd628a800c8d0b0a7c0e280731a2a1a1400647af979a026464f46858a2a151c28585630b0e204c7ea82a506ba1a141ef8b5f0ee33f543c687ae8d0b151c34289c1194a02645e943df83ba0d74625824f06fe0a94a3f81e903ce0b2c33093e707be4642342cb3d01322c3a28ac37f2bf50bae2318b42853f3f1c0e2425d9972270459f41c5801a151c03981c504ba0a7c17585630a16161c4088fcf14721dc451f801701ae03c49a2907885d701cc52a8ccd0ee2005c84d8d08853f2e743868a5501ae158c285858710223f3c9a29023140109760e2800d0a8e01cc14f825d0ac6142c2c388130f1a23d42a3850b0ac6161c409878d10223f3c17580d701e24d1491842eb9faa1e3412682592bd61fd45a489c1107d0a7e0e2800d06b233e47fc82eb2091097695c8a54838b01cc14f81c504ba2414006837f0ffd09763428d14838b0a7c0e2825d0a292056330911284bb0c4c84c800c838b003403981c504b90a7e039829f102a3454482c9051471244e5dd8099191d241e2a385630a16161c4098fd5120e02642318ca4920f52ec5e949058a16160cada83630a4225f247fcbd50132329a40ac073001a205447cd435237520562c180c71a4a253a342c58314aa031c6928fc50a42199c4d98f10853f00342a38073053e07142b1850b0b0e204c3c68685102a23d64f29007144d20562a385630a16161c4098fd50f1a20544f189c1286a28b240ad33913dd1fd699c94bb16b91a1614f93830a2b151c2b1850b0b0e204c3c68cd326722d7a0e2c1c514a90a7e12e829f0a29197e58b9007178914562a385630a16161c409878d07032c648038bc6853f151c2b1850b0b0e20543c3809911323264098829e84bb09744c285470b0e118c15ac907286a471212ec8130f1a3f645bd40fd84a6197a006c46500e6003415a838101fa151c6b085630a16161c408881b1f9e1da481b8a5f0a2a09746004515ab5e2eac90f8bb881fb151c1b085150ac6142c2c388111026206c7e787f50ed240dc07e86852792294c24d93c11419126e152831f03ba0b6c24d92888d0b23cc34286eb818e0d84a6f81a101d604fc7e88c4a8d0b4f045cd40fd8a2a151c2b1850b0b0e20447e7903710263f5434286eb140628c41a194bb0e0e03f452e46eb8ee228fc07893348d0b14542a385630a16161c4088fcf206e206c3b4868514620ca447d46858d0a23ec1b395b5260a32da342d5af1791145652a80c70d0a1bac28a8ced0f6a354c9ac881b0ed223cc9e08c3c91e7031c18f81dd1fe225241278691010e081c95646eb930e26f40788a3e8d0b56bc83a451591f61f4c3e48343062e151c82e93590a2a354c0b58d2e8703119415a8b89056a003403983811ac2151c2b1850b0b0e204c3c682b52766323227ec5630a1623d42c34381870235842a385630a16161c4088fcf206e13f4152868516363f8c5a346858a8e158c2858587102620447e7903709fa0a941ae86851fc6151c2b1850b09fa331a342cfff177113f62c3881b0ed20d9c9e08b890b0e204c3c682a506ba0d1c7dd905d025a0c4c16d81dd18890e0627e85470702158c285858710261e3434288f310223f3c81b88f9120a118c37548f99636401c5e448f394624ce44f846eb8d1633d499c8b868d0b326c99c8b468703151c6768b7d070232f480389bd0f2a217ca5d90291abd13f62a383670702158c28584fc870333b4a238b7c856b119400682b507021a142a3850b272a206c3b4836b279e2862342c00d0702151c285939510263f5483082b50702151c24b95af17510e0615a800d00e61a141c087cc8d0b0dac9e78c7e856b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51a4534445b95fa2b2c21ac55325210eee17e917e85bf0b7c00b800d0e76341216fc00d045a116c00b41d9886a401a054c5cd03b1005e16f801707764f2403980a9045a160c01287511a850eee054800d00e60eec03f8d050a16158c6708803062e2e321ddc01705be02b41dd40a9845a005c2c082df0f020d6c3e383bb054a0c744a280a9102a550c8f643bb801a14ba1d7c59f0b39005e2358017001a01cc1dd83af17c22f2c2a48be5037e204c40d8fd50ed2519447b8ba11fca2eba1d7c46b001a01cc6a08549075e55e2235c22d05be005c1bf831d2c150ebe1b48d04802f1524039800d05be0eec6a0846b037e2044409881b1f9e3f543b4851f28ca125c5df8bcb17424a2c47b83af17be005c5d74497837e20447e7822d001a160c9c9849688d735042a481bf10263f544088fcf17ce02649a280d71a9232c4a32870d18e50eee0068073077635042a4846a8b6f16dc5a5813716cd16de098813319b11676340888a877750d411642df801a2dbc2a48073001a08b46a081bf05be0eec2db88130b3a204c7ea8c731fce35222dbc3bb05be0094116459d854a0f7c1ae877085bf1524039800d05be3504235c1bf10223f3c235451f97ca40dc6814497a06e026464e446b9a0a40dc5f342df8a9200340398d41037e0b7c40943bb8a9201cc00686eb1a8108b6116875c875f25cc23789fa845b152424b800d045a01cc28f83bb08d6003439881bf102221844098fd51a920ebca32853318be32747f2800d0e5911ae1dd822d0ee90eee039800d045a125c28f8731037e2044430881308d63f543c68d49075e519429983bb193a3f9462f446b801a08b403984970a3e1cc40df88131faa1e3440888610b061d1c8d78d49075e519462392e508d5147e03f8d3f270633fc44d901f1959125e2a4800d045a1cc4006859d0a3d08b62a4865f001a353439185b7001a01cc1b58565070e160c3a58d410a16125c0df8693209a204c40d86e70cd23f543b48be721960d24a94958906fa338482e86cd0c8e0d7c15283130d6a0b74a55822d24251c8e00687231a991d760068d4c8e9f219c3b18fec8e4716dc391800d1f8e3412396c03520b11c8e00680731a82125c5f3837d1a0a21d429745b7801a1d843918387001a16dc039800d0e4635046a683490a160dac2b2905e8e4700343b0872289bf137c3c547238cbe003428f86eb1a0a2dbc0df892910250eee1dd8b548dd706fc409878d142d197e006872d1a99167624b8be68a3f01cc0068d4089fb0c5c1a18388838b00fc8f0418b862e062a0c8c43f0872247a006c191038a0c0c00644df8ffa3fb217dc78b05f61e3a0c8c191038a00342329383205d064600681c5032213f4181800d204e0034039894d02be142c2b3835b06f21ca42be901d0e4645841ce86e706da0c4c26f8feb12aa455a27ec191038a00342c18d9100e600344a687290a8e409c23184fd0f3222ec3c68b85200e33ca27ec72927160db480e9160832307140c8443582624a0a0c8c19100190e061aa865904961ef20e2c1c50ebe0032072d267013e0cdc17a8296815b03ac05680e503e21fec0e68335018602f4330929485f71fdc21a42b581e645f20e2c00d00e6071212ec253101107160e28583124211949c19024838b25c40e2858312421ca497041c5a01e160c49087291176160c49087290a8e1cb45c48cf7200e04c41b995f70f1e47342328787204a22649858313066e0e6a0dfc563294d00362a38073038a0e1c00682b52b5201fc28585630b0e206c3b488131faa160c12e81bf0ea240748319214837f09740e28387001a0ad41c285831102151c03995a900fe142c2b1858710361da44098fd5004a38dc47d8367242a53cc18281be84bb071400682b50a8e01cc12e95a900fe142c2b1858710361da481182fb20c60e0217dd02300e656a403f850b0ac6161c40d876910263f5401284fd215200d465a42b584ba07140068547056a158c28585871022204c7e78fd5206e57242a3850b0ac6161c4088fcf206e0e1c2c182fb0ea240749268bb685f70d8428585630b0e20447e790370dd60bec5db42b584ba07141c3800d00e6160c28f859d0ea2407415a8c7e8b3b01cc00681c504ba147c63f8bf3056a19641b4838323e257ec2ce451f80fe031c2318d5d06fe138e0fe893d0d0e1adc37b86f11842166a1c0ccc508de288a175c31f29d10ad69108cba84bb09740e2800d0a8e01cc15a838116f6158c28585871026206c7ea876909c6407c17544e3a43e2cea1c0c2b5070a252ca4088130f1a151c45f95fb13d10ad62a3838116f6158c28585871022204c7e78fd5206e0ad21c0c74f07023594a4043818e9e0f2c5d142eba0c22cba151c5812a3e1a2407882a3060a464212ec073001a07141c0854704ba158c28585871022204c40d8fcf0ed240dc271835d0a8e3f54ac486472a521b3423183870b061d4480e851f176a0bac1ef82a50ee1147e1a4836727820e349278c4289c7151c2b1850b0b0e204c40d876910223f3c81b878d08c6197c8118c9706ce23ec679425d801a01cc0e284e300fe03cc8c8838507024ae412e835d070e160c440875d2782147c606816902c60bdc41d475d8a8e1f347ea92912a022de2271c38100fe4ae412e85470b06138c152835d070e1d442cc81e90a3e1f347ea877125222de228fc8f71ab9) (ReplayFast.packedGroup 6 0x118c562473d8e7a29ec53b8a8106ce207a39ec73d037e4f2484541bf837e204c40d8fd50ed2418c5e99465173d1cf65fe873d17a9003603989dd001a2be24eec0731a81276e00b8ae293a30d542b3934d2372161c808805288cb4aec1898464939b1f34831499b802e2bda4b2ca611fce29da41dc65106a620ea33bd5d70ced255e00b8ac8900703a422944ad802e2be2232c35d12ca200a14fc3490a9206ae28290e0823b0f64a518d290855014e029811d0331052e0c1817d2239012e2d59556804b009416f8abe804b266cad4899b08ca12b416f89cd0f0203e4889804b004a0d5c93482a5063a0a7c0d591b30296255a4e6c78101f2444ca6f866092af158caf985490b0e204c9408a72895b12b416f89d8895b266c232838511061ca425682df004a2732256c31d12ad07960f284ac939b2c0c54f93c314e515162a28ae688cb11944e4c2df159d26fe6c89492937b005c567499b933611941169383159d267611691d6933708b489589d8931f0d1477646eb8a961baa232d5af08c91a5e16f8aac88cb1a5c517869708ca33824c3ce3719c111be237846515cd1a5e1c385830d2e0e1c2c19493004a526a3e2c735002e29ca34bcd91004a2482159c557069602e434b906110a621743e2879305651a5e32c80b90d2e41824c2c35b238d25c6394837f28de36424b5c74704c1259e1959550918f0df44634963929e374a4aaca11041a01a422a494f87fa10242058dd4929b3c346d081811c9d252e7258e3d02f635da49ec06f02e120e68e7883891eb2e9447a8bc28113023c04480228dc71764371866491f323e46ad4929818a4fb248fca05060d2466003814c9227180422a4907a87a3f12482c68b0b65039e0739332914b0dc47e78861242e48cc06b8159264252a44524113a1c6479408948ff863a0a9416a862d26b617fc45a48f98a1a34c247ac1d5172d227644e8cf0917f141c9fc48a586f63f0a3f1c7e3062119161288644914723847c6489dab3a310244dc37f207e484c98c87268393093c95741c7838e07243e2489987b242b4485488b869e0d545334439844e10e49524887aab203cc524917d22de45c243ac1cb23e6046a435c99d22324a72420c65920c24f2c42d483f9216146c29b85391a7a165241dc66b10e103961b987410d120394390475d81de4c52235c745235d02de2358aff0eba02da40ac3211d7d203e125875a8ebb1d1445d8373203620f4333815114e62afc7ef8e5302762bca396c6b90d764844856446b95fe02dc396846b159e1d7457447ff8ab2130a3aed02915060a0c3ae872f115e0e923fac24d06f64c2a235cae908d62b3a3e3c35510811c962b9873f06fe43ac39282b90de21bdc33d86bd1842016a235caff016e1cb43fa87c70ffe0dac397846b133e2a0a3ffcaad12b227623facaff016e1cb494787c706d6154c3978a730dd74a7c32386ea8f8f0adc58347bd83ba3fc45ec94a512911d7e1b594448e5b2bfc05b875f0e591ebe2ab8fbc8ebf2ba43af8ace8eeb0cdc129941e8ebf2a7c3af9631160e3d0c4ec475f8ebe2ba23b8c3b310a51d7e567875f153d1d8681a90470d791d7e1a2925b0eba0dac397906110a6217c3b4838d06265594541475dac622c1a399c35f277204fc05e81a68e5b2ba405b8aff0e5a2ab454f8acf0d6a1cc63978b068e5b2ba400a8aad159e2a7c32c945714e51ad62a986b48e47284406b952a8e1b4f6c96146eb868e3b6c1c784410f9a1e3432f469388ae115421983dd0d211a0616587268cbf1554364459d81e6045a28fc51b294511ae5678a732942276222dca69158e04ec55841db83b62b3a05bcaff15d2116c58180b70cc6193c76d40b795d22c0c05b846713b102de471928f016e2b9c5758a6b0e5611ac552851f270629f228fc72b25ea2194434878d0f3a22949bc446ba51e29ac4718aeb24b6558c53e40b7960602dc9c18a82816f1694394846b251e041c28f8a730ada193c1aa89c122d613cc429885d016e22747e787932466485c05094f08a3f1694394846b0c9e4a3c4718a75155e27048b5836d10a621740578fcf0f2653c408b80d7036615ac57d90f515ea04ec7e38ac088d74a3c471925b15062c1cab18a7288b7116c567873916050b8e789833d05c5116e2358acf0a3e2bf4572845b10be1da447b93931551147e28f8ae8823b0474002451f88d62b3c28f85530b3a197c340869315562a7435ac3672a151a4e6aa836715591a0692d8a828cbf4ae4581834925da217c3b488f72b5e29e22cecb0306d2355228fcae916060d24976885d10be1e4c3b488f7092e167428f8a79139a52744cf8a648b3b570c4ec451f892e119c81189c8892f0da4677446b892e11ac28f8b0115a22bac582834925da217c3b488f7155e33bc1b48a8524b61fcc435451f8a3e2b3a2c0c57b2055147e58184970a3d14be9d281cd252e008a235c46b16022b445758a75160a2704a34885f13b61da447b8aaf24b64bdc542446b892e2c0c297851f08d62b1228fc51f15d114be2978acb158a29a44e083cb10a62a4c430858114f6496c9988aa327e62b222c0c8612b6e4bd4551452f86d60d2428f8ae514d6155c9b08a950a5e29f492d9331154a2b8c2b487328a5f0d242b68733154a56dc3e592f68a3f0dac6aa450b86d640f224bc49715a21ce458244978e561cbc566446b93a2)) (q (ReplayFast.packedGroup 6 0x4bc00e8ae9160e2a7c1a78908825f026400283751036037e00b814915d22c1c1269571075629ca002c053002e2afc06f809900a6005c4958a8f000a2a7c070c9852b25037e40d8053002e1cd45568ae9160e22bc539888b07563f3c43084d3242e4bcc9cf83b10b0e038406f866f0cda1ba432a812e800b001400b80992b6a031ca07812d157e10a45794149802e2ba45838a73153e151c4444099937a005c04c8ae880e701cc25640999036005c04c9513153d02660a492b9013201cc00b8af9002e2ba40298017157e005c0b58a9f24422ab20b5c14906fe05ac06384e282d7206c00b8149133622bc5398add0a1e0a820a4c285002e2b3c00b8ae900a6005c0d581490a662af20a4c1ab002e1cd40a4881b068622ac1138533261e05ac42942278686206c00b8fcd2b6e1f2c9a48463062a2a320d5c0170e6a0524029881b00e6089c55c8349035605ac7368a90844f005c0a48283103601cc11388a90aed089e0a481ab10360d0c00b8735153e05ac73641ab8fea05220b5c4d3076615920a4c05300e6005c113814915d62bec5578ad115821ad42878aa115ea11740b58ade8293005c113881b00a606ac56289571562143c1a78ac70a122a4c39d81488a13005c562816b08ba2b0a0d5c0170e6a089c029881b00e606ac5528ab515c60d0c47f850f21c22a54570850902d62b4a0d5c22700a601cc00b869703562ae435a93a315324afc22e8aed02d62b5a0d5c81b044e1a5c00b873500a623fc2858a91069206ac22e8ab702d62aca285c0170e6a206c34b88ff0686438454f822700a601cc4d4816b126d0a1600b8b06844f206c1b68017044e2bac56886eb14e9089e40d85490ace005c1138ac512ae29a41d584d30509089e285854900a601cc00b8aa714da233c5a682268a17152440d83490a15151e3828546903756bc40d49a980e6005c2c195f30a421d2c3338fdf1f61206e00b8a828e473f3c43092a3242e1c8c979454bab7e18ba150c3690a961424150909113a1142e870881b0a15269ea2a8d56844f1d7c9d182270d91266e343857d03fa239432286b70c4618ba4c7d5a917b52636835931a893f153c24f483b8e5620ea4abc07312ad241e1b48388919f01cc4ed47378e6e4152418c55129f912be25789068b5327fc5b1445988b246621b6c36906d90ebe2d483ae8e6b152405b4005856200120e4c0bf039115de39a8830874b15dc46740a98e5e0e92017c02f015125e61e58d2692cb03d408947e78fce425a4a4d5cd1eed1f9e19b89488b0f159c3f3858692a326ec78e494981ea49922a3c5670a8e02e4b12491d9a1a0ed467d46df8bb21b7a409c36719dd15962b2881284bf0c5412f49098e76418247fc345243e438440dc4d30f95204e1b5905c893f1b5495f907f093d0db61b8836d19512046979866912111f4e4d387c68e77196442984d307611c163c584d39f9e218426992328d0b0dfc188464ba07204f22b1d01f14450ace12582b28a8b4cc403f450fab824b9a282c36706d62d1a214c50518b10e8e90f8a09131d0cc61e58d04853f322c63a428fa03e2ea20f5cc7b27a234ea0b0c74b1f3901b63428a4480a7014c1588fe50009014e158800500a625e44ce8053056200144bc806c82934adc562406d80e601b416f814924ea2ba41e593c914e50526039829f20ea01b42a4858710261e349e482df0e7501b602982b1000a25e402982df05620014141829f0d3a01ccaf98549150641d42c38b0710260dc47ea904d03d617c454f835307621c14198864b0b8a0e8a029c29f05be46cc2a488ab02c2204c40d8fd50ed2252403689dd00a626d49488a9480db151415880050b06254416f91b30a920a7c455816110263f544088fcf12920c742a2835f054a1ff42b18073056200142c18db1051e094c0a488ff00da148448e86e7097a1a449648159276201bc9c084290a1e2b522a2c2df23661524455816110263f543c6854511121f4a4a4ca7d20c229da455c2df00e62b8c231899a82c3158c039816087430d441d091d080db0a941ab806c903f0d449fc47e7aaaa204a3e9ca951fce29aa3e4c3f51f55101e2038ef684433e0c1108dc68f8b371cacd8f828e7b02344c6452d85aa26a2287c52d0a12143a0f1c1e329311cee4448ae88a2b018c04a446f8552016a04cc2df01322c0a232c7e708de274a181c1e329222522084c10910490a7e158901f000906fe34881a0800b3f1c00241618b0e471404cc46315d1014e9878ae6804b39046c6400593921cec002400d8d0e1152002c9c905be003434b8025150600140298b070a920d249d1875f279256243e28ae908821b22029c4cb2be657c2002c515001a158c2658697004a001416f881f159e0d9c04c8a8300a629c48e2846480a70d9c2b195f10a0a15241a488f71f72490c3e693d503621e34198805314d50266567881f279202640b0829f15e105861b395f10a0a490c570409986ce158c8458a7f069258f2002c00d0ac61a5c012873d0132207c0df836706920e3c3e587cd0fa63f3c3c68fd50f924b9c18193d5036203840b0896511560014538496586ce0d241c787d30f924b9c3e6878d0a924d84198805314c50c0e4b28a80837f207c5348a9307962b1204cc3030a9202640df473d85be1cf440fc9d70e6e2b3239ec73d06da277414f93c915e2207c54b49dd959a) (q (ReplayFast.packedGroup 6 0x23ca151c2a307772484a4d42a3944e1ef414283170a12016415682a506260dfc3fa868905464e6c46b92db0b760cdc1dd47f58a920a141d889710fe90eee152868904024e6c90688d707760a640e085e08f7b224c14283170a12289c1898059055a1d446c888f30a921ef42a3836926c2154c50448f3854a4a241ae81dd11e61b348ec949711151ef618b850906261ef4aac47f58d6a28223dec89302d2058c3de87f50a911ef60e588f30f7a222a51ec62904890b461688324836725ac0af8936836317542ed86bc8143282444583cb0a9100ae1aa89c1130645ac429802b1f9e071c0d880a1036528b66c887510f65237eaeb910890971adc85286bc8f6718cc5168f188cf30cd4a6740838802020a000c6bf0cf21bb4000884b0f66237a4d7c193284517162b5815f135d0b3631c86bf0b8a0b32002c005287128de0028b7091f3001447c40b7800a02da519c0051a15238600288e094630014af14a2d800a50ea515c00517f51d36002874c80b3001402c4a27800a52ca50bc0052a21285600290169427001454d4a0d800a2eca239c00508e528260028d46940b00145234479800a11e223bc00508ed280e0028aee93ff00145bb49fd800a34424fdc0051ab527e60028b1493ef00145f149ed800a2f0a4f4c00517a1278e0028aca93c3001468049dd800a33724edc0051575275e0028ce293a7001467349d1800a333a4e4c00515f9270e0028a6e937b001457f49a9800a2e924cec00518e126460028c6292d700145454963800a30e24abc0051829253e0028c04926f00145cb490d800a3072484c00516b5240e0028b8291ff00145b548f5800a2d3a476c00513d923560028c30919f001459348b3800a30aa454c005187d22560028ca2912700146b147d7800a34723cbc00519851e2619288950ac2391234bc51d09890a06003801305023f02299c53319a51a3e6218739183d16f621582eb084d013eabe804f16d222cc1ac86990e9216e62c18ee28a5f03dc46a444f8e5e2e22175c51d2449013e91480a3009e0d8417587d72c6a014a175cc9506f6013c1b0824d0f1248a4051844f05d61984033817105560cfa175c20106f60bac002804f125614bc063844f00fe02dcabe86690b721fcc2de868f0d2e0d0c18b897311262fa42338bfe8d2f48a406b86971a422f5c68394bb0f2e4d1234bcfcd17a91a3e6698cf706d63f345e28cef177d16f651c85bd14623f344fb45bd92e628022dcc0052bc6295a297c7291a8a160a253c74924c21d1a227c00506f6080402787892452028c4af82eb06c2031cabe86ef190e4cc425385b904824e9ca65852f089e113428089230dce578c34b45b9809e0dec1b0824d208255f40f085bc894f013c1b0837b049a4104abe88a92c6a16f2027d22901ea013a0e7c5730b2a129c2c9404f96d2073c1ac804f0e5240742c1426f8e722e12027c259245255f40e7835906ba09d413782010db6090411e940b16d2013c18985b928ce1f3419345b9970a27bc124c46716dd013e5af8249213e00fc02186db08920804476862b009e1d2448780df06c6199c2c18e86809f15cc34785b90596013c2ac945c809f037c1b18667119e39747418d851cb23a142e3804e91db427c01f80430402174c226869904921d242b885930ab2037c1b188cf1cba3a0c73b87db1cb11b6e05181112731077e1b5872f1321073e91480a32afa09341bd81df0fae09e4b1a8041039e0334abb86da8faf197402941dfaafa48a4100824d01ea028cadd9575213e4e643eb81df22aa174412048b3849a563c7fa47e58ade556407987e50b25221e2ba88871165233e0a883630cce39ca459c5932b521d220c8c1330aa2141c23e856b05f606444b048af9206444a455c55501660e4a454c5d122a9085e7a58dc1042e3d82451c8a3163a02d459148a3816202cc601489d80ca0f92445c005170122264108881888e13a240dc55b27711fd632895308e77072c08d4735800a2432203c963129e101c2008fa48e0b001447a46eb800a227236cc0051a611b16002896a8d2f00145158a3714b227f4527872f0cdf270c9cf466d800a228a2c3c74925b9160e2c187390e5e35a22c1cd1f0e56348a2bbc46717cd159e0028c408acb25c44904549800a3212124c7510491151e0028bf88a671ce4679450f8ad65632285c00500b2295a284c00519e1138e63c86510c9e31b2269c72f1ab112b600288b288cb119c6a6446398ca1964681445d8ca2193c62f4429800a358c2338d4687670d9c9fd945e8763001466043ab8d8a122a156c00514ad09860028260849300141248a36854300146b34285800a346a116c3610459014e126837b2082073c029422da5e21a2c029c37b055a4012002c005045a44ac14289d8802f04940a9400580a6005c0298005054223b44cd86d88543014c002805305422a7c56789d927a22ba218ac2cb11010b7e19092d925790a860298017050a50d4232428580a60012113c603061906aeaf08c5e80a7014c4ce416b80c205c2029c05305be46ca029d43500a505268719245034504bea2b8cc681bf116c0398cca81331a2c48280f51e4901ce098813716ad014e2c18970803b25cc5f64005802e2ba400b800508c62c0a002c005286a0262002c073013200141ba801d1036160c3a3946b01bd00760298017157e001400b80991036) (ReplayFast.packedGroup 6 0x5544197875b1411161612683591821097605b855710ba1e4c803850881e303c43e1858504b91316190923f2ac244d421084c50e9a293a390c7c5247a53fa0a1c0e702263f1c1bd88770e420e5c3a08143114d1c8643b80e71f8e1c8494388a7816e142444994e70a9121de07381130e524a1c4de88598e524194b03855706420c4c7e385090ace151c4fd897d12ce4daa3e1c37b01e2468c17996208f7730d436a8c16858307c4073402b86e200aa0f8c1931f8e05440f88ce5197e2bca0f8c19302a202dc0d9c1331c85039e0d981f10e8a1ca4a1b925b02260c841898fc706f6039c2d4923b130a129c33180af018604b410f8265053e03d4975911f058219a497988651faa261c382d4bb185a21dc63942c1a012115214fc66319ee311414f88a7191909965e38b9917521a44453421f8dc633cc6a48c4319121964830821f10b2216c3e187b905820cbc13246e3869e0d4c62d4453a9764afc69d40e7a4b62e245a88b19170a0d3c5b7864f0aa621c433480e701ea42c440441f1836650dc08983211f8e51ac9438b3b03e225945958b8517122d44395905683db07b4871803b023508562dd809a83e30dec988839e836706cca35888a836706cc34e90490e8d050e12688ff19f2410460882ab02860a5a0d9c89302260c847e381f102b255142f682150b52261451080b711c2199c2a481b313da057c62e89d283670564aa28f33036631744b1421582b255144e189f902be114a0f8c1131f8e1eec0f880d7111602dc62e82150bda28844708667095e14847584215816e0c842d48fc7130a0bcc14c86b1023201849d88a2111c2199c2578521042a39ec4ab813711a9114e62e89fe83e3044c1cb914706423f1c22985ed111616a44c28a21054223840f845ed841203b43f141f183e215242f689dd03aa22ca0f8ce2d1d3e03b40f886668bdb196496988531f9e06d43828e9d1c5a3a7c07681f10dc5114e179890482271f9c089809e866b276c50988771391087e67981d51911044e7e3837b212e0cd4184829306b2080408983410e5219a44768a050e8a1d0c22985ed043a087c79184190842205a2f6c6690e52425c19a835906f628143a2874324b60c2c0ac829f0bda43e4270445386f60c24100845314bb2974328864f180529766a48659180d114e92d837b06120804b0584531676302452e8b8a88a7496c1bd83090402582c5548b990ae2046408b8809006e029c229900920da150c4384aa9965a0f2c617421f9ec23cbc10f8f7c940b281482494ec940b425c1ac8fc706f60cd418482930402044c394960b0d62233c4a7d43f1d7123fe1bd9292919f253c46783cb116522a64a7896b119e255ca7388a891db1abc33147e386f61f8a05ac0b5140a02e447640b5816a02c447f42e58c024c720fdd04705c906ae2fa81fa81bf11a40d580b116a901ce06f80731691294e679813114a52a9e0998a9285b70c8c16d4aa58ab242da551cdcb1dc92a860998cfc953b33ec3978d349537090417a824685130a2463940018bf2000254cc61f237d2a5e85690f28faf199c0a889c7077e39c2121c1e304850bf628b918105fa4a123cbc797112a0dbc3eb479786d60d9c3cb49d785462484a9a49998266275a1a2c3450e5e26641c6466d924219b254ac55115270d1c330d5df12a503163a692ce817f02fc06286612ab10b8e1ae82e304f524a61ae892903ce0b8e1718276925f0c7c4974a91860a462c3934a8d850a4a3c5af402b8e560d54279802a833719ac97a90f92a32066c432402b8ada00aa545ceb51bd605cc7404a858636347a540ca7f07e6379253fc7c908120fc46ef47c9881a102c3e44a7d8266260a53dcd871d2206147454a798a6e47da46cc32511b129de53a832491b30a7446c4a7586ba50aa340c37f0d011e260a8878894e316ec46c4a6f97ce34145b78bef1a7529ae74a8a6b1b4129b61f183dd0a4529ae0b98e4e8b9f3a4c0b98e4c8b9b3a5c0b98e508b97173476085cb1d7917362e785cd1df913ce2b684f294d33e4c21f8e2285d70bac8184a6789d257a2532cff32a09252e1b48a628303252c532817303023a42532cd9d02ee361a491cb5f0b8a345241fc83f1245298e1a4947894c31ce45fe4a5d8aae21c252cc5392355295e29c919a927724ec81b4a4f825a260a3e9c5570f961f4c3e648db9126293c52d8b85251e2ff464488db206e1e647ea90611a91294e679813716e5293ead78a5a89370d7424d470d86d61c32524c35f2472206c3c088912225291e2ab9446948b072c6104a3f9f0e1a9c7c14887808646223f2d5a90db24e0c34e87490fca221a514d0351451272e2ba86e08fcb1f942ca402b8c9e00aa30cc36928824f52166c72f06920dac2b4831b13261dfca9689cb059a1862513c72b25151d3e2b4874f258525f62a481d50a1123ce2a387bb82d2222a131c3510f76098a3fad5492ab51f6646c8d8702fe38f2012c7d9004a06140c18d748fb3362c75781811c7d1ef65fe864f17cd0a7e14f86510cb2352a36ec65116651a463278651174113862708be48b2f2ce432c8b6c8af71d149334169a6620ddc2cb816302d220dc0b18169016e1f6436e8691281e15ec8858521211a0c74344469182d21b7405b87d901f21a44344c521095e23844be466d8e9619b2151c9bd144e0c4c14283170a12016415682a30aca)))) (q (q (ReplayFast.packedGroup 6 0x33cc5a88abf19c20d5467295030f2a217c0c8845f138226cc66b8729077906d61b181b50b6626820dacce111c2114c1b18cf3036a316c3f98813193106d62998363266226cc0da93d12b520efa229cabf08a62d4206acabf19ca2384333816927ee2d440a8815906aa04cc2d4874326fe03542c286ff1c9e18ec24789b3117e0c4c04f448f912e13c42ed848e8b5333cc9c18a2f02d22d4467b872b092906d60da8cf719e61cac2c2836319ee0dac2d44585957e33940b48b510af7054472a41b599ee33cc3958749036a26840b4938316a228bc24ad46919c106d6679872b157e3394283847d0ad223840af85710af65654217897709ba0f3c24a80d7036a1e7443490c925e515ee1b88799271512566729595085e4222234c36b06ce33dc9838c9883670d8c1b48ce50a9e06cc5178fbd08d2316a0d9c36306d2064c67288e102a22afca8289930f160c4c24a81b32c62559467b449586c60d24470849524b626841b4857b2c624d5467b95b7245d15ee470849524b626842d98362892b0d8c64c849519e60d9c2c2449586c63394470857b19320d9c8318a630f9a124c24a94671dae0bac76945ed856e33da2d9c3690b5333cc2c2ccef19c111a61b1819319ca23840a88abf08d254142298c990f1a58c43e6935527822da43dd457b86c615ec470446988d22afa0d9cc9906c6238462d81b316a221440578ce1108214cc00a93548af70adc9aa41b399ca06cc55f446986c633942a788e10266114c549872926aa1bfc87582b91cc9114e67283632a0a1e5442f8cf30a662704670433599e61b546ab432f8ada26b218cc17713590c1648489e10796264216fc34906a62642160d11300ce1e0215dc2bb13a20d1c47a42bb86860d3448440b5820e02d214fc0550f5606aa05ac469016a2672149c43312be21ea132cd950fea390a129c1310162390c8ba8e0684170804190837b013e4af416f833725321d1a0f8ce630d4e39920f7c29f016d07b611d8632828729fc3e48a811bb903c6046923481cf055cafc8c7281cb0dd407380e50e52027c1cf82f505810396072875301e1044e2d1897e81e307b40a1837501ce03c40f7839905ea4b04089824d04a603d440441ef8d3a0c647e380e706ea039413280ed066e0d6447f92c104160bd437e85a3166a18b40f781f1052615c488f81170dc231420f8c69f03e20aec7c086a71f090b0619b92c083e33cc479640f183e203c20a1c0f103e20394078855703da03b492d81431aba35a45fe837126d62c0a0a1c14301c903c608980ed01ca496c07386e716322e249cf88651faa4afc5ba82c1170a205475f80f116550b06072811301da039c373925b16322e249cf88651faa0d3c9768b6e83db044c07680e501ce1b9c16081ed17124e7c4328fd5257e43d45ba41ed858207b407680e70dce0c14432939f065e21743c98995160d0cbe4e08d4c860b03947ea90f508a603b2160c1ed022603b4072925b1f8e2c645868557060a0b040988a82860b039492d869d0f7a4c5a160c85d0f260674057917283db039408980ed06ea496c07386e71f8e43d433382c1064205441828f290e8a07b48724305934e2e12160cebf1ad22ff43378d56853f054484642658096450212ed39f2aaa219210fcf810d463e22089c0e5247602bc930812d06ea582c189892b0b521d947e3821f125616a407287650cc60d6c7e391c701da496c07386e704ca0a7c4e2870481db039492d80e70dce3f1c076811304ba2d445e3835b125616a48e392e9130e271414f425d81da03947e3876516a1044e07683751f8e1ca480d8b5081db039492d8fc701da2f1a078c0e705ea0c840728fc706ea3ca43a2811303da43d439085950c0a24fc37e84210b46469a076c0e70dce09747e380e506ea03c417a80ed058233dc9cf88651faa49ec06b8295066e15ec7f38cf285830974076825901ca3f1c3a196310cc6254212ec0ed04b2039c07882f501ca0dd43738fc70e520e7c19b8297052a19a406b82c104ba58c433189bb1db50b062b6837124f21c5212ecfc719ed03b67e380ed049a316a076c0e701e20bd407640f181ca496c0738fc71ff2027c75f87290e862f1c62d8cf719e61b9c431939e81cb03c419a80e506320b047e3825d060a4a1c44585570a92159c150854712fa26f41b8832e860b3f1c284425d94120cd439480f101ca0974262888b0542558c2a340f1866a039c1ba80f12ad60c1212ec85310c21ca407280e70dce0dd412e8337060a0a849cf8546860b5514182962084bb214c430833501ca039c3738fc706ea0e64078825d12064e7c4fc4335866a039c1ba960b05ea2412262d0610a910cd60728fc70d8903962c2809f01ca1614073928706ea406c37c86f706323f1c19a89bd10b2222a19ac2f5111622a439091e5127e18cc89c85d108420cd47bd84c5095d161607387170b0a0bd42d9458581ce1c5c3f3431986420dd41cc833726a10b061ba831307320cdc9a88fc70a1226f418c856681db0dd496040e781da039a0a1c7451079044e1ba814281db0b048d88113064203d408b811918a203b434685ec828715ec3a286b9066e165435d85d1052e1474105863081cf039c0c98113137a03c47e381430a12039c4ca878b1f9e151c15083712466485c0ac80d70fc6044c190831301ce155c7e385090ace16142a4897d065f) (q (ReplayFast.packedGroup 6 0xdac47d87cb10c20c5c2b68973273e26b40ac86e709b601fa054c0a918d6098c5ed832d1a6a066c67d8d2706d614cc1a240a9865a34d40cd8cfb08d202a465582c7139902a61968d35033633ec23480a91482098c5ed86d9251e2d941ce824d1ffe0ccc1ae957104950e76432879920590e161bd9020858f349c0548a410db24a3c5b2832d1a6a066c67d84692a01098e05495af1481092e3e58bf519ad02a60548b65065a34d40cd8cfb08d2161469340a9865a34d40cd8cfb08d21b640548bdb203e32ac69392fb133e31aa054c19b015233ea0cdc6d9058e34cc0cd927d16c9066e1638d3303360cb469a86d9049631ac2358bdb0cea32ac4198d268497349c0cd80b10aae1b641638d330cb20e145ed9389203e15646558d2b0496098c0998adc870b0b1c69986d904b2155c3a2819b065a34d499288330f1632ac7e783750d16485c35d86b901ae17445928664858f0cb469a872b03360b1c5ed816916ca51a469342c7865a34d4395819b0db251b46558375070a558c1268b652ae2156c8d288531ff2349c16394bb19ad0e1663586510d3a4b3a0cdca4103360394655419b8db20e743948a41070a1f945ed832d1a6a256c97a819b10ca2d947ea928f18d64184693439d94820e140728cab14821f945ed832d1a6a256c36c92dd03362d921c2c373065a34d436c8d330e8a0394655836f2036460c4418b6518d6335c4078d26865b1b642bd85a919f61d0c1968a410fca34cc43581ce865b0e14635839d065a34ca1cec5a911710cb619686d90b5233ec9748b650af64ebc06b905b0cd21c0c3a98caa865b1b642d48cfb25d22d942ab832d070a31ac058865107410e162bd86d90b5233ec9fb8743286e0e141ac82f7073916a62bd86d90b521ca439f8d330fca29046938cef27a251a41b38c6b16ca1fcc65545a99a4e16a452085b308ce34ca2d9d37d0af516a6ad4857b8af6177c67d457b8b6615ec63586d925d22d942d485c28bbf15ec6358d270cb2154c5ed86d906d24d846999631002a32aca2b8b648b67349c5ed86d90e7e1d0c699849719f515ee36c857b16ca16cc15b8d328b8750d4699457b97b61b6494792e90af633ea2d9cd270b66119c52045b38db2238c67d87390b6516a6693880b0b5116ce2e185b3131d170e4bc8c6a8b671b6447185c30b6634ca2e1c6d92c621cfc6558add0b86540469345c38f3256ac8328d2c8b6733ec1b48cef1a4d16a680e8caa8b0b0d1c3af93768af702a4520453b8a0e04cca9195028a671cbc18990610d6a214cab28caa89e314dc29d448f830202da09dc48f1386276c09d8a02891f28dc4cc88f488d30e1c3858a9c8153349c1b4848f0db211a4693895b12b202a2247ccef1a6511a615b8d3488a70dac1a243b38792177c1e34283a8d2282212fd55d200226e20cdc55710761cac0cd41b38d3a0a0c1f3820f0c5208047088e050bde07e43d588270b8645ec70190d51c15056e2ad8851034a532c02f90ce826b03644d080d511c205a409a815102b611a45ba415b82d2041c09b845281b3035436a80d911c211a493e8b74826b123c57940d981aa3f7c1b1836901aa0d0c4708317091e262c0d9846916ea1b3c36989b3076632d4b188d5909a615b447d952d0e1a26b43e587cd0cd217c40ad8fcf0f6e1f0437692171086212406b8f8f01b208b49908639026a31ec12f87ba891f1b5406a43b392b20eca234c1b313662bcc08380d511c2064c2ab8131200e05443c58fcf091e0d8c3a284691ab213c465a84531342485c06b867313e9114e235845289e311a46ac88e101aa06cc4d98af3091e0d8c2ab90070f163f3c1b790db134211ac63d880f1a7511a647080d5036626cc5798469091f20a41d9cd590e7e41920d9c1b3076611a6a1a8362876734ec06a834f03662384b188cb507662dd4a4e878b1f9e517cb1989a0876723849749633016e0d8c4d08317076506ce69d80d511c2356405b81b30dca11a41b184d312e64f444d0899f18f511a693e88e0836702dc2a9810701aa23840c98829016604c4803815106c61e2c7e7887f134211ac0da40ed996a0f0469d40d581da1ca447092dd157e05446728b510266035447080ed0dfe1ca42ca8ce103662684b19935506c611ac9c184538c9606d60688df68367339409981911c9e26cc28d8cd7206a57b2076c0d511c203b493e8b5111c20354076874519ca15ec55f40ed81da56bc1b180d5134206cc5a880ed11c24a3c62d898710be1da40da921f193106d647080d5002a33dc9478c5b06d233844c38771068903b65178abf01aa238407689a1036a11ac80f8ce118b64bec64c41b5957e03b44d088e10ae20354672854f06c60d2423481b516a204cc3308fbd193240a462d41b5957e0d8c07689a111c2407c64c90630f9a3f544998361130d03b647080d501da0d8c0d98b510bda256464c822d18b64f4467040ed99ca49f4a1a8b5119ee0d54a8183710f16171467089b308c24d0466b40d591c233cc0da80d5134203b4517845316a22afc24a872b19ee1ca41aa8ce52a061e2c7e78753193256ac83289b288a706d4470835b0ab6498407693e9283e06d447092e919ee03544d080ed145e33cca368c9906ea498491d803f02a6048c1ad824d067d03b60da80d5134233cc470845325d24a3c67b86e319c213cc0768c9888a723840da80d51342) (ReplayFast.packedGroup 6 0xa94321863106ae0c7416a46098c121d1e1d48fc70c8709443a54609863e157a25ac4b51df20fa478144b587fe0fcc77a41e5896a07942afc8bb20ca275a0f2c7b3075212d43a8874706ae25145fb8f2b0c8618242af82a503ca11ba3d9c7b31f8e1d423d9c2610f6512d618e831f14590ea62ad855d1f8e116429383a912421d2c7bd4161854611642938160870743dc17b944c860b0dec07a89050d164ccc104917d0d290aeead7850a84a3094480f830505460e0c2a384b50576222c14280b71f421f343c69603132a274a44acf551f410c16128830507071ca41c18260860b094428584b5257202dc80f888b060a0a8c1aa854704fb580c4fd4251854626f444a888b04a209f400285570a1225c4a23427d8aae27a41d4827c912b56bc05b888b0aae0ab426f828507620d9c49343158262137a13ec9e3112a2744afb89fc84a326fc12882850a920ec444589111411094614283b112e2222c2ab836706ba0dfc3bf909d0c8e02bc13e932d04a20c5245cc40d00f2063a459c1430092101a1c1c38328dd04ee333813b02a239ea454cf6f1ee60fbc6e348a780d61bda0aec24d06f63f940ae44cf9dae133c76a47318e622b3a06cc9a101b20efa452ccfd18322d541aa87d8912f2d5c1a28b5490f73b9c1fa8d9690ef3b2c8db43eb9b360fac6cc486b807e427a434cd9f07e6366a431c3e91bc1216608394072982550242ad5bb1ae10fb677e8f0707da3c5a424d1a12111210e00383c88c73102c1fe8db88beb102c6e342878c7206ac2fa8287229d13c627895a08037457422485a3003511ce84184729077181c226931307c91c5661b8b2d0b8a30f21c0c7151b2d01b61c08a19140221fc3cc878d00da23144f7483380f601e44b548278a360f648db477980ee02da1c9c0dd021e0e4c3bc85292be90e065268a1b13e20e045124803813a01e46b547f59496196450c47f3949627bc528925d14311f9e50087e588c22f9a3f1cd4d0cb232323ecc51300fa57fa3e4cdb1063e50b23e3c9f71352215450647c5a82254123e1c35506a62cea3e0c963118224da3dec54713f623044de446f859611ba3dbca1d20411eae2898d0c8f4b1b347eb87ba8f3b0cecab48a1c87ef0fdc7818f0b07d63be23bac3ff04223bda30ac6151e15100e01e83b287ef1dd41fb84031de91dd678083ed1ded1dc6a348d1e8ecb3ab4836461b8ae2200a05ec0bd227518561fe8f6a87cf159c4be8eb881030f9c040447987ce186a239c3e708e511de1f38478880b0f9c23b43b987ce0ee21e9c3e707a50f461f383d081531014054450d8c2a02a2201c403015101ee03d80a888db11b40544401880202a21ffc3ff0151102e20580a8881b143405443f987f202a21fbc3f701510fd61fa80a887e70fcc05443f187e202a21f7c3ef01510fb61f680a887d70fac05443e987d202a2204c40d0151084620480a8830f0c6c0c3400184220002256c16909590a061b082808a9709343ba445b8596152a039c07308b501762fd805c85fb15bc17e475b87fe472216dc35705b506fe9138a2881070d7c0df40298052020a3a6c093147914be297958a835701540d542fb8a9a0bea21cc55308710f5e2ab87c683ff15b4452405d80ba0f5c0ff47418e5e353239bc31b18591c163978cc68d23156c42880391fb90c662b6855702960c64a134013802624621fec3fd0151144e28980a88bd7050c1ce851b0a2e0f122f1c06726190986130889289c309341ac8375067d118623080a880f301e405444b98d221382254c19311e5012625487050bc617ac0248119055901262f18049206215c4855840f0b1d12a691284b9095247bc11485e30bd640c42078174897340c420791ef0452178c2f584b902e91c1638280b68e4338d40858dbe8e0b47bc11487051da11c567ae817b1d451c36448908c8e0b178c2f595412062103c38281851dad1c1638285e30bd6501a382d031081e47bc11485e30bd64234b1788911b0d1c0e1ce844d0d751bde30086f191020f92376ca390dc70c5c51746d981520a74192809d15451b4e046808700450856030821482eb423405b4025804a05d43ec45cd8b9a368a367c00b0026026a346c68d16c105de3528f62804b00946e6817702f635ea35acd89030a05e4753469f8c1e180c1ce442d954602a2203c407085a02a21fdc3fb1a290eae225888109460eaa22fc45f015119be3558f5e83b335245c28cf30aaa19bc0ec468d8266343a33dcd5702662e1233aca85188505d60ba817d02f235fa163c2c71db119ce21081ec8cdf0c5c68f46618126310a31dc36d2b6118164688e0c8bdf08e431945ed82ae35242efcedb0d4e3b622e1cedb0d423b72019c0331db516ce0998d0c8b53112c08c4585a33e244c315457b8906131a0cbc55511d6065a299c007001625740b843798bb641f2130c69d1b221a7439482610e521cdc1bc888284cb0d6495e84df026201640c981070ace01dc13244df80b2142226dd54f227d11a6098813318a510ae6ac86d519ed0fee2838d0c876b401c0989250875f297c3978a3880fb01f405441438856050c054402f8d7e00ba1d0ca69087a38821cec42707f602a21a2c3b501510cb626f9502858f1a8c76e42b9aaea4c2207ec0fd27d1098e39f85730e4a0ebc8759409015e0ae4378867b213a1af402d831325ad092e18f87a48337))) (q (ReplayFast.packedGroup 6 0x343439c8d5684b7096c6b644bf8bf217c42fb8f52869717542e885d30c4a189c2cf834b0b0e224c6a4846114b61b241fe843d08020fa478284bf0476379c6f8858b02321d7437b44bf9126118452d843d07d23c141a286f5232a12fc6ab46f588020ff46f38df10dea162c44481188d93175476946619b320fd477a45d988023682229c6a108a5161e2c3862708be0d2c2eb85d1141219843288c73271a4a3c6108b6f015e4e142ab835517ce1764682948d0d911766313845f1412198432885d918e519862e88eda8bb3161c2e886250b42167c07288e30d36170a2c3c62708be11b452544f388c61a847b684011b85114e7b683e91ee10d4e1378b5c869718942e985d10baa3b6c3548d49087a1bfc77e401b854a4ae41ae837f0ae6046c08b8db128fe017c00d81e903ce077434082cb1fa2226c13892050912509200dc27b06ba36c4127811b022e017c39292b911c60dfc2b98fef1e260b8c2ed85d900721f2404d800f1bea43f400d8c5720e603861638c428037046c08b805f013609ec00d858b20e61a3c771401b907e164c00d9073058e198200ac0151ac2161c1a580e508a64e0c2ad925501c231bc62a8ba318920d3c279434ba5d64f24401855e81c3161c072855b24aa114c9c1835301c224ac1a54807a1aa4c0c225839c81c3083c070435399b62f04649835309e50d2e5ca8c29182630341a584f28b0f114c34e80150b0d114e6ae845324fa3452229d2dd0e522be42ad925518fe114c403831b10ae157c61d8d41015e4ed44208cba88a700542ad925518fe35842298d40900b11341ce46f3812654fa00ac6f30ab649544028015259d200e0d785228de700546ae42a98de60aa222ec40908ba411c7d747e38a9e2332321c6431ba20fd42048f9b224e3e7a2cbc5971b321ece1ff8d9e8b2f10242cb47759b020fcc6be47479c9a10246bb46fb8df610041ff8dce8dbb1b746cb470d9dca10fc70446fb9b9210247c846dd88023b92321cdd108023e5a31cc5cf07ea13bc781459788023be22afc55b0e6507566698c670292307c14e832503aa3ce2234cc670cb23412231cda11df60fbc782445d8802102c7d343b7876e3e8c1fa8dd8876f100443143a1866a394a19dca6908820e8218cc5971676194c36e426388ba118a0f2c40f24360ecc1f241e388d22cea0b3c1e5014a157c1c3855903c6162c832833b013a0c7c1d48a87063212d42c182390c3e059c170901504c50ea604e831f09da13bc032913f012e484c01d833323b10cee1d484f706750ea61c38741060711841d741e38752079405b80a50ab2078c81a827f209e489c54383b7129a0c7c3fa864b1005078e99883a903ca02942af83870ab2165416a84f5013a08cc18f83030d6219dc0f185950d620a948cf89172a5e1be483386848607027418f884d298a4f641bd8303052d16ceafc8a188abf02940f280b70ab20ea42af8fc70b66162c31c9035209e489c54383b7129a0c4c18f87ab114a110470746399dee144c51a846119f918562308d048b6741947e3855f03ca156419d85830ec23b4a2afcfc71a0a07942ac80a5068a118451a4535988a1cbc60f44f98e82341227bc4011b4d0cee77f9047150e3c640b7c4091b4d029605281e50ab205bc0fd858b20ca3f1c05b83a90a7212d418c84f71dea0fd46cc81670676391c27c85278b662d7a27cc74102ae1b6c84444f783ca05bc2c5855903f6029418c84b520ca3f1c05b83a908020fa46cd81671c920cec782843d0e822a8444b433b82de02940f2855903f612d42c5802d152d059e0f28559075214d429b93c522a22694868831f0472059c280901511d10c6677f83e91e1102960f2855902de162c8328fc7016e0ea415284ed09de13dc900830d24262844199833b0632046c08c80af0146029494481dd0d9a09e432385271d363bcc0bc8da686330cec19981fb05ce08cc8ec8b8f21a21b3400c84f9022e202405782790c8e0c64293d4e309f7113c5af44f983f6113408886bb224217b227bc16f03ca162c8328fc70a6e0c7c27b806524fe454404d8037022e113439680f50b0607b449491eb127e198c52e8f1c89ef0c7c0b781e50ab207ec2c590651f8e0464226872d0b0618cc18cceff07fe3c620b7c16f1dad098ea9791d90c620ccc119903e82df07942ac81fb016e144c0b78d3a83f7489c543811a82df07949988559016e144c5f681fb02ce05bc2ca87291f8e0ea42a1853505aa1eac5ba8369068e0f2c18c8c7b1ab2098c1258a4506fe535a12ec1110e1907ee0f28fc7266215641d485390a6a14dc27c84fb0dce1be448b92d109ee11340fd80d71f8e245c2ca8729016e15642a182d50a4e1acc12e812d026606045f6811124f6055c6a6425d816e157c3d5835513063bdc21e8bcb04ba35322afd2cb068e06643c687950f9a217c1c6831b0abe097447e8c4504961f8a2afcbed17ce144c1a28ef68a4f2e2493d8b1889ef3f1c48b85950ab2213408c86b1150e0b5227ac63909573da42008dbc85ab1dd430a41e58a16079429c853525a20ea416a8609142212ac128874b0c8512aeaed84f511690b563a382d50c1207941d488bb20ca1af4b1689210abe12ac37d86f305ea074402d85dd127e233a255c5350a6e13dc29384ab09690b5630482d50c8722ec83289211dc50b561d4864305aa1bec30188b485ab) (q (ReplayFast.packedGroup 6 0x189411d86290c3e371c10583f508023dcc7b78ca11512246a0d6c72f10961aec32386692a4256220a6c93120e504ee40c80072311042e1538105807a04ea065c08d02750286508935d08a901763458c8080b3421c2bf8276802700d4009805d137a0c5402c81071c8615540a68123014213841d8907b0faa151a050c05900ba26f426f888b020e094c2a4405d802624ac02e80590e6a0d6c083855d1a4a43a4a09954080bb01740098429045a0ec406e892b073205a40838e2f298e365202ec4a90025002600480070209004e0658013020e10a4050810b00ba0024082c0370ff50176214805d0a5a032c11d8565109606b42148107014200d4009805d0a5a032c0d983b1021608bc11d82350d7653743a590b9020a15f489d843321a6381c76c8eb91d8a3b749b18ed283672cdc34590b3066e32020d6c6af1dc5042e085805d019626f404588f90a4a3b5a085c429184a0eea02ec0350852041c05082a3137a004c2ae80cb00b20c943e48547020e552402e850b00fd017608384cb08fe14642608095104a14540328e311d8e3b9c06e805c8197041c01a8059137a0a8c21480a101960c943e48d9700ee255c486893702160d0c1b489070f821f2c28c8fcf035a0e02065c0cb08c22822065d541020e01642148629280e032c0fa884b0851032e123824105da080410382f32259004e0099541002601642b18429137a00d408383150a5a0c94721814d003241ec345957d2c39004e02c8563085226f401a8107062a14b41928e43029a0064009888b227e0ae483d868b2afa032c2a480b103650ae64de8107062a016472182b9195d158e4de8555062a390a2aac039007e501a296c2a31da1142e0b5815f1d1513d601a8a2a89b700d42a34399873202dc03b892b0acd05ee0868e1902f63802256c10b1c550e6605b807900ee48ec930803f020e0d6c0b4837325d6147428d807f07320c8418e86670f7642fc5cc847382be3a621e9c47307a50d4670a843f1df90d364578780864f56bc511430588be11b452d42bb87fa3dba141d04f09e9099652b80e525a2245a12fc6b305a9095e4a485ad18e5089e1a581a2841717d47bd41a3833a089c315419d8c660d2c801402b8056296c0ce8a0106e20ab405b87451176292c2aa8193145e4dac0988a5524b229441df866702a2097c2428647087a1ae435e8e730baa16ba0cec2ad0056296c3a288bb06aa292c2aa81930aea4fdc2359331013e056440a8a1914aa02dc18980b9145e282c3f9813109d60674206807d285e1e3a015c35514961554327872b25da214c430802b10e2082c3958a5527e6068a015c02b0cd6068a105d3311401068e2b18a00805700ac5254195aa961c2209dc043023503fe13d8a1881ef03dc3fd40b5950e43ba056c07d1b2900d605a8035286a00d49c182ad02d2222c4498261050500d680f80b50f0204ec05a8251076202b415680ff032a278497d8035132106564b880b481ff02d44b8813b016a09440568195137a4f243ae855d01fe03e40e681a3055a0a8c19387d10efa035cac88687015e043c03a80790c521adc0fa8a9a832b04ec05a8251015a0c1205ac2bb04ca082c25682bb0a5a09941a882570a1605a444582ad016e02d406884df062a4cc41a681950f16218426d86290d921af4334872907620a8403f85692991136e15683150a4a01e447c8dfb09b635ba132c257057605a444582ad04ca095c28583e7057605a412b82ad21c6491405b80b5062a37e21a8c2570a160d4425692df07cd14b612b8a3305590d461a88549095b0aec0b4825711160ab4132c265016d0d4605b82bb02d2095c44583510c8e0ab405884ad0f221ee496a82bb04160ec2256c88b062a58a215dc2a1137a095c142850b0a120aec414888a85770a1412b82ad027600d42a48f431411095e80f93830f2e24844de813b015a222c1428a470576142209dc2572b5e0ab4256813a860b12b4156413b8276095cad782ad04a228c216fc2ab123d04eead7850b02d204ea12bc25705be04ee998813a84af3f1c12b42df82d2095ead780a083fb0dc42e240a18a1619b46128841013350d456c81fd0e6a1a1c2be8c2506fe0b7c050835f013218fc36440998d0e15f4a6a862912f6026412b89a3267d02860fe837f28de1ca405042dfa86a094434388630d6e40541bf857d29aa51bc39481fd0e6a30941af897b067a14b418981fd0e6a0b14a1a82df184a215c18289bd04fa1f1a431c1fd0e6a1a1c2be943504a20d7c31fcdb1060a18fc12bc25727de461a162d435050904ee4708521058a04ea22cc119269e1c0a162c4af137907f6612852108b20dfc34e943504a2266c0fe946f058a031c0df85ad142911661c38251018e3094290899b03fa06fc22c85ad1411001646b800490af4cc4ad488418a161a244de47dd88ee1f741dc483f8a0e2942419c5590a3a12cc25084b11815200e1ab83231f9207745c7912124e11f26156809d1066365a3aec7c905761d723e4c9350ebb02dc0b483250eba3b423b9c3bf1de11d760b4829c8df70c9437d46eb92421d2c37595988e4b0e743b98142862b0c5444546f7ab7655d40b846f58222113435b85ec8d931adc019889288db11b42308d488c4f019489f45f981a2192c70943f998b6194c67043eb8c9e34ea054c3eb01520fe477a45d39dd2365c0548ee48b0f) (ReplayFast.packedGroup 6 0x198c14980c68cd701ac37842938cda097c15987490cd6045c08c8037113a139414994ac8cdb09dc12f82b3018e19341ea866b023222741f78343016e200c0a8866d1c9a0ffc723466d94a6117c2db466b81de1bc21f7c065113a026c4408c2284bf0fbc12f866b04ee1804154466b87de0b5212fc25f07df40c42ed916d1fee19b433583ef072e3c4c33143ef9fee19ac81a831d07dd19ae359866a8cdb492c7fb81748cd7101c1a690348c9b0414888463f968a29f465a462ba15a0ff2312d19511de04621a6c31d03650aa6154834c84af09ec12b4295852a3b4c21e8eda81cf09ec0734425a80e16ca054c425015101261228049048d0d3677b83e91e0100161a6800484cb099400241e583ca001200dc01b0009005600a80048abf157c002461f90660012201c4030009186e3b2800489e313c40024609909200122fbc827000917d630d80048be721dc00245eb8f4a00122e2c99f000916f634880048337066c00245ad8ffe00122cac5eb0009164e857800487670ecc0024591a11200122c7caa50009056e0ad80048b1b2a5c00242eb85d600122c5d2cd0009162649a80048b0339a400243bd877a00122beca59000915e653c80048aeb295c0024573939600122b8ca49000915be40d8004856f0adc002452f8a5e00122b3c6970009073e0e780048acb245400245638b7a00122aec8d30009156e44c80048ab32054002451f8a3e00122aac99700091526974800488d711ac00245478ea60012296c96d0009149697f80048a4321b4002451dac66001228dc90b0009146641e800489d713ac0024517a4fa0012288d6310009142e48780048a1350dc00244f5ab160012270c8e30009137ea28800489b73f5c00244d1a4c20012262d3890009130675f8004895f4b8c00244a9a296001223fd239000911b691d80048853496400243fda28600121f8d29d00090fbe954800487cf49b400243d5a51e00121e8c84d00090eee42880048763205c0024399a14200121c6d0f500090e2e855800487031b8400243758ade00121adc58900090d0e28b8004867b147400243378a360012197c57100090c762ac8004862b1cfc00243078ae60012182c57500090bf63a2800485db1d0c00242d38b2a0012162c59300090aee2c780048573163400242b38b160012156c55b00090aa61f883fd1de90a9e3378f668547102c7d742a1a2360e7214bc67113190a560838eb91da6365479e8ec4850b04141ce4281800a498418e89c684c3055c2db42519cde0cec2db42098dca035200bc54107aa005a0edc29d03b5004e002855b06c20694002801306c209341bd87a90b01004e1048012836741b400241ada1e600120d4d2dd0009069e975800482bb00141b0929a802700141b0855b00260692063c46d060a292a062d02b0009004e027800500260324815401380260c9400283610ab6069c060824d06f6410414b8295001e112418683070556057444f806b05fa457438e83d50b21004e0028361049a498491d8375250e03040649163018a55ec840800f0892004c8ae831105561342062c361049a30447fc4013800a156c2b786ef0a81001600981ad04a200143624013802626f444582510366004c002826111160a144c1401386fe09440628013055a031c15080e51256582ca078511050256d4169833d05461be45fb88470d0a06a485f42a384a223844de8521095e3de2150c251137a0014130875111420a8433388e10a4212bc7d842a180260ab4ada80c4850b0014449864f141109f63518f8a84ef18cc1a5862a84a7193432881d684a33f1c0d6c1ad000a1d42062c005018902a60548d9d1e020fbc77b41cda08a46f20d6c00504c23b8a0b0c063108d02663978349065d00d69b4941b0d7900160b08fc7000a06b40098161055a03941d880990a920dcc394901b111600d450b8509101e28220d6c005006a004c0b082ad01ca0ec450b8099035a222c2848a09056615220d6c16101320d6c49591c707cd001600282c4813306b4a9c8013055a06b404c95b504a106b60d68fc702c106b60b081ad0e5216920d6c035002605840d6854711160ab407283b10cfe155c05b82a10a12401c3c58fcf10c2485c97980d70cd2232c22a41b3826214220d6c35906e6004c15682590d3a582c92a80c7125656d40d0811b050202dc29b91510cce238434483d907063854783841d00063bf20b0c285000b0e1c1518349035a001405b827d09b5001650481ad070e058415082a3069200d4002838d0f9a3f5400982ad013206cc2ae857908fe15042198687263e073443984c483670e1c15181ad069205841508035000a0e343e6878d00260ab4445877f26f2191c057811b1096464c0ab8a08835b0d241c382a302c20a8401a872920ca1ef20b0c3870e161d2c49081610d761af4334864705460d241b5838d284254b20b0c161070e1c2c1a4801312420dac15682a3071a1f2c7e7886109b6485c97980d70cd2273c22a4161870e1c2c1a4801312421d2c1b582ad0d3a06b40b082a307161f2c43081b3014a094c7b983e1224e18c415d85d11ef63b3c35c425387d20fd47b791931b8d06ce265801307b210147b987eb0fc20f442f985f70e1d06b61c381ad016d05864908629063e18240b0951b05522a620d6c2a10e5e0d2427a874b05461bac1c58f670f961f344308fd5035a))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc90d8a6b016d089e30988211b6640c490d8bad1b5a3c9c6c1831d09621284197844b1bde15046b9933d088a1e8414f8dec82bb00dc84f815d2215012e032803d009507b61ad851883cb348c43f8bd483c343f4192414b865e052c26f81fa83bb13fc68a414b85aa0aa40a581d58c0209da0a5c2d5016e0b4c35881b322fa035c07a82b5055a0d3417e872907e207542898bed16ea35642b687ab06da052c44a41d585a61acc255857505a61ac42c980650c0247ec61381a70db6095a0a0cb21273a306a04cc0991631048e2fe8276824329845ea40bd80ea102454540b583b61bea056c0650969003e01f8a4302a500060008119022e115403280370096003c319834b0b09012e8cb81e4801f000408c835b08ae045c0538037037a02b40698455023201941ad8457022e029c01b8023061e026c00780b503ba078402584ef055e16d2025c45507ca148c0258838816b0d6c05a400f8232045c01b845500ca026c1ad8457014e008c1878121001e02d69c687270cfe1d22007c235001d02b60de800108aa0464032835b08ae045c053803700460c3c2af80bd248e454409081412636148c2da85e5016a003e173830c800303a4091800f015a000425a81bd006602dc159810705d604141d981a30222034c0c984d10ade005405e88db1536098c0ea40018002076608291888003003c0ce80bd04ee180c31980e901ea048c056835b08a214fc07982b3037a1ca4000831903b202bc08880d309e608fc0208d49047a0c4c1918263226e26da0ecc15708a63522000c00f033a02f413b86030c6603a409180ad06b6114429f80b71f6e06f42318f1b022248dc0f686d303b2049c11385230cee132c170826104a2396c72b80011d05089e13b85ab0c660d2c15984c70c6a18bc16d8748834706f401981a30969069678a83f31e09068e17595f9191102b6159844b001e048c07480ef056606f49cb88a70cd6167c056800b079202f406986f5023502f61ad82b3094e185c0d240ad8566222445380ef09ca111c07980e9037a008c53380bd016e16ec0d186db008229ac32080ad14b9068e08281bd0bd9003e077835b0566003c29f8125094a299c228400fa436048c07480ef056606f40d180390222454400785ed03b307b411341a3a43603a4077811b112200fc01180d30282112c291839d033a0e92091c0e901de0acc0de822f0046076412f8345024a112c0de921b073a067413b86030246068c90c938d0621068e1ce82770b3e068a1a2c1bd01de08bc0ec80e900460d6c159829908a214fc42742998cd60f8422582938906148a12fc11104f60bac2f785ec845f002c43a41d981de03a415981bd001e008c094844b045e07643199189125e13cc11fc635076e131c19a41d982b20f5428181bd00660e7417581bf09621d5c67980b70e8e076405681310cfe2ca2117c11104f6482417584b4837315042738129037106f6149806f84be1acc037805d068640d425a41b9a31a14f40b5408586fa058c473405d8d6601bc25a825f0a4601bc05b86b305fa01741ad82b324360bac88885db22da3fdc32684b10942501c2a0863d0cca29d4376823f05e621ea037c05d04be0acc88384ef00de021488888b70016112c41b408584be0acc02e806f194212dc2778523220e06e40e48533010a443401181210af624bc36f41b984be0acc02e806f194212dc277852303721abc18a86b305fa0d6c39481bd00fd06e651d8141037106f6650860f096e55ec1e780b70c8e0564281822f06fa058c0de85a7089611ec14c80791b2a02dc04e803b01c60c4c45c87830f0a1ff47ea84dd0a5215a4a33958916c10a6605b823f00ea027401d80e3062627bc0c794670f0908fe10d956d141508be27785231942183c25b806f220e16ec37b893d218a41c4a03812920f6131c10d94dd0dbe11c4503405d80ba02da0fcc2991df9017602e829305fa1ca412f82b30d660c5433781f9096a0d0c323850309da13a4217843307c622041f09559022e04641f780af0da608bc1ea81d126361b3411f916b0aa61c0442d87e908860d145ba423fa2d62dba117c119022e00dc057864705ae034c34a822f07520d8c14c823e875333849828d3a845f154c117834517da0a641b1842b27520d241b4885327461e7c430881119210a661ff8f16847f33f46648137093d08be2a984430fd2216c866870683f3097c159829305fa1acc357866f00ba148c25a8821010a2274032830f0bce12dc12c81c9045e112c08b94dd04e641cc75c823f03f23b341ff8ec8847f1eb440090951da508be2518483094a008c369803b14ee0c32042c11901de112c33584830e7612da02ec66f05261abc35982fd04be0acc39484b500ba08bc41094dd05320214aa08a22810b2084291809d113a019404291cf0b5644fc18f86df098d08be32384b50b2e027499083e3227e532c1dd823f068608bca6e863e845f0f8ca65913f09ca0d0c508822f0752213c2de86ed0fad017612f82b305261acc33784b511020a4c359866f04be12d4035835b224601fc1f284b720d20174746815f0fcd01761ff84011b3e027402e94c48cdf0a4c359825f06b60acc90d82eb206a176c8b68ff70c9a0eec25884a1280e02dc2a0863d0cca1d1c53a89ef026228ba149c2930c9a031a149c293208a09dc25a466da2ce26c41ce4293a08a) (q (ReplayFast.packedGroup 6 0x3df215ac37d010a06ea117c043008e0eea10ace8f07e63a4a015c02b14bd070e2e882fd208a18b203ec6c10fbe070a03dc07b042a45a415f84ef10d101ee15a822f00fa01ec4ec422f856a08bc54742db8eea0b6c1fa8e7485cf0cbc22842db88121dd215ac21522d202b4913811a842b0ad416d910d006e167410a84ef09690b6e82882b4857f02b429142b5815a0e7427785228547282c118c31b147100ae01589ee815b02b419e8231067a02b404e82a31b320ad428c82fd057d0ad619e80ad013a0a8c1978d9901e24f2415a82bf8c661eca15ac33d015a02741518d990f660a8c19e80ad013a0d0c18e8051058a206430086b32b7618c4154c5d701cd08c611882a913b10a8e19e80ad016e08c405684a1096614641ad82d505460cf428c80ad057e292c04e82b5068601740d584411ad50afe05684a1096614641ad833d05aa027415f83f31b3e221ca0342d5863a44ec51d8541008632ca15fc4a1063a366c2258d710547010c15142b5867a02b406342a980f62a3a151c4a1063a46842a0429f8d16498a12fca3f188508c603e822f80f2282a0ebd1f90076039a056c33d0a3206f40f6831d04be02b425884a1096640c40828541014e08bc14f81d70462112400041d785fa075a14fd3c90eae034a0ebc0b7064a0a740eb4231816e0cf428c80ad023245a4082809b00c60f242d18343045e11548ae828504621d2438d81e11da10a162d0859f05da039434d422f89420cf418e804b0b5102b612f833d0a3208bc1428111013601940568ecb0c6502b6056809a850b0cf428c81bd068604641428625089a0982142c33d00a108be12f833d0686030c01b822f0c4a0142117c33d0a3206f4003822f06860a1441d82618d6e000212fc33d23f2041408d803b0a3206f40734253867631ca11ec65d075908de31e8664846319d422f87371a09075e818810523123bac1f98f371eb639ac9018f98833f026c93f803701cd054e8b7819f02a5070618a8d36833f06f435b417f822216420a9d19522de1aea0a4c6ad0b19049615682c480a319841f484011b7501360328ecf22dd00c619e8edb004e10840188667009a1a9c7c0404d81aa193c12f4031804e10840498337067a02dc01886bd0e520c5417e8667064a076c02680d51ec90136026928b1a1a3564414897316ea1d745f6404d802a2dec6b088291a2900c619e8503066e009c04980b700620cd4333841d1db6352402683d502a2294c028404d9a920dcc19a866719e631e409b804d20360544028c43d1ce50136394823c80630c940ed80311aae1d744d78b848063355c68f8cf3026e2ff49538015135e2de2013c031016e3b6c19b833d02360464013804d00a2054401f81c1055a00541ea875d0292049475c8a5d0972084c0af8ea123161a847544125867a05443ae9247066a11cc25c4051809a009c01880b71db60cdc19e810700a207c45298029020e397c207841b2aa63b54731882f1d7101460138051064a02060ed8ed080a30134013811b0232028c01880b71db60cdc9c184d10d4e05e42e185bb1db2094427080d2809b009c01880b71db60cdc19e808100a203c426881190d52170c0268dc705da0942078c325053d02060138119023600c405b8edb066e0cf40a8803f03820ab400a83d50eba020492383350972057c6c740818d521a846e382611b85009e0138d9480a307c45298d76809b35e46df86a714a5009e19e802701e2013408c815102a6049415683d5100d01360138031016e3b6c19b833d1c8605fc76882370bbe07c45294027841e00c405b8edb066e0cf475c804d004e07c45298e42804f17240138119020e170c2268ed500a202043b690131002075c32983b90bbe106c76941799d1205cc721404d809a046408d8031016e0cf40a8803f033e094c15181791da23b7c2ef823111920a52151c33d066e07043338eaa84c30d6c1304253867a05441ea8337002a064c0cf80b71db6041c46d92bd04c507c60838193002a13441ea88db04c501361078119023600c476d8337067a01340188edb1d7207c467982bf1c8507c60138119020e170c2268ed500a202043b6901310024cf40f88e250836397a026c20f020e054401f81c102a6049415683351d72009c12987a70ede0204026805108963a9214fc1db1b2d00c66ca8031067a05440d482fd0d3a3b6c083829f083618a419281db00523d6214fc031067a054408c811b03520d6c01f82ad04c21ada018c69d1db6041c0188d790052397c207841b1cc2398c41785631d7100c634e8edb020e0a7c35e841b006200a47694031820e36e421e85c700621f7214fcd95016e0bf434e810702e605fc7448ed100520c941798ed305d616c2130c449002d097e36a8d3a84a303d4860423d9aba355c9458fc719e506ae0d583f51b4106ae0d58f04844f0ab4add41ab8bb206aa108c30309f106ae77d832f044e08440d5823d0b1e413c823840b08ba18e405b423d975a04ec18e8541081612847d741aba062089c1088447088a08f44108bad02763c9c2058faf0962486c7a08e3b1f663d5c7da8e7d035608fe40e933c847b111c113821107c208f46508343243602dc8238e7d02e63aca11ec2a3029640c48c4804304f635c450c840b1291089e1088dd71bd217541e283c9063a001c40c8343036508462048dd7044e08446f34227844e) (ReplayFast.packedGroup 6 0x3cd449f807d0a2a00f47b741e79fca32c408381e7104a479c4b7916517cd093e0869193084210647b7807d07fa42b49168eb8808b041c03b8045034331cc34e8663020e083c1928077062606848748c73021a341414487e30f6a34ea0d0c6511b810116107869d0e920dfc19282a506ba51fcb1d82e9008a068404e850d1b7d0116107824f008a011c6ca851520e5093e127827d05c657bc021906f2792033213ec30705a207a4175922508de0b2c34084db0c0e133c03f41a18d3a083c192874906ba0964189810d067209f4168826907be159c0d08a6e84fb0964158827c86730ac4167827c85d309641bf8307056218cca6b85d70baa09f675c807d1da504360428d4909f21ca408682d3013e19cc2d5830309c2198a114c3591fdd0436042810d018e043404287290a3207ec2d0410d810a352427c8729021a292c16985190b560cdc27083e70cc60d5c2b6410d821a02146a486a50d523b6c0168edc821b02146a487292a7609f435486ab021a3df4390850b1c36113427f408589f21ca404282e904520e6c525834106710e6e28c845886831174107918b0d7a02dc41a9369280d0ce604281192a82292a114c4f905d2117439486bd010a30b419c82290642091a19cc321048908a62ee822906e6406485d42e9831a18a4616818d09f20ce43948377110605a418284eb02a202dc2db80851aee06343948339060a13ac27c83771106199c042809f2b2e0bcc314846b247a3714311861d098a14dc16982f705d21b2c02d863702d2054405b85b7220a1a743bc8a4b08ee009c3f6802d1cce1afc25f89751a761b447c743398e5206a427c818d0a4a0cdc39485190b5208d405b4323895a35e2042c4f9010a06343948525082e05b62be8590810b06342d484f90e5205b429285190222023c19b846d016e08d418280852b2d08d65b78d3b1a9a2f9c0fe8d4082db0634394850b00be13e4394816d0992027c191851702a105b627c872902da0ce404f416d89f208d4412872908ba0a7c1bb888302d90ce688082d282db13e405b872908ba1af414f86472b2e05b403f8d3b13be338211ac4f909a21b6c525818d0e5234643238339068208d41cd8b6f026a192ca71439b86b211ac7ba43398646439c19c418d89f206341f284c086730d5c1cd83391a72178491b90bd08b90f9619084f8868353ac27c42918e5214620c6c729031a0a443b08429027611ca148c18d09f21ca414885250a3216742c582f18c1a1134396429189f2063405b872914960274148845d0d7a1c0c3458d7114224da441a8c2c852313e404e8a4b0a2e0634300829107ca23bc42a4291831a18043948291089a22c435c42b98a2e0344496950685231ca4214818d0c0213e405b8a4b00f2027428b8d7101a223746bc85b711be18c42e885d70ead063639485190ec2014439484f9016e0ae429285190ec2148c2c5857d01de12d42c686830c62175c88486ad01ca14dc26091eb0a860fbc1ba83130a0601d48a882910a0205647e383730b6e0e7c2d9818d0682494c10442918e5213e415c85190a4a148c2c591710b1a1a0c05b87610afa03bc25a86310d9e29141489151022201d42eb91090d5a039429b84c123d6150c1f783130a063f1c17885b7068216cc2f58209076a1f64afc8c528b67396472e8e831cee1f6c73942b98e520cbc2d98761063a02b415c45b38e5213e42d98683013a0e74356910903561bfc1db45b3865e1aec31586b908aa0b9c85680ad0ba214fc11b84c50a46469c2f1892d21ad16a6a1a84f98b520adc27c45ad880e2eb40a145ab8e5635322d4cd490e723412267c4cf1dc109f62d4827d1f0516a635286ab1efd169e2338d04892f125c58c419d833a12d22d0c05103aa165a289c64b1c0d121e2d1953686e30344a03415b9ac22fcc5bd8d1506e2264a01cc15b007226249ec916485df144c6ac8c7b0f5629447a18d3a80271a5400942939ae21edc2d94217890e0a4a014d1c10836108475b90930bae41dc34e8029042d084e210811b083616841098eb92432506c0bc82ef126116867a2843d1e951676291814a8b0b1ac428c425384f6094a2bdc31726a915b6018852284a7385c12945638e520b4a29ecb0917260f2c5c540ef81de1642294d34f067a45b212fc0d322b640ea110c6bd0442097a27fd34f073912062408d9e88b30bf435e8459023512062408151055a046c08c8891065e06cc27f8031088e1c92240c11b03ea091c12082f30b9d07d60fa8031090113fe05b84ff02a2173a27fc2ad0186005c2e744f3882e1074210869d03b63b947758e090b823b9a274c33d0365139e25b811f0df9132e7048eeb0eb63b9208ac70302290fc61f883150d0e279c2c644c796ea343463d8d3b122232d2255ca3514962864511891113d5129e2838b7489470c5c5a841958aae065224fca0f13c9120e1b48f0e89034894203443b88761f4a229c27b08a511ce35d81b1108645ba231cd710055117617e86ba88a7252450c44438e5e300205dc8a3017510ae18a90f0829306f40a4440b9f5a0fd46f942fb8a0e0bea1f7c2ad05fa162a1f1c4810d8616b21dcc86907ea102478143b386f212d21d6c47d026625842a8896887530d54aff435b9bb610247d4434d9476033c1dd43459fa644fa143c43d1ea23e541438e38802b005403f417f8afa05fa181c6ab0d52))) (q (ReplayFast.packedGroup 6 0x83c056863302aa039454384b500fa05ce508907282ab05bc09d820f02aa3b8c83285828277146409d8173016e05bc1698ee3006a01d42918375024a140c1a983a91aad04ee0b9813b016e05bc169809f0a32567c11d852306ea04940a88a53222a0cd45438e7f07fe39ca0b9cee302de04ec0b98035054e117c1f24173810e023401a91f5024605da09dc16f1dc600d43198c4306060a9c16980ad06f205bc367815506ea04948688633096a4484331813b00ca01f40e58679228905be169841702fe05bc0868ee282df0b4c20e8ed3087e381a09dc32506e60e7c1ac866282433be421f8e10822b21140a540eb82de03aa07fc4b1276d03ae1058e9b017a37ac07586030c0217fc6da88a91bc6102c82384d9015a083c3d840eb817a37ac13b80ff1bc603ac27b8dda81ff0f3c00680ff115102f605e811508023bfa08ac3f504163a6c3b59189208e02dc003842902e6206473c40bd8802082c1ad80b7243602f207fc429208d01562fd805507a503ae8238429027500de00580370b7901266c99344806b1ca428c812101fe16741f883130e52027c39881dd009214d40ed831b1a1a348c08a861d032e2f5480f81e301d60834005808f1d6e1cec01a811a832f027c0fe81a916bd045604f8d0d07e2348c15280490d7a56bc5ea81fd151a2d7c16b93cc8093346437980930c52177435d8049022a09cc85d4049812618a402482eb0de5048618980ff016e1ca404f85830b0e0c1c092818108ea56a4090893b02be15ac491835506ca23c4196418184de2d7a07fc72901fe195c189809f0b0503fe1898729013e4cc41ba81250cae1cc42b183370a06021407f85350636348c5af8d0d17aa24742a88133273a1e2c3c78fcf0fee485c24c849d01ae14c436686ff090a065c05780b918ce472c11e85ae81ff02141898729013e0dd409286570e62158c19b850301fe2d7c686891d0aa204cc9ce878f0fee126424e85310d9a0d8c37f82a5032e4a2405c8c6681ff0c4c394809f0cae1cc42b183370af6059c2c54049880e01240a140cb930220c2023c03d008e16ec0c0405f8a460a4402ec05d018e12d415f80cb0a4602dc25991110bbe2e1402f8cf3026239341f98e4880bf0c7c30f405d818e12d415f80cb0a4602dc1ea93c9002a44440d28263097225cc4dd400d845201fc05b805d02aa08a41e7840d001a03fc29183f7047217cc02f94cb036642b4356825681ff0c7407f806f035903fe1e7800d00ba055411480ff096a2ef40f940ff801a017411481a900124f6410e400d879e01748c98229007a4f6400683c902263b8426c809700c2085202ec22b047e411c18e81ad047e1754899903104520174a03822701fd08fe1e783b8845b40c412082470d7606c471382f523a508a61e78229039e0ee2114c229039e08ae1fa83e91b3108a62ce814b015a0d2c06583c8844f06ac1fa81e784b63ae20e7c2272326052c11383f303ce08a40e78529022d073e2ce814b015a08ac75c84b10966083c24686bd0d6e0c5433481172266044c77081cf005e3932114c3f30b3a052c11384b3096202b410790311d723e047a48e63047e445a113c3cf0b3a089c2c284b4844f0f3c0f38454843b0f3c76584b483cf16740a580ad079e044428c81e7096a1acc0f9c23901cd079e2ce8519029607b418e84a10a8201bc8c984490d6d073e78f86b11e2d05b61f88315039d01c62b18071034e2c62038c52517aa2a0c0a583f1090601c44c98bed063a300444287cd0af20f5a038c52517aa2a0c0a5831306362e6404986290e9a22cc379403fa6920da4a2440259d763adc301820f02da02840f381f300e20dec01282b3082a410c882830b0cd652fa012c16d1d6e083c75d80a103e60dec11381e705fa1acc0d3802504f6408407a886b02e900961078ebb224e087405b8025063611a2012c0b70ba6094c1ec80d101a600fc2998024844f03ec99941f382da0cbc85682bb1d76083c75b816d08aa0284856893903ce0bf435980b7015a07cc0788fe501a21092078c20f03b603c403b87d683e702b4080810301f624e405b822d0d2a076c0f9822f0db2094c28f800f14e107ce85a834d0ed6094a0b6ceb71d76083c358918b0d1628440b641e79d6e3aec301820f0d7217442c6920f05a5078e18282b4834319ec581417982f236520adc1dd02b5055615f814b013904e63ac877a819b34345af89610f1634547e781e48137294c581407d80ca495a034c413007a026a013cdc5004e3ff41df4027866a3adc1078119043648fc0e680270aca09442e1405982a21eec2b08e52808b01140d682ad0db60c7416980a31fc20d5c1ac815501a2456c069800b00860104034805902e101a672181ad063a0ab416980b703c616dc32c8a6b259e00b439685b100d23a342008d8680d305cc6ca4059877a13bc0284045835a0ab436d80a300d20dcc8c180d101a60394021869f0272083201dc32f0cd900b60168804802301dc6ca8045041e041c086801121d211b41444011841e011434e807d05da0e5401d8fc706b2083c083801100b215fcacb822900c70bcc8394011841e041c65794db013a004400380cd044e13442748fca8077041c34e93df0076017c03190810342337cab381f3218600ca0d0c931195d01f62d28045841e041c34e810d064a0ac402293dd013a068412c824f03ce) (q (ReplayFast.packedGroup 6 0x56bc862817106fe0aac00c801f022e00bc40486990e2e058402f8309064a24c48a2913d029a026a00fc04b000206bcad7802706fe4314047809305da01f405b832f07020444548801f0566108420e81b90862112434083010bda177417b866322421ddc53a8788803f0004049804b004e56bc1bf832f152204440d781710556431404782ed00fa02dc1c0803f00d21064226830105ee17b4331801f05c61ddc3c4403f8002024c02580272b5e0dfc1978a91022203d40d7817105560bb42c9871706120c4c192801b0cc6108c164803f083e039a01fc04b004e0bb403e87c32b5e0dfc1978a9101ae056439490730a7a00fc60f404b80020cdc1ec861b0aea012c2fa808f12bd01360008241008201340fa4027804e029408c95af023601142dc402d9422211c85640278e9200040d795af005a05c4093837301ca009c3319045268609ac33f820d237a41cc000832f07023f1c3338c430f76087a013c001065e0e04ad7802d1f8e199c0d7817106e6049c2dd807d016e00c4031811b03de097c179839706420cfc134802700b101be508816105cd018ead780e51f8e0004018857500de024c19781af02e20dcc09383810136018c91291e50bda0d6490e409b8bbe310a031c063129d01be000809308324304173402d80fa00041978381005a024c0378fc702a200c42bc857504ca213c04481c90bea4b3c52e91e5083205ca046c157046901be000802d0126198c822924901ca3cfc37e9343005e04447e383590002024c3ce95670cf20c42016c07d00020cbc1c08119023601bc046934f0cc600b401d82c7082a070c247880302a102367e3808780020cbc1c081510062123a037c07d00020cbc1c0806f1f8e199a03ec001035e0cbc15683d50b021ccc331803080df000419783811f8e054404d83a080d7074c1d1405fa3be45da02ec0a50002103c20a8702809b11c4069404b8096050c05485d5009a04141c5404d8232013428d8000809b019c0a180a90baa0004305805d0b7605c4862838b1d8604a41f184c300b6467418384310099017605480010ae60414761404d8b7605c41c5949e809715e48f1403d986a04dc0998c170abe2caa01ac11f0d6d00be08c8001128e0f42000c14b007a012c01780a5010e0acc02680350c4a054c0004035805e029401e80350da6052c10b81bd0566042c2a0843100960a6408b804d011a0d0c02e80d300021adc11991fb04762a649c6820480bb00bc052803d006a1b4c0a58217037a0acc08585410862012c026830f010e1ccc333800126362a6435b4035805e02940a582b30096042c0748433009a115a017c04b029600bc156811b0232028c061806b0532008a017c03500960464226814b005e06b40de8260805f046407980350096113408d802f02960c741598523008a3b8c38184ed0e3e160a01ac04b0232052c45382b30096189408c806b02960754226904306861804882803d0696046c0178ee3006a1b74077873b0b360abc897931a809701740258277208a048c01e802f08aa017c11c811101cd017601784b500be017404f805f007a08e402e86b3005e039a02ec0a500bd00f601e863300ba01bc052807d013f0444765407d807a18cc03780a50d6600bc0eb406f80ba017e017805080bb052c01e86330c021834907844d0ba21ae415988a6809700bc25a403d829600f404f82b3057e00bc25a88810c1900f62cb802f829602fc81881d9007a091c017805f03f614641908748807b00bc0a5921b03b2042c03e803d08062a1c025872905660f2425081e30a82017414284d10cfe47540d1402f80be40c40a580ff243601bc01e8403150e012c1e482bf039e1234089820f1dc23ae4724802f1e0d01be0ec810b02960454159806f03f6046435b84a10892150208ac14b01fe07643b0962d045a02b202fc1d90382052c02f80bf815a07ea02fc64d0296486c05b81d9021607ec09d805f063a0d0c25081ab03e2150408c84490065017e818814b03b207ec1a1813b0482045441084e104f602fc02f413b829607ec1a181d900fa012c17695a900bd04560a581fb068640c490d80b703b2090412381ab10420c6416d8131063e26ea085c14b06ea07b42ce40ef8afa0b9c0a585190a460dd409281c5016e02942778178814b027c052816f022a3b8c28c810b0afa00d4768819f00ca03ba08acee3013e00d411d8ed0814b027c03e816f05a63b8c01a86ad014a10a41bc857d031a045411d92a102221c3208ac07d013e05bc2e886310c020522052c16f0229027e05b809f02aa01f435d816f05a601948b784290cce0294026409f80fa1af435d816f05a6027c09d806522de10a41bc81f8827701f435e816f05a60fb428c8378813f01f435e816f05a6027c0568379096a05bc03e813b0d75027e04f815582de01f428c82d307661af204fc2d3061e01f40b786bb010e10ac0d4916f09ca10a4303868b0d7a027c2818ee3006a01d40aa942503a21f0c27d95ff098d05561b1820926aa4614269409f80fa05bc16985031dc600d403a809f0a32148c1f7858b016e2a1c2a181552b3e08ec88a81f904120ed406a415585a605bc28c85230b1605dc8b8816f02aa05fc24885191dc60434543811102ad05fe2c6817785a605bc28c85230b160bc403e41558a3201f40b78a870d7612d409dc44d0c1901f60b782d30276) (ReplayFast.packedGroup 6 0xa747b28db70f7601dc1df401b8002531c04e801f003601fc013841708aa058405b8e8902be00a45cc8001013a108410c402980020274a638027082e00a400f801b00fe02dc21084550b2210cc0b0802d27323a240af83250ade2e641679072805b0004a63809d004e105c20e800108aa45c40d686af02ae32bc52540298002531c04e8027082e0cbc8b882fd0589009e0008027013a0f74a6d94c7195e000404e80271e9a0f74a6d82d3298e0f440008a4b0d5e055a013c001298e0ec200fc0012a920274030816b012a0f642fb833723b5006e19b93d2803324f42474017816e40c42068daa8017000452180431185000e048808b00450006000832f00320fc400d80030a724b440058729021a029416981190e06017485691b5002e368421e8d98802f002c39482d300020cbc00c80030a724b44052811900361c0c1f8805d215a46d401895af023601143148535035e4d2c08680b7020e084c014400b9dc6012c1978019000614e496882ad003600041f880b7070206bcad782fd056601c400584070126005c06680af022e035c62b86b70c8e007c90b87991faa4c5c5af401f8d1a260c5b04017816e007c1a380170636009c6224017ac06005a013c0b706261cdc18d8723007a1e2c38c401f9712080c00b815f0131005e0ad8d508017000400c83f105fa0cbc001853925a256bc159807106da012c1568543016e0e04358802f215a035c20c811b015e0334005909d1712574c90b400b823602dc189962f04ba29ea001c019065e0aec0008003082a24e41f895af070202dc28d82c50e520bf4210811b015e06bc35980310abe033400580b7046a4b2c18d89b716f600b458c400b800206bc19782bb0032000c16284150d6600c42af8421023602bc08c80d7127218a417e851b07e202dc1c095af185a2e641b68715242e1e643c681410cbe2caa001c32f0576005c00c80010a36006c1c081af0006002c047873b0542007c01a94c2802f0cbc00080e9086650cc08c400380320cbc16282bb0002005c00f8093082e24e4001802f0d5e058400c869d0002041c20287eb0fc2006c0138e331e2a3be47668f03087a0152013ce2f00ae3b52001c01900020cbc15d8017003e105c00d83810892044435b8033004e000c16b40338032005c22486b7065e007c088869d0002041c15d8417080a1fc441689390126146c00d83f10066139c97784b71dc23cfc8398c2d0b7e0482019c01b0007096476980190d3a000408384050fda404c703800317223c0a013c0190d3a0004083832f0576105c00d802704b23bf478380031c29009e00c832f0576000420b89390126006c97784b71e7e41cc1a88c2c803f006c0008119088e109a00bc001035e008c00c832f0576007c17386b7082e0f6c08d802701a61ccc00b402d8692580a00bc32f0576000417384170702046c0fa80190d6e0f6c01382d7058a0bf405b8541002e04a446c820f0902006c00c869d016e000408385cb0b9a17a423c882b0fde1012013c1d10cba196c14b401f865e00649688001035e008c16282bb0a36006c1f880b7070256bc35780310abe4b14150809300de007c069808c803f1abc17e832f06ba150450f812909121b1ca2785af03d24e340f0401b803200041978381035e0414912906f079a17542ed86b700360aec20e80310232046c2af80e90892008c069915f0ead006e00c810500020cbc1c083cd036214e4159801b07b2186c2fa895e803700640828001065e0e041e681b1056617542ed86b70036024c0b29223089a454a00dc00100320fc4082832f07020f34ad781b1056601c415685d50bb645e491280b7035e00b48398c45187630d40fe8b2a803300041978381035e56bc025802700fa006405282d3035a046408d80e9008a1664a0490ed0b3e113400d8031003e106c082922501a62a6c915821b0d1e088200fc001065e0e0402580270032029408d81192812113400d8599203a0e741a585d71bea0a5200dd34f0075006600d832f0096009c00f837f29ae17542eb8019023203d46fa81cd0529007e00d8019023203d408d804b004e01f4000832f070206bcad7834b003e16ec86281710252097c1bf8127125e017c333864508b5007e000801b0c420d2c00c811b0232012c013807d065e0e041bf801f091e454c0a881c5089a0a9447292c6803f0dfc1a5807d065e000420a841b0076021c18f92130e2e3edc165401b80320464074811b009601f4000832f0702006c026801f023203a408d807d00660c7c9b7873d01a500ce000832f070201f408d811901d2013407a808703ea198c13a91df1822091a00fc11901ea046c000832f070206bcad785bb218a05c4094825f05f20bfc497812b00be00c40f7401b8032046407a811b0096009c03e8001035e56bc6fa801b0b7605c412f837f024e017c10d809a8037012c0138019023203d46fa82ed00fa0dfc00d81e10e2e086c070401b823203d46fa80b700020cbc1c0822304ce1e2200cc04b004e0dfc01f804b004e007c000809301ea37d4074808902220064176832f0702016419281e100361c5c33180330bda310c912907280b300040d782de807f012c013801f0002024c08884210832107c0e684870b260aa4138401f80320004049804b004e0bb401786990e361c5c0b081e10619006600080930096009c176807d035e)))) (q (q (ReplayFast.packedGroup 6 0x34417e864b1c3d006605b80190062006c6078c1f078230b200cc001003601dc0188019005e00d40198ca71286348c2ab835506de34149bb88ab28961e2c3c7879501ae192432a843710c21e1c42f8fdb008a01fc2b487130e221efc17d85f10dd2133426a8f4f0dad0116a478755124900ce00093c106360d243e587cd0f8a1e34a4e8033196100d600d80310032118468283491962000418d87c527821f343e5803386ce071c69d8d4d10521484166807e8063001c3ae8b2b003601dc018800700321d745af850527820c6c3e7878716de154ca3a86cd006605640c3818f025a124c26d8b748067001c017801b006200cc23040318002001c00c801b0eba01fc0188b5f16562e245ba8349006a4f0403b856908fa05643e8877d16de0df40db80d70872043a01ac07727820c6c3e78787094e063a018c02f0062001a019c3d9078613c2017c0070eba00bc5af802f015a140c00d8007183e3434567807706aa2b3c0998551033257fc3c7831303b61e1c1be8b40805f02b4017834700662a3c6078c3514ca254a019c02f003602dc1a380ad0a0601dc18d95ff01d900be281800700361d741828b2b14e601dc9e0831b0f9e1e1c1be89aa8037001c0178225003500be05b8029000e00643ae802e80630c1426f402f800228e44f78a5f0652264c442877f03be29443e6831d0a4201fc5258569087500a600082a2803700040568503000e02dc3ae8a0b0036000451c89ef2c02294200dc0010461006618a8ee2802f0fc428486f9057d001e014802f00321a1c00382fd06b2005c01891b50066006c1d380010a2e0ae40208608803700040188017003600a401780070a2e0bf400c8687236a00cc01a82bf083602b405b93ab04f60ae446e95bb0dee083402295db0502199c1df85b2808b0c8c02288bb0ac1011603b8da8806b00040568337037e442431888a9076e175c610808511ba1d5c23083be80670bf490785d7115900c60008029000e0bf435e865d002e02b400c86870a2e006c019839d0a520f3414f8d71006100ce00c844d005e00a400382fd0d7a074434383590a2e006c018826d1ae100c6000802a802f1494003c029003602dc00b80ad00620114021835d003200bc0038033041a00d2021c00101e21e2201ac0010062005c05680190d0e02dc014801b043614d401a80430f1101160008031002e02b400c8687005e00a400d832506ba001c1068033043614d401a804380fe0cdc13f85968067000434386b1236a534caa083af1dc5001e0008687000e29b4add9407265a292c1e6839d236a055a018c001002e02b428180190d0e02dc014801b065e0ab40628a3b03520324060812d0d6200c418983250d2a04fc536839d07720f3419b85a300fe122c2a0863b0892550401f4031803206a435786b10052031406082ad14760d8400b80ad016e006c018869514da0e7417584bd04f100c6000801b0cce0a743d195410ee5005e000801900360b4c3588143088a284401484070e5200c40df858f00fe005c01a40318002006400d82d30d62050c50887292ade01fc10d80348033000400d832f006200cc2ad81b30702164c1e882ad24c641ec0a78018806b000460f8a0b1732303c1a4850e80670004019803107e202dc19b807f006a14d460f92cb17324e2c01ecfcf0f96184201ac01b006a00bc4aa821a806b0004018833700fe02dc197841508aa435c0338035007a00fe0008a00806b0004018841508aa0cbc86b8067066e00d45cc800100fe02dc01ec15f1d1100d605b801b1ff900ce01882fd08ba149420a858c806300040198031005e00a419782d30c6206f42eb827b0aea4dd2019c0010062028401780b70052006c34e80ad22120afc31891250bae19740d58033220a29b427284ed085600d401d80eb05664e341d281e1004a49cc14e9541050e292a01dc001042100d6000802905fa0d64a6991ca806700bc018912500360142018c029003600c42cb807b015a117405b921b04fe2362018c01b065e101c01884df078d00c6000926307a100be00d832f0b3e1a0c018802f00660f8415f84df0b5900ce0a18595057d00c600086830b3e006ca66861d04aa0f6c93183cd015a050a017c001065e17fc300845108aa435c29f92630bc6462415f80a88053000400d80290d0612dc17286b708aa1874931918900a100b634182fd096e1ae2014c02905fa1494016845d004e1ae2016c001003600a429280ad0a2e0344a1a867d005a00bc028844d08c500be00085250a2e034405b9435066e01fca03806c805b0bf40d883c50cca106c35e40298002006c1978029005e00b40de86b30d5e00c420385db046e0f3493184568063000405b801b056600d419b807f006221642558a01149606444f7403180020cbc2b7835f28261a4a016c001003600a401780b7065e00c4159803326be0344a29820d006a1a5421993750d62550410d802c806b0c9400f40338002501c5258edb0882381a018c001016e006c0188035006621643fa8eda8067000405b920b0066051409f828300fe3b0c49e86b51da20b3c01d883f0a0e05ec63d81e71b8100ee0008dbd02f6114a01ac325053a3b42019d20b028a047414140318002069c068402f865e02b426f402d8002282a014c001003606a40688859027a381a013c32f023e174402d920f22cd007e00080ad0cce) (q (ReplayFast.packedGroup 6 0xdac01087af18f500861b5800b016e006c00381330aa254144c98a931f7a511c3c58313189a316ca30820103fe1b34121852f1751007e060800326de001a00dc001000e156451c800113b2000400385590036309400f83af0692008c0108a5113de1d7c9ce401b8002001c2ac816d075e01fc00d8021003e009405b4023865e000400d80070ab2008418e84df06860b14254807f0e52007c01189d9004b00041b589ef1402291c9c58a2f1f9e092c4468a188047000451c40218002001c2ac8a39065e0004003801b055a12a400f82c50e520d244ec8a01004229442a79305145e0c7c43e835f054a288c23f93a3015e1044366928905ba01ac50c402180024f240cd8a2e803f000452f401b80024cc40b68a5f0002001c2ac8a39065e00040038559266205b41d7837d1046035c0dd815900fe006c00f800106d6001c4ec8a5113de1d3c3738022803f000400d80070ab24cc40b683af00fe0e642c48503016e29440108a2e80370cbc000836b266201fc2b480070ab205b41d7837d1046035c0dd816302b2538418e84df07020b14281800d13b2006c96186e7004627bc2e280390fea007a011c0010aae511c517831f0496483481f8a190ff2288a00dc32f00020c74432886710c21e347ea87870ec6137423d852b0a82104405586cd0046006c4f794f1031622340968a2f125e286200dc22f1201006600080df093e292a00bc2b10cce054400b80190262006c271802528c21ca408680b30c9e37f406d8001186652c4b0a402585620fac19a401b8aae401c3ca885f069e0ac43838195021a119c19a401996ea005e36a81370562199c8ee401398ce2564626400b8c52001e003868b00160e1400080070016093449680b7002e02b407d81010032009c00980250d6627cc00d4025800e005c345832f0e5a0b12009c007055a004a00cc007020203ec005892d016e005c34586bb22f20acc32e8019002602b4003805306ba006e192804280330004003824d016e02b4aa484c9012a52f40ae85bd064a00b2005c001016e005c0568503000e1a2c197800b01ae040c01280d100520c4c00c8075013a552400d833702d6114403f842f009228045888bed1c1a37fc0878be70a9a11f426b81388033000400380170d16006422e8029064a002c081802501ae00c4019807f0436000406880b705e6501c50c8a4b140227bc0af80b91bfd00ce19b83b902ce2202018c00101a200ca014c001000e002c081868b0032117401280d101ae02dc00b8031005200ce05d80331c2235ac19b840880531a7475d91e9280e00a42654033800201fc00385110a6a2e6460f83490c3100c60008017016e001c345801908ba002c01280d1005a040405693df09920b8416b86b6805b0004056804309e60272012c0070016040407d868b00321174016802501060202012c001005a0ab4003800b01f6040c345801908ba02dc00b857f216a5614a0a839d004a000452183ab097500b615680070016040407d868b0032117434a83248017001c3458017065e45f422a801b00160b1200dc00105b1002e0008007002e407c056868b08aa29b419784570866006422e80b70036505406880cf001615bc012c0b5005a236200dc001000e005c80f868b22fa006422e801b08fe152c199829a8037000405b80ad0a0635c450c802914021fd400f833700fe057c00d401f837a06aa00cc001002e001c3458027003245f422a84150c0218c42eb85d106f60a6c2a580d10525006600b80070d16144407d810100320094018801f0b1a105401d8ee2803f000401380b70566501c00f869501a100c600080250032001c08080fb002e009c345832500620acc34a837080630cbc162858d082a059c47740258002005c0038019020203ec013868b0a220ebc50c8a4b004a0c94018858d1b4e105488280bc8063000400382b30d661a5406895f91282055a012c001003202dc00b80291496001c28883af004e02b401882b300661acc0124033a08e229c21640258002005c014802708360cec505941b004900c600b8027000e1a2c2c684150c8500b619b85ba804f000487f401b800227bc40f8a5080330bf4003868b0d72005c0168026802f00c40198001002e001c169801922f206f41ee83d929b6006a019c001016e005c003868b006211741698019006609348bc81bd07ba0f6400d954909920254a5e816b064a4372019c1a7000202dc00b832f000e1a2c018845d05a61ca400c85110c96137c70782ef07b201fc11a83fb0a0e120c5ba95b318f500c600080070d161444018851705fa24b401586b90c5600b406885d10c621064a0340318002001c345832f05a61acc01981a701a252c412683d10062000426f88dd02e900ce00082d30d66001c345932900660c4c0ed91fd054a547404185128067069c00b832f05a61acc05b8729000e1a2c26f859314de449c0ab403193e60c9200dc0070d160cbc35b8407016e137c023903280330004003868b02861154084809c802f407c003c0070a3a000400d8019002e0eba00dc0070a3a006400b80b70a6a01dc00d402f8166113c894401b8002006439482d3010a005c003875d0d3a3654108841d082e1084a588ed3024218142e08e06802f000400c8729000e1d7423584c506ee034418e82d31106005c333802b0c9604d470e4019800e1d7400c846b0002) (ReplayFast.packedGroup 6 0x2480f8003016e00142338d3b1a0a32c42a88aa68013002c0018b8516de2d7c80f8813168900160058d5703422e1468f8a951989000e00184e9000a000400580030012025c03293d90366007425a812308a9001600980b700060e3400a840d00f2367400e802480070004001851b0aaa001423f83bb06be0d1401240058002002c2aa8025003e4f64838800d033a2752001c00b0026000c6ab84671a75000e19780030a460aea001c1b3035a009c00a80b700560084016800b00261d242bb832f0002002c0098781222600142b8875d01f2198c3338163118e000ca03800f00823b6c75c828b07f100b60058d691a3e2ff42b8930519e5008600a81b3004e02dc015870b004100ae0b4928b1f8e2f1a013c00b0026140c00a8027005615242328d688057005405b802b007a40da015c00b0026169c68f4027816e15ac23e815f10fe43e43cc879b0cd21d8c26e83cf05ce10bcaca4013865e0004013870b002600a401582ad0a360e0452a800b0002004c05b802714b629447e38a27145d00a60058001018d009e0008a5f0016000400985471446292c52d854913de202c2708a188027000451c80b70016000452d8739149610d442f8769004e4f0447b8a011416288c4da8012804f00040168a510016000452d8a4b086a217c3b487390c9e00a48b593c10722009c505402980524f240174029800228bc005800114b6292c21a885d0f261ce43278317006226540008a5f13de000442f8769000a00a43c082c114320d9c8428327015e03da018c00b00020c5c52d8a4b086a217c3b48739111d00b600580011496296c01695050f2a217c21a402d805a00be00089ee805b00b41568387004100b6005800114b61ce4016832b06d200fc2b88a2f0dc60b0a016c00b0002292c6778a5a80530004002857114321b8c45e40278002002c52d916b262e260c057885f02621da451788f720160c9a012c00b0b41008e28383ac8043002c2ae4007800e19d200fc009006d006e0038c428033002c2c14013809e2862006c00100ca532a005c32f0036006405b800b070201e4006400b80460cbc000800b0042343400d82b71a4602dc00c82ad058a1ca415d800700fe148c9458cd306be15bc2c4831f054a11fc09f8bd521f6007c43c801280470064156851b0042002c30a801a8033002c0108acf001600845af832f0002002c01082b7000e008c16984df0e52009c125831f01a200647048e0f02fa060c17781851bfe00a46b5809120cd008e0058021004a149c000800b00420adc01294f100461ca40428211077a348c686807f0ad20bea011c00b0042008c01340298016008400d8027000e24bc0008c67016206d2013c15100e6199c1b18e52804b0cbc00085030aae002c010801b056e0c741c08343058a01e403f8729004a334c1da8131057a1e143cc8189044a0792012c32f063a0b1439480210016008e003824b0662319a010c559000d002e197800b00360e0405b8079001a00842308b6e801b0cbc000838109be0d0c006831d058a00740118147094a009425a8d9b0d624f6422a40258002112c31395410035008e0008a3b07764d7cac080511032165a00ec32f0002128425982d4801702dc000801b00164cc400e86670046146c03c80250002006c00580230a3601e400e86672662009c51d83bb01b2000428d95811b49009e00580230a36007433380210036082472984610b6d008e15b802100460074333800b003614dc156820909462dbc7788f2108c20acc1c14025868a03646d2401d80420adc00e8023865e1ca4092844e803b002c99880210036007458c82ad0a361f9200ec2a5000e0c7c0058021056e006c00e82ad06be15bc777851b08fe01e40578023004a331c83180dd0ecd00961528007063e080407e895f218d008e003801b056e008400e800b055a146c152831f21f625642308cb0803b0a9418f8b8921f625645a2400b8002008415b83870036001c03f8023001613ec5c48b19003a25645a8887d1689002e1978001004601fc15b82ad058a0aec394852300160364012801da60a0072012ccf719ca153c146400b865e0ab415d801b06be11fc00580a7014650ccaa0400b800e0c7c2b7813f00160ab40018695040e091200fc00b003e001a011c001056e0084011886f02b20df441180d700fe006c003872f004a2dd42e281ea804b1cbc1be854f2c261d3c373802516a20c7c152920d207e2d140fb92fd051a51dc59d40258b12035414640239712356429685890e524c1467b4021856e0cbc000801b068e064c1c380210e521cc416282d3063a140c3a0802f26ee1e2c7e7802308c20ef403f84d3075a40dc17d843d088615a480f812f1919008e1978001068e006c39482c50e824ddc3c687cd063a0e1c3988193000e013c382836709fa381c9aa88dd125d00861978007004200941c080231ab2092ca2a8cf6804b0cbc010801b000e008c58380790aae092c67b9305062e35641da850309bd008e00385570496008c0128829016d0096003804f1931008e1b5801b078202dca238ce08043006c010802306d61ebc00d8a9f1052316c0128c4d078231ca012c00710fa0a3a011cb07191a01e42ab95171f7a3efc06b848309ea331a010c32f000e02dc00583810042356409985510f8a252c54983131802331c297820101c5008619783810036))) (q (ReplayFast.packedGroup 4 0xc05b831d055a00340088b6f14fa34ea008c01308ce0022007c00b0002198c2fc400d8026002400182ad001a119c144400d8016004c001800500120034156831d016e005c1ac800f10061254124400f802602dc3278b6f1a7630b49ce80110f164be47e78d4d001e436c5f3400f8026000405b807706aa565c0ac853b0a8900363278cb08013004c005800500060ab418e80b7002e35245c28cf301660d541e58c891006006c03b880d198a22ac1c980d723862ff2002c0130016000c18e82ad000a35246ab8b851a3e0f049e89455198a32247f28cf2800b00146828003055a00141a4831d1a762dbc004838f0f9a1e34a8180b680130da41b3800d17cd00160098003055a0014677836906ce002480f94691689002600982ad28d22c62002c003055a2d7ca3480128007002c004802903660cf469d851b1a82001425780b700062dbc6a483551a9a08d4a81901f0f162dfc658400da03e32c2004c001001202dc014851b03660cf403f8013001602cc2338d57296a008a004c0130016000c2338b84800b002c0018005001200345c2849716bd00360058013001200143b8800b002652743c687cd2c1251a45fe4009800202dc001800516de2f9c68296090f961f347e7878d206e541403f85211a7500160058001000a13a406340058026) (q (ReplayFast.packedGroup 3 0x1ca40d4800900061ca400c901d003a004c00d8551002e02dc000810d003e00443c7878d06aa003400787f70f9a032c4888367002a00141c4849b000d002600180b700261ca4086800b002222ec004401780061ca41de802880270a44001400b8016005c009401fa6a6004a00ec00b0301006e0058586802b002c19a4001800201fa008c4670025003e0058cc4801b002c68f4009801633ca002c00b1911000e00080130016000c156831d000a02dc00b8009001a151c80f8011002a2d4432794af001e2cac7a380772b76536c6ca40158026000c1568005001200342a3901f28d200460098b6f05123534ab18be6801b) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37646 : (runProg 6 (evenMask 217) (s37646,get4 s37646 0) p37646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h76 h80 h88 h91 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have good : Claims4 f s37646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z967 91),(R (R Z4781 u60 60) u124 124),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u40 Z1831 40),(R (R Z5311 u60 60) u124 124),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2604 113),(R (R Z6920 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z164,Z4027,Z164,Z164⟩,⟨(R Z1147 u88 88),(R Z4933 u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2115 109),Z5498,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2818,Z7282,Z2818,Z2818⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4302 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u91 Z1404 91),(R Z5050 u76 76),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2241,(R Z5720 u102 102),Z2241,Z2241⟩,⟨(R u62 (R Z3179 u61 61) 62),(R (R Z7454 u16 16) u80 80),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z580,Z4651,Z580,Z580⟩,⟨(R u93 Z1593 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2424 109),Z6758,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3417,(R (R Z7675 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3769,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,Z4822,Z1005,Z1005⟩,⟨Z1864,(R Z5373 u102 102),Z1864,Z1864⟩,⟨Z2664,Z6982,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z195 1),(R Z4083 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,(R Z4965 u76 76),Z1254,Z1254⟩,⟨Z2164,Z5536,Z2164,Z2164⟩,⟨(R u40 Z2843 40),(R (R Z7320 u24 24) u88 88),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4410 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1444 91),Z5077,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5749,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3259 u125 125),(R (R Z7487 u16 16) u80 80),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z4684 u60 60) u124 124),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5213 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,Z7734,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3850,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1038 u88 88),(R (R Z4865 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 Z1940 40),(R (R Z5409 u60 60) u124 124),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2719 113),Z7181,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z281,Z4152,Z281,Z281⟩,⟨Z1328,(R Z4990 u76 76),Z1328,Z1328⟩,⟨Z2184,(R (R Z5578 u60 60) u124 124),Z2184,Z2184⟩,⟨(R u49 Z2902 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z492,Z4540,Z492,Z492⟩,⟨Z1500,Z5110,Z1500,Z1500⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R (R Z5804 u60 60) u102 102) u124 124),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3299,Z7552,Z3299,Z3299⟩⟩,⟨⟨Z830,(R (R Z4726 u60 60) u124 124),Z830,Z830⟩,⟨Z1753,Z5241,Z1753,Z1753⟩,⟨(R u49 Z2525 49),(R (R Z6824 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1118 u24 24),(R Z4904 u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u40 Z2043 40),Z5458,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2782 u126 126),(R (R Z7229 u24 24) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z317,Z4210,Z317,Z317⟩,⟨Z1357,(R (R Z5022 u76 76) u102 102),Z1357,Z1357⟩,⟨Z2213,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2213,Z2213⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z525,(R (R Z4580 u60 60) u124 124),Z525,Z525⟩,⟨(R u93 Z1534 93),Z5147,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,(R (R Z5861 u60 60) u124 124),Z2382,Z2382⟩,⟨Z3331,(R (R Z7638 u24 24) u88 88),Z3331,Z3331⟩⟩,⟨⟨Z922,Z4754,Z922,Z922⟩,⟨(R u103 Z1808 103),(R Z5279 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2557 113),Z6853,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z979 91),(R Z4790 u102 102),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u40 Z1835 40),Z5326,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2614 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z174,Z4036,Z174,Z174⟩,⟨(R Z1169 u24 24),(R Z4942 u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2128 109),(R (R Z5503 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2822,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u40 Z357 40),(R Z4334 u102 102),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u91 Z1408 91),Z5057,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2247,Z5732,Z2247,Z2247⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7460 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z587 u16 16),Z4660,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5191 u60 60) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2467,(R (R Z6767 u24 24) u88 88),Z2467,Z2467⟩,⟨Z3437,(R (R Z7682 u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1017,Z4831,Z1017,Z1017⟩,⟨Z1868,(R Z5384 u102 102),Z1868,Z1868⟩,⟨Z2673,Z7021,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z232 65),(R Z4097 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),(R Z4974 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,Z5541,Z2171,Z2171⟩,⟨(R u40 Z2854 40),(R (R Z7339 u24 24) u88 88),(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4436 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1470 29),Z5084,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),(R Z5760 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3264,(R (R Z7501 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R Z722 u77 77),Z4696,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5219 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,Z7758,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3856,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,(R Z4872 u102 102),Z1042,Z1042⟩,⟨(R u103 Z2019 103),Z5425,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u62 Z2742 62),(R (R Z7193 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z290,Z4163,Z290,Z290⟩,⟨Z1344,(R Z5006 u76 76),Z1344,Z1344⟩,⟨Z2188,(R Z5599 u102 102),Z2188,Z2188⟩,⟨(R u113 Z2934 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z504,(R (R Z4544 u60 60) u124 124),Z504,Z504⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5116,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7572 u24 24) u88 88),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4734 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1761 u102 102),Z5246,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2529 49),Z6829,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,(R Z4910 u76 76),Z1127,Z1127⟩,⟨(R u40 Z2047 40),Z5463,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2787,(R (R Z7237 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z330 103),Z4226,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u91 Z1389 91),(R (R (R (R Z5026 u60 60) u76 76) u102 102) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2220,Z5639,Z2220,Z2220⟩,⟨Z3011,(R (R Z7437 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u91 Z555 91),(R Z4596 u102 102),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1556 29),(R Z5159 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2394 45),(R (R Z5870 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3339,(R (R Z7645 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z927,(R Z4759 u102 102),Z927,Z927⟩,⟨(R u40 Z1819 40),(R Z5284 u102 102),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2576 49),Z6869,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z991,Z4803,Z991,Z991⟩,⟨Z1847,Z5345,Z1847,Z1847⟩,⟨Z2626,(R (R Z6940 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z183,Z4046,Z183,Z183⟩,⟨Z1190,(R Z4953 u76 76),Z1190,Z1190⟩,⟨Z2151,Z5514,Z2151,Z2151⟩,⟨(R u103 Z2829 103),(R (R Z7300 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z380,Z4355,Z380,Z380⟩,⟨(R u91 Z1412 91),(R Z5064 u102 102),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2255,Z5738,Z2255,Z2255⟩,⟨(R Z3234 u61 61),(R (R Z7471 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4664 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1631 u16 16) u24 24),Z5198,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R Z2484 u80 80),(R (R Z6779 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3455,Z7691,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1024,Z4837,Z1024,Z1024⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5398,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2678 u124 124),(R (R Z7071 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z261,(R (R (R Z4110 u60 60) u76 76) u124 124),Z261,Z261⟩,⟨Z1307,(R Z4980 u76 76),Z1307,Z1307⟩,⟨Z2176,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2176,Z2176⟩,⟨Z2871,Z7380,Z2871,Z2871⟩⟩,⟨⟨Z471,(R (R Z4458 u60 60) u124 124),Z471,Z471⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5091,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2306 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3272,(R (R Z7508 u24 24) u88 88),Z3272,Z3272⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4700 u60 60) u124 124),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5229,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6811,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,Z7831,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R (R Z4886 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5434 u102 102),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u62 Z2749 62),(R (R Z7198 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z297 u102 102),Z4172,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1348,(R Z5011 u76 76),Z1348,Z1348⟩,⟨Z2198,Z5604,Z2198,Z2198⟩,⟨(R u62 Z2963 62),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4555 u102 102),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1508 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7578,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4740 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1786 u39 39),Z5263,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2549 113),Z6838,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3980,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R Z4917 u76 76),Z1139,Z1139⟩,⟨(R u40 (R Z2051 u39 39) 40),(R Z5476 u102 102),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨(R Z2808 u39 39),Z7245,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z334,Z4234,Z334,Z334⟩,⟨(R u91 Z1393 91),(R Z5038 u76 76),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2225,(R (R Z5644 u60 60) u124 124),Z2225,Z2225⟩,⟨(R u91 Z3038 91),(R (R Z7441 u16 16) u80 80),(R u91 Z3038 91),(R u91 Z3038 91)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4607 u102 102),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1569 29),Z5173,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6733 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3359,(R (R Z7656 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z932,Z4767,Z932,Z932⟩,⟨(R u40 Z1823 40),Z5299,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2586 49),Z6877,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,(R (R Z4810 u60 60) u124 124),Z998,Z998⟩,⟨Z1854,(R Z5364 u102 102),Z1854,Z1854⟩,⟨(R Z2650 u60 60),(R (R Z6975 u24 24) u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z190,(R Z4052 u76 76),Z190,Z190⟩,⟨(R Z1197 u88 88),(R Z4960 u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2158,(R (R Z5518 u60 60) u124 124),Z2158,Z2158⟩,⟨(R u103 Z2833 103),(R (R Z7304 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4368,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1427,(R (R Z5070 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2270,Z5743,Z2270,Z2270⟩,⟨Z3244,(R (R Z7478 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4680,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5205 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3462,Z7702,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,(R (R Z4856 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u40 Z1928 40),Z5403,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u49 Z2682 49),Z7118,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,Z4122,Z267,Z267⟩,⟨Z1321,(R Z4985 u76 76),Z1321,Z1321⟩,⟨Z2180,Z5573,Z2180,Z2180⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z476,Z4527,Z476,Z476⟩,⟨(R u93 Z1489 93),Z5098,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),(R Z5798 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 Z3279 62),Z7517,(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4711 u60 60) u124 124),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1735,Z5234,Z1735,Z1735⟩,⟨(R u113 Z2519 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,Z4897,Z1095,Z1095⟩,⟨(R (R u103 Z2028 103) u104 104),Z5439,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u62 Z2754 62),Z7212,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z302,(R (R Z4180 u60 60) u124 124),Z302,Z302⟩,⟨Z1353,(R Z5016 u76 76),Z1353,Z1353⟩,⟨Z2209,(R Z5618 u102 102),Z2209,Z2209⟩,⟨Z2982,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z512,Z4576,Z512,Z512⟩,⟨(R u93 Z1528 93),Z5142,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),(R (R Z5851 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,(R (R Z7633 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z907,(R (R (R Z4748 u60 60) u76 76) u124 124),Z907,Z907⟩,⟨(R u103 Z1796 103),Z5270,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2553 113),Z6845,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩⟩,⟨⟨⟨Z159,Z4008,Z159,Z159⟩,⟨(R Z1143 u88 88),(R Z4923 u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z2056 40),Z5490,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R Z2812 u39 39),Z7264,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4243 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u91 Z1400 91),(R (R (R Z5044 u60 60) u76 76) u124 124),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2237,Z5712,Z2237,Z2237⟩,⟨(R u91 Z3044 91),(R (R Z7447 u16 16) u80 80),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z573,(R (R (R Z4611 u60 60) u102 102) u124 124),Z573,Z573⟩,⟨(R u93 Z1583 93),Z5179,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),(R (R Z6752 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3392,(R (R Z7670 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R Z958 u27 27),Z4773,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1827,(R (R Z5304 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2590 49),(R (R Z6905 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3724,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z968,Z4783,Z968,Z968⟩,⟨Z1832,(R Z5318 u102 102),Z1832,Z1832⟩,⟨(R u113 Z2605 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z165,Z4028,Z165,Z165⟩,⟨Z1148,(R (R (R Z4934 u60 60) u76 76) u124 124),Z1148,Z1148⟩,⟨(R u109 Z2116 109),Z5499,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2819 103),Z7284,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4303 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u91 Z1405 91),(R (R (R Z5051 u60 60) u76 76) u124 124),(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨Z2242,(R Z5721 u102 102),Z2242,Z2242⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7455 u16 16) u80 80),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z581,Z4656,Z581,Z581⟩,⟨(R u93 Z1594 93),Z5186,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,Z6759,Z2435,Z2435⟩,⟨Z3432,(R (R Z7677 u24 24) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,(R (R Z4823 u60 60) u124 124),Z1009,Z1009⟩,⟨(R Z1865 u104 104),Z5376,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2666,Z6987,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4087 u76 76) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1278 u27 27),(R Z4968 u76 76),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2165,Z5537,Z2165,Z2165⟩,⟨(R u40 Z2846 40),(R (R Z7332 u24 24) u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4411 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1450,(R Z5079 u102 102),Z1450,Z1450⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z5751 u60 60) u124 124),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3260 u125 125),(R (R Z7489 u24 24) u88 88),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4691,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5216,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z7738,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3852,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1039,Z4867,Z1039,Z1039⟩,⟨Z1949,(R (R Z5412 u60 60) u124 124),Z1949,Z1949⟩,⟨(R u113 Z2720 113),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z284,(R Z4155 u102 102),Z284,Z284⟩,⟨Z1330,(R Z5002 u76 76),Z1330,Z1330⟩,⟨Z2185,Z5580,Z2185,Z2185⟩,⟨(R u113 Z2921 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z495,(R (R Z4541 u60 60) u124 124),Z495,Z495⟩,⟨(R u29 Z1501 29),Z5111,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R Z5806 u102 102),Z2329,Z2329⟩,⟨Z3300,(R (R Z7567 u24 24) u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4727 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,Z5242,Z1754,Z1754⟩,⟨(R u49 Z2526 49),(R (R Z6825 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1119 u24 24),(R Z4906 u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u40 Z2044 40),Z5459,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z7232 u24 24) u88 88),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R Z323 u39 39),Z4212,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1358,(R (R Z5023 u76 76) u102 102),Z1358,Z1358⟩,⟨Z2214,Z5633,Z2214,Z2214⟩,⟨(R Z2997 u126 126),(R (R (R (R Z7433 u16 16) u24 24) u80 80) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u91 Z550 91),Z4587,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1552 u126 126),Z5153,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2383 45),(R (R Z5863 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,(R (R Z7639 u24 24) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z923,Z4755,Z923,Z923⟩,⟨(R u103 Z1809 103),(R Z5280 u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2558 113),Z6855,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R (R Z4796 u60 60) u124 124),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u40 Z1836 40),Z5329,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2615 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z177,(R (R Z4038 u60 60) u124 124),Z177,Z177⟩,⟨(R Z1172 u24 24),(R Z4947 u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2133,Z5505,Z2133,Z2133⟩,⟨(R u103 Z2823 103),(R (R Z7296 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u40 Z360 40),Z4342,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u91 Z1409 91),Z5058,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2249,Z5733,Z2249,Z2249⟩,⟨Z3211,(R (R Z7468 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4661 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1628 u24 24),Z5193,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2473,Z6768,Z2473,Z2473⟩,⟨Z3451,(R (R Z7684 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1018,Z4833,Z1018,Z1018⟩,⟨(R Z1869 u104 104),(R Z5385 u102 102),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2675 u124 124),(R (R Z7041 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4105 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z4975 u76 76),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2173,(R (R Z5548 u60 60) u124 124),Z2173,Z2173⟩,⟨(R u40 Z2857 40),(R (R Z7340 u24 24) u88 88),(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨(R Z455 u77 77),Z4442,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1473 29),(R (R Z5085 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),(R (R Z5771 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u62 Z3266 62),(R (R Z7505 u24 24) u88 88),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨Z724,(R (R Z4697 u60 60) u124 124),Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5221,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6799,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,Z7776,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z87,Z3857,Z87,Z87⟩,⟨(R u29 Z1044 29),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2021 103),Z5426,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u62 Z2743 62),(R (R Z7195 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z294,Z4164,Z294,Z294⟩,⟨Z1345,(R Z5007 u76 76),Z1345,Z1345⟩,⟨Z2189,Z5601,Z2189,Z2189⟩,⟨(R Z2942 u125 125),(R (R Z7416 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z505,Z4550,Z505,Z505⟩,⟨(R u29 Z1505 29),(R Z5118 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),(R Z5813 u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7573 u24 24) u88 88),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4736 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,(R Z5259 u102 102),Z1762,Z1762⟩,⟨(R u49 Z2530 49),Z6830,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,(R (R Z4912 u76 76) u102 102),Z1128,Z1128⟩,⟨(R u40 Z2048 40),(R (R Z5470 u60 60) u124 124),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2796,Z7239,Z2796,Z2796⟩⟩,⟨⟨Z331,Z4227,Z331,Z331⟩,⟨(R u91 Z1390 91),(R (R Z5028 u76 76) u102 102),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2222,(R (R Z5640 u60 60) u124 124),Z2222,Z2222⟩,⟨Z3016,(R (R Z7438 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z556,(R Z4599 u102 102),Z556,Z556⟩,⟨(R u29 Z1557 29),(R Z5160 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2395 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3351,(R (R Z7646 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z929,Z4761,Z929,Z929⟩,⟨Z1820,Z5294,Z1820,Z1820⟩,⟨(R u49 Z2577 49),Z6873,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,(R Z4804 u102 102),Z992,Z992⟩,⟨Z1848,Z5346,Z1848,Z1848⟩,⟨Z2628,(R (R Z6941 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z186,Z4047,Z186,Z186⟩,⟨Z1193,(R Z4955 u76 76),Z1193,Z1193⟩,⟨Z2152,Z5515,Z2152,Z2152⟩,⟨(R u103 Z2830 103),(R (R Z7301 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4358 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1413,Z5067,Z1413,Z1413⟩,⟨Z2257,Z5739,Z2257,Z2257⟩,⟨(R Z3235 u61 61),(R (R Z7473 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z671,Z4670,Z671,Z671⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5199 u102 102),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6780 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3456,Z7692,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,(R Z4850 u102 102),Z1025,Z1025⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5399,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2679 u124 124),(R (R Z7076 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z262,(R (R (R Z4111 u60 60) u76 76) u124 124),Z262,Z262⟩,⟨Z1315,(R Z4981 u76 76),Z1315,Z1315⟩,⟨Z2177,Z5567,Z2177,Z2177⟩,⟨Z2877,Z7383,Z2877,Z2877⟩⟩,⟨⟨Z472,(R (R Z4459 u60 60) u124 124),Z472,Z472⟩,⟨(R u93 Z1484 93),(R Z5093 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z5783 u60 60) u124 124),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3273,(R (R Z7509 u24 24) u88 88),Z3273,Z3273⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4706,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5230,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6813,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,Z7833,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z4888,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5436,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2750,(R (R Z7199 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R Z298 u102 102),Z4176,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1349,(R (R Z5012 u76 76) u102 102),Z1349,Z1349⟩,⟨Z2199,(R (R Z5605 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u62 Z2964 62),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4556 u102 102),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5126,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5842,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3317,Z7601,Z3317,Z3317⟩⟩,⟨⟨Z883,(R (R Z4742 u76 76) u102 102),Z883,Z883⟩,⟨(R Z1788 u39 39),Z5264,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2550 113),Z6841,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3618⟩⟩,⟨⟨⟨Z139,Z3982,Z139,Z139⟩,⟨Z1140,(R (R (R Z4918 u60 60) u76 76) u124 124),Z1140,Z1140⟩,⟨(R u40 (R Z2052 u39 39) 40),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,⟨Z2809,Z7254,Z2809,Z2809⟩⟩,⟨⟨(R u103 Z335 103),Z4239,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u91 Z1394 91),(R (R (R Z5039 u60 60) u76 76) u124 124),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2229,(R (R Z5647 u60 60) u124 124),Z2229,Z2229⟩,⟨(R u91 Z3041 91),(R (R Z7443 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z567,(R Z4608 u102 102),Z567,Z567⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5174,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u109 Z2411 109),Z6743,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3372,(R (R Z7659 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z933,Z4769,Z933,Z933⟩,⟨(R u40 Z1824 40),(R (R Z5300 u60 60) u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2587 49),Z6883,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,Z4812,Z999,Z999⟩,⟨Z1858,Z5366,Z1858,Z1858⟩,⟨Z2651,(R (R Z6976 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R Z191 u76 76),(R Z4054 u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1198 u88 88),(R Z4961 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2159,Z5520,Z2159,Z2159⟩,⟨Z2835,(R (R Z7306 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4378,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1430,Z5072,Z1430,Z1430⟩,⟨Z2273,(R (R Z5744 u60 60) u124 124),Z2273,Z2273⟩,⟨Z3246,(R (R Z7481 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z4681 u60 60) u124 124),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R Z1654 u88 88),Z5207,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2495 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3463,Z7704,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,Z4858,Z1035,Z1035⟩,⟨Z1934,(R (R Z5405 u60 60) u124 124),Z1934,Z1934⟩,⟨(R u113 Z2708 113),Z7158,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z270,Z4124,Z270,Z270⟩,⟨Z1322,(R Z4986 u76 76),Z1322,Z1322⟩,⟨Z2181,(R (R Z5574 u60 60) u124 124),Z2181,Z2181⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7400 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z478,Z4531,Z478,Z478⟩,⟨(R u93 Z1490 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u62 Z3280 62),Z7546,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4712 u60 60) u124 124),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1736,Z5236,Z1736,Z1736⟩,⟨(R u113 Z2520 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,(R (R Z4898 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u103 Z2029 103),(R (R Z5440 u60 60) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2764,Z7222,Z2764,Z2764⟩⟩,⟨⟨Z305,Z4188,Z305,Z305⟩,⟨Z1354,(R Z5017 u76 76),Z1354,Z1354⟩,⟨Z2210,(R Z5619 u102 102),Z2210,Z2210⟩,⟨Z2992,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z513,(R (R Z4577 u60 60) u124 124),Z513,Z513⟩,⟨(R u93 Z1529 93),Z5143,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2359 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3325,(R (R Z7634 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z908,(R Z4750 u76 76),Z908,Z908⟩,⟨(R u103 Z1797 103),(R (R Z5274 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2554 113),Z6847,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩⟩,⟨⟨⟨Z160,Z4011,Z160,Z160⟩,⟨(R Z1144 u88 88),(R Z4926 u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2083,(R (R Z5491 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2815,Z7275,Z2815,Z2815⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4244 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u91 Z1401 91),(R Z5046 u76 76),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2238,(R (R Z5714 u60 60) u124 124),Z2238,Z2238⟩,⟨(R u91 Z3045 91),(R (R Z7448 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z574,(R (R (R Z4612 u60 60) u102 102) u124 124),Z574,Z574⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5180 u60 60) u124 124),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u109 Z2421 109),Z6753,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3393,(R (R Z7672 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z959,(R Z4775 u102 102),Z959,Z959⟩,⟨Z1828,Z5306,Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z6910,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,Z4784,Z969,Z969⟩,⟨Z1833,Z5322,Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z166,Z4032,Z166,Z166⟩,⟨Z1164,(R Z4936 u76 76),Z1164,Z1164⟩,⟨(R u109 Z2121 109),(R (R Z5500 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2820,Z7290,Z2820,Z2820⟩⟩,⟨⟨Z347,(R (R Z4304 u60 60) u124 124),Z347,Z347⟩,⟨(R u91 Z1406 91),(R Z5053 u76 76),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2243,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2243,Z2243⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z7456 u16 16) u80 80),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z585,Z4658,Z585,Z585⟩,⟨(R u93 Z1595 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u40 Z2440 40),Z6761,(R u40 Z2440 40),(R u40 Z2440 40)⟩,⟨Z3433,(R (R Z7679 u24 24) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1010 u24 24),Z4825,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1866 u104 104),Z5377,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2667,Z6994,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z226 65),(R Z4094 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z4970 u76 76) u102 102),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2166,Z5538,Z2166,Z2166⟩,⟨(R u40 Z2848 40),(R (R Z7334 u24 24) u88 88),(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩,⟨⟨(R u65 Z441 65),Z4418,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5081,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5757 u102 102),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3261 u125 125),Z7494,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4692,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5217,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3493,Z7748,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1040 u88 88),(R Z4869 u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z2015 103),(R (R Z5416 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2731 u125 125),(R (R Z7191 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z285,(R Z4156 u102 102),Z285,Z285⟩,⟨Z1335,(R (R Z5003 u76 76) u102 102),Z1335,Z1335⟩,⟨Z2186,(R (R Z5581 u60 60) u124 124),Z2186,Z2186⟩,⟨(R u113 Z2927 113),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z502,(R (R Z4542 u60 60) u124 124),Z502,Z502⟩,⟨(R u29 Z1502 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R Z5807 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3310,(R (R Z7568 u24 24) u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4728 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1759 u102 102),Z5243,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2527 49),(R (R Z6826 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1120,(R Z4907 u76 76),Z1120,Z1120⟩,⟨(R u40 Z2045 40),Z5460,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7233 u24 24) u88 88),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z328,Z4215,Z328,Z328⟩,⟨Z1359,(R (R Z5024 u76 76) u102 102),Z1359,Z1359⟩,⟨Z2217,(R (R Z5635 u60 60) u124 124),Z2217,Z2217⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7434 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z551,(R Z4594 u102 102),Z551,Z551⟩,⟨Z1553,(R (R Z5154 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2385 45),Z5865,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3334,(R (R Z7640 u24 24) u88 88),Z3334,Z3334⟩⟩,⟨⟨Z924,Z4757,Z924,Z924⟩,⟨Z1815,(R Z5281 u102 102),Z1815,Z1815⟩,⟨Z2574,Z6863,Z2574,Z2574⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,Z4798,Z985,Z985⟩,⟨(R u40 Z1837 40),Z5334,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2616 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z179,(R (R Z4039 u60 60) u124 124),Z179,Z179⟩,⟨Z1186,(R Z4948 u76 76),Z1186,Z1186⟩,⟨Z2136,(R (R Z5507 u60 60) u124 124),Z2136,Z2136⟩,⟨(R u103 Z2827 103),(R (R Z7297 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u40 Z366 40),Z4345,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u91 Z1410 91),Z5060,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2251,(R (R Z5735 u60 60) u124 124),Z2251,Z2251⟩,⟨(R Z3232 u61 61),(R (R Z7469 u16 16) u80 80),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z589,(R (R Z4662 u60 60) u124 124),Z589,Z589⟩,⟨(R Z1629 u16 16),Z5194,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2482 u104 104),Z6772,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3452,(R (R Z7686 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1019,Z4834,Z1019,Z1019⟩,⟨(R Z1870 u104 104),(R (R (R Z5387 u60 60) u102 102) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2676 u124 124),Z7054,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4108 u76 76),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R (R Z4976 u60 60) u76 76) u124 124),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2174,(R Z5553 u102 102),Z2174,Z2174⟩,⟨Z2867,(R (R Z7342 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z459,Z4443,Z459,Z459⟩,⟨(R u29 Z1474 29),Z5087,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 Z3267 62),(R (R Z7506 u24 24) u88 88),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4698 u60 60) u124 124),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5224,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z6801,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,Z7796,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R Z4875 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2022 103),(R (R Z5428 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u62 Z2745 62),(R (R Z7196 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R Z295 u102 102),Z4167,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1346,(R Z5008 u76 76),Z1346,Z1346⟩,⟨Z2192,Z5602,Z2192,Z2192⟩,⟨Z2946,(R (R Z7417 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z506 u76 76),Z4551,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1506 29),Z5121,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3314 u126 126),(R (R Z7575 u24 24) u88 88),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4737 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1763 u102 102),Z5261,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2531 49),Z6832,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3963 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1131,(R Z4915 u76 76),Z1131,Z1131⟩,⟨(R u40 Z2049 40),(R Z5474 u102 102),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2802,Z7241,Z2802,Z2802⟩⟩,⟨⟨Z332,Z4231,Z332,Z332⟩,⟨(R u91 Z1391 91),(R Z5036 u76 76),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2223,Z5642,Z2223,Z2223⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z7439 u16 16) u80 80),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4602 u102 102),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1567 29),(R Z5161 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),(R (R Z6719 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3352,(R (R Z7648 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z930,Z4763,Z930,Z930⟩,⟨Z1821,(R (R Z5295 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6874,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,Z4806,Z993,Z993⟩,⟨Z1852,Z5347,Z1852,Z1852⟩,⟨Z2647,(R (R Z6943 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R Z188 u76 76),Z4048,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1195 u88 88),(R (R Z4957 u76 76) u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2156,Z5516,Z2156,Z2156⟩,⟨Z2831,(R (R Z7302 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4359 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1424,Z5068,Z1424,Z1424⟩,⟨Z2260,(R (R Z5740 u60 60) u124 124),Z2260,Z2260⟩,⟨(R Z3237 u61 61),(R (R Z7474 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4671,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1639,Z5202,Z1639,Z1639⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3458,Z7693,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z61,Z3822,Z61,Z61⟩,⟨Z1029,Z4852,Z1029,Z1029⟩,⟨(R u40 Z1925 40),(R (R Z5400 u60 60) u124 124),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2680 u124 124),(R (R Z7112 u24 24) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z263,(R (R (R Z4112 u60 60) u76 76) u124 124),Z263,Z263⟩,⟨Z1316,(R (R Z4982 u76 76) u102 102),Z1316,Z1316⟩,⟨Z2178,(R (R Z5569 u60 60) u124 124),Z2178,Z2178⟩,⟨(R Z2888 u88 88),Z7387,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z473,Z4467,Z473,Z473⟩,⟨(R u93 Z1485 93),Z5096,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3274,(R (R Z7511 u24 24) u88 88),Z3274,Z3274⟩⟩,⟨⟨(R Z750 u13 13),Z4708,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1723,Z5231,Z1723,Z1723⟩,⟨(R u113 Z2517 113),Z6817,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3512,Z7834,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),(R (R Z4891 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5437,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u62 Z2751 62),(R (R Z7201 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4178 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1350,(R Z5014 u76 76),Z1350,Z1350⟩,⟨Z2205,Z5607,Z2205,Z2205⟩,⟨(R u62 Z2965 62),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z510,Z4563,Z510,Z510⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5139 u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2338 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3318,Z7612,Z3318,Z3318⟩⟩,⟨⟨Z894,(R Z4744 u76 76),Z894,Z894⟩,⟨Z1789,(R (R Z5265 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z6842,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3619⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,⟨Z1141,(R Z4920 u76 76),Z1141,Z1141⟩,⟨(R u40 (R Z2053 u39 39) 40),(R Z5480 u102 102),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R Z2810 u39 39),Z7259,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z336 103),Z4240,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u91 Z1395 91),(R Z5041 u76 76),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2235,Z5649,Z2235,Z2235⟩,⟨Z3042,(R (R Z7444 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z568,(R (R (R Z4609 u60 60) u102 102) u124 124),Z568,Z568⟩,⟨(R u93 Z1581 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),Z6748,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3373,(R (R Z7667 u24 24) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z934,Z4770,Z934,Z934⟩,⟨(R u40 Z1825 40),Z5302,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2588 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,Z4815,Z1003,Z1003⟩,⟨Z1859,Z5368,Z1859,Z1859⟩,⟨Z2660,(R (R Z6979 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R Z192 u76 76),(R Z4065 u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1199 u88 88),(R Z4962 u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2160,(R Z5533 u102 102),Z2160,Z2160⟩,⟨Z2840,Z7315,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),Z4380,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1440 91),Z5073,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2279,Z5746,Z2279,Z2279⟩,⟨Z3254,(R (R Z7482 u16 16) u80 80),Z3254,Z3254⟩⟩,⟨⟨(R Z696 u13 13),(R (R Z4682 u60 60) u124 124),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1655 u80 80),Z5209,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2505 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,Z7717,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1036 u88 88),(R Z4859 u102 102),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1936 40),Z5407,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2713 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z275,Z4138,Z275,Z275⟩,⟨Z1323,(R Z4987 u76 76),Z1323,Z1323⟩,⟨Z2182,Z5576,Z2182,Z2182⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7401 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z483,Z4534,Z483,Z483⟩,⟨(R u93 Z1493 93),Z5104,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R Z5801 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3284,Z7549,Z3284,Z3284⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4719,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1737,Z5237,Z1737,Z1737⟩,⟨(R u113 Z2521 113),(R (R Z6822 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1116 u24 24),Z4900,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u40 Z2041 40),Z5442,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2773,Z7224,Z2773,Z2773⟩⟩,⟨⟨Z308,Z4198,Z308,Z308⟩,⟨Z1355,(R (R (R Z5018 u60 60) u76 76) u124 124),Z1355,Z1355⟩,⟨Z2211,(R Z5620 u102 102),Z2211,Z2211⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z517,(R (R Z4578 u60 60) u124 124),Z517,Z517⟩,⟨(R u93 Z1531 93),Z5144,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3327,(R (R Z7636 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z920,Z4751,Z920,Z920⟩,⟨(R u103 Z1798 103),Z5276,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2555 113),Z6849,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩⟩,⟨⟨⟨Z161,(R Z4015 u102 102),Z161,Z161⟩,⟨(R Z1145 u88 88),(R (R Z4928 u76 76) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),Z5495,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2816 103),Z7278,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z343,Z4250,Z343,Z343⟩,⟨(R u91 Z1402 91),(R Z5047 u76 76),(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨Z2239,(R Z5718 u102 102),Z2239,Z2239⟩,⟨(R Z3046 u124 124),(R (R Z7450 u16 16) u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z575,(R Z4619 u102 102),Z575,Z575⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5182,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6755,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3395,(R (R Z7673 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z960 u27 27),Z4779,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u40 Z1829 40),(R (R Z5307 u60 60) u124 124),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2602 113),Z6914,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z970 91),Z4785,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1834,Z5323,Z1834,Z1834⟩,⟨(R u113 Z2613 113),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z173,Z4035,Z173,Z173⟩,⟨Z1167,(R Z4939 u76 76),Z1167,Z1167⟩,⟨(R u109 Z2122 109),Z5502,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2821 103),Z7291,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z353,Z4328,Z353,Z353⟩,⟨(R u91 Z1407 91),(R (R (R Z5055 u60 60) u76 76) u124 124),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2246,(R Z5724 u102 102),Z2246,Z2246⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7458 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R Z586 u16 16),Z4659,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1606,Z5189,Z1606,Z1606⟩,⟨(R Z2458 u16 16),(R (R Z6764 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3434,(R (R Z7681 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1014 u24 24),Z4827,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1867 u104 104),(R (R Z5379 u60 60) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2670,Z7017,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z227 65),(R Z4095 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),(R Z4973 u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,(R (R Z5539 u60 60) u124 124),Z2170,Z2170⟩,⟨(R u40 Z2852 40),(R (R Z7336 u24 24) u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u65 Z446 65),Z4419,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1468 29),Z5083,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R (R Z5758 u60 60) u102 102) u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3263 u125 125),Z7496,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4694,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5218,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3495,Z7749,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3855,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1041 u88 88),(R Z4871 u102 102),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z2016 103),(R Z5422 u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2734,(R (R Z7192 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z287,Z4162,Z287,Z287⟩,⟨Z1336,(R Z5005 u76 76),Z1336,Z1336⟩,⟨Z2187,(R (R Z5585 u60 60) u124 124),Z2187,Z2187⟩,⟨(R u113 Z2933 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z503,(R (R Z4543 u60 60) u124 124),Z503,Z503⟩,⟨(R u29 Z1503 29),Z5114,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z7571 u24 24) u88 88),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4733 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1760 u102 102),(R (R Z5244 u60 60) u124 124),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2528 49),(R (R Z6828 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1121 u24 24),(R Z4908 u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u40 Z2046 40),(R (R Z5461 u60 60) u124 124),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7236 u24 24) u88 88),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z329,(R Z4219 u102 102),Z329,Z329⟩,⟨(R u91 Z1388 91),(R (R Z5025 u76 76) u102 102),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2219,Z5638,Z2219,Z2219⟩,⟨Z2999,(R (R Z7435 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u91 Z554 91),(R Z4595 u102 102),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1555 29),(R Z5158 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R (R Z5867 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3337,(R (R Z7642 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z926,Z4758,Z926,Z926⟩,⟨Z1818,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1818,Z1818⟩,⟨Z2575,Z6864,Z2575,Z2575⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z4802,Z989,Z989⟩,⟨Z1846,(R (R Z5337 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2617 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z180,(R (R Z4040 u60 60) u124 124),Z180,Z180⟩,⟨Z1187,(R (R (R Z4949 u60 60) u76 76) u124 124),Z1187,Z1187⟩,⟨Z2150,Z5510,Z2150,Z2150⟩,⟨Z2828,(R (R Z7298 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4354,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u91 Z1411 91),Z5062,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2253,Z5737,Z2253,Z2253⟩,⟨(R Z3233 u61 61),(R (R Z7470 u16 16) u80 80),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4663 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1630 u16 16) u24 24),Z5197,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6776,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3454,(R (R Z7687 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z4835 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1871,(R Z5389 u102 102),Z1871,Z1871⟩,⟨Z2677,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z247,(R (R (R Z4109 u60 60) u76 76) u124 124),Z247,Z247⟩,⟨(R u93 Z1299 93),(R Z4978 u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2175,(R Z5554 u102 102),Z2175,Z2175⟩,⟨Z2868,Z7346,Z2868,Z2868⟩⟩,⟨⟨Z465,Z4452,Z465,Z465⟩,⟨(R u29 Z1477 29),Z5088,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2302 45),Z5778,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u62 Z3268 62),(R (R Z7507 u24 24) u88 88),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4699 u60 60) u124 124),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5226 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3503,Z7818,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4884,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2023 103),Z5432,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u62 Z2748 62),(R (R Z7197 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z296 u102 102),Z4168,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1347,(R (R (R Z5009 u60 60) u76 76) u124 124),Z1347,Z1347⟩,⟨Z2197,Z5603,Z2197,Z2197⟩,⟨(R u62 Z2953 62),(R (R Z7422 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z507 u76 76),Z4552,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5122,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5839,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R Z3315 u124 124),(R (R Z7577 u24 24) u88 88),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4738 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z5262,Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z6833,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3979,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1138,(R Z4916 u76 76),Z1138,Z1138⟩,⟨(R u40 Z2050 40),(R Z5475 u102 102),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2805,Z7243,Z2805,Z2805⟩⟩,⟨⟨(R u103 Z333 103),Z4232,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u91 Z1392 91),(R Z5037 u76 76),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2224,Z5643,Z2224,Z2224⟩,⟨Z3037,(R (R Z7440 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨(R u91 Z558 91),(R Z4606 u102 102),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1568 29),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),Z6724,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3357,(R (R Z7651 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z931,(R (R Z4765 u60 60) u124 124),Z931,Z931⟩,⟨Z1822,Z5297,Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6875,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,Z4809,Z997,Z997⟩,⟨Z1853,(R (R Z5349 u60 60) u124 124),Z1853,Z1853⟩,⟨(R Z2649 u60 60),(R (R Z6971 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4050 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1196 u88 88),(R Z4959 u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2157,Z5517,Z2157,Z2157⟩,⟨(R u103 Z2832 103),(R (R Z7303 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4367,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1425,Z5069,Z1425,Z1425⟩,⟨Z2269,Z5742,Z2269,Z2269⟩,⟨Z3242,(R (R Z7476 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4679,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1645,Z5203,Z1645,Z1645⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6782 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3460,Z7696,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,Z4854,Z1030,Z1030⟩,⟨(R u40 Z1927 40),Z5402,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2681,(R (R Z7117 u24 24) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z265,(R Z4118 u76 76),Z265,Z265⟩,⟨Z1317,(R Z4984 u76 76),Z1317,Z1317⟩,⟨Z2179,Z5571,Z2179,Z2179⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7398 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z475,(R Z4520 u102 102),Z475,Z475⟩,⟨(R u93 Z1486 93),Z5097,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),(R Z5797 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 Z3278 62),Z7513,(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4710 u60 60) u124 124),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1733,(R (R Z5232 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u113 Z2518 113),(R (R Z6818 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1091,(R (R Z4895 u60 60) u124 124),Z1091,Z1091⟩,⟨(R (R u103 Z2027 103) u104 104),Z5438,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u62 Z2752 62),Z7210,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z300,(R (R Z4179 u60 60) u124 124),Z300,Z300⟩,⟨Z1352,(R Z5015 u76 76),Z1352,Z1352⟩,⟨Z2207,(R (R Z5614 u60 60) u124 124),Z2207,Z2207⟩,⟨(R Z2970 u60 60),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z511 u76 76),Z4575,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1527 93),Z5141,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z5847 u60 60) u124 124),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3321,Z7618,Z3321,Z3321⟩⟩,⟨⟨Z906,(R Z4747 u76 76),Z906,Z906⟩,⟨(R Z1791 u39 39),Z5267,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2552 113),Z6843,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩⟩,⟨⟨⟨Z158,Z4006,Z158,Z158⟩,⟨(R Z1142 u88 88),(R Z4922 u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 (R Z2055 u39 39) 40),Z5489,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R Z2811 u39 39),Z7262,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z340,(R (R Z4242 u60 60) u124 124),Z340,Z340⟩,⟨(R u91 Z1396 91),(R Z5043 u76 76),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2236,(R (R Z5651 u60 60) u124 124),Z2236,Z2236⟩,⟨(R u91 Z3043 91),(R (R Z7446 u16 16) u80 80),(R u91 Z3043 91),(R u91 Z3043 91)⟩⟩,⟨⟨Z569,(R (R (R Z4610 u60 60) u102 102) u124 124),Z569,Z569⟩,⟨(R u93 Z1582 93),Z5178,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6749 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3385,(R (R Z7668 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z936,Z4771,Z936,Z936⟩,⟨Z1826,Z5303,Z1826,Z1826⟩,⟨(R u49 Z2589 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,(R Z4817 u102 102),Z1004,Z1004⟩,⟨Z1860,(R (R Z5370 u60 60) u124 124),Z1860,Z1860⟩,⟨Z2661,(R (R Z6981 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R Z193 u76 76),(R Z4070 u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1200,(R (R (R Z4963 u60 60) u76 76) u124 124),Z1200,Z1200⟩,⟨Z2162,Z5535,Z2162,Z2162⟩,⟨Z2841,Z7317,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z420 1),Z4407,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1441 91),Z5075,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R Z2289 u124 124),(R (R Z5747 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3258 u125 125),(R (R Z7483 u16 16) u80 80),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z714,(R (R Z4683 u60 60) u124 124),Z714,Z714⟩,⟨(R (R Z1656 u80 80) u88 88),Z5211,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,Z7722,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1037 u88 88),Z4864,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1937 40),Z5408,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2714 113),Z7177,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z276,Z4151,Z276,Z276⟩,⟨Z1327,(R (R (R Z4988 u60 60) u76 76) u124 124),Z1327,Z1327⟩,⟨Z2183,Z5577,Z2183,Z2183⟩,⟨(R u49 Z2895 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z491,Z4538,Z491,Z491⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5109,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u109 Z2322 109),(R Z5803 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3298,Z7551,Z3298,Z3298⟩⟩,⟨⟨(R Z776 u77 77),Z4720,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1752,(R Z5238 u102 102),Z1752,Z1752⟩,⟨(R u49 Z2524 49),(R (R Z6823 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1117 u24 24),(R (R Z4902 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u40 Z2042 40),(R Z5455 u102 102),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z7228 u24 24) u88 88),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z314,Z4202,Z314,Z314⟩,⟨Z1356,(R Z5020 u76 76),Z1356,Z1356⟩,⟨Z2212,(R Z5621 u102 102),Z2212,Z2212⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z519,(R (R Z4579 u60 60) u124 124),Z519,Z519⟩,⟨(R u93 Z1532 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z5859,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3328,(R (R Z7637 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z921,Z4752,Z921,Z921⟩,⟨Z1800,(R Z5278 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2556 113),Z6850,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩⟩,⟨⟨⟨Z163,(R Z4016 u102 102),Z163,Z163⟩,⟨Z1146,(R Z4930 u76 76),Z1146,Z1146⟩,⟨(R u109 Z2110 109),(R (R Z5496 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2817,Z7280,Z2817,Z2817⟩⟩,⟨⟨(R u103 Z344 103),Z4252,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u91 Z1403 91),(R (R (R Z5048 u60 60) u76 76) u124 124),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2240,(R Z5719 u102 102),Z2240,Z2240⟩,⟨(R u62 Z3169 62),(R (R Z7452 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z579,(R Z4620 u102 102),Z579,Z579⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5183,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6757,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3397,(R (R Z7674 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R Z962 u27 27),Z4780,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u40 Z1830 40),Z5309,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2603 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37646 ok37646)
