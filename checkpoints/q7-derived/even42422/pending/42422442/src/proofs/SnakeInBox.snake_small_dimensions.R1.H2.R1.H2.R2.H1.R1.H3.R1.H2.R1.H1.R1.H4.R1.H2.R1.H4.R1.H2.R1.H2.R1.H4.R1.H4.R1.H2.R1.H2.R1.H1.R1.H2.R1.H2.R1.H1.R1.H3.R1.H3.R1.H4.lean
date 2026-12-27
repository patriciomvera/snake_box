import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s28198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 7084306415907579953182) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14295801989) (lf 130851279847436) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 8781478938181588418608) (lf 15638257863) (lf 15638257863))) (node (node (lf 2751537159) (lf 810740302842593320) (lf 2751537159) (lf 2751537159)) (node (lf 8560118009301034123400) (lf 7895990184446622285868) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535523106831) (lf 82473304375316) (lf 44535523106831) (lf 44535523106831)) (lf 112434676543674628493180980)) (node (node (lf 711647915559436422) (lf 13690830915) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7084346957107568115856) (lf 123157382692916) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16577650887) (lf 108862657576996) (lf 16577650887) (lf 16577650887)) (lf 3547567)) (node (node (lf 5838659591) (lf 954842291477528592) (lf 5838659591) (lf 5838659591)) (node (lf 4362543145) (lf 6789041405042750504968) (lf 4362543145) (lf 4362543145)) (node (lf 193520556818524) (lf 130857722298476) (lf 193520556818524) (lf 193520556818524)) (lf 3547567))) (node (node (node (lf 1204363) (lf 819744752043212816) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447522) (lf 810734799580200990) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1712327) (lf 1153051256375050252) (lf 1712327) (lf 1712327)) (node (lf 15906726091) (lf 8707800052675719594040) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 1008900885470511148) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 112161729380396) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513262256791076880) (lf 1153011674492731412) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16577781975)) (node (node (lf 10035244958226898321416) (lf 1135023665269669972) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11363446580124630417428) (lf 963875879145553984) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 778315) (lf 134151559610406) (lf 778315) (lf 778315)) (lf 3408153)) (node (node (lf 3825393685) (lf 7084306414808068325404) (lf 3825393685) (lf 3825393685)) (node (lf 11585104751532353863706) (lf 129751499767816) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1892581) (lf 6789194542823244169252) (lf 1892581) (lf 1892581)) (lf 3178833))) (node (node (node (lf 9463472261) (lf 819744752848519196) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 1008893184392675358) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476048404616) (lf 130851414065166) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 139104127393965) (lf 9003074071839315427408) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093899) (lf 878307492533633076) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026049777679) (lf 105564793733166) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929188018558074372242) (lf 9003074038853966594068) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1711436586065756252)) (node (node (lf 936845489248239752) (lf 7084252365015470014480) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339772698647) (lf 117661435084876) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820749) (lf 127555697705016) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 10537312397) (lf 95667980976156) (lf 10537312397) (lf 10537312397)) (node (lf 4228309023) (lf 8707610875103090622472) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 1153022670682914852) (lf 7315726437) (lf 7315726437)) (lf 3490139))) (node (node (node (lf 1543626759) (lf 1135014318951071772) (lf 1543626759) (lf 1543626759)) (node (lf 101716168335497) (lf 7084369471799921393704) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082829) (lf 1153012773601722382) (lf 114912724082829) (lf 114912724082829)) (lf 131407344877742)) (node (node (lf 1171471) (lf 918839888039215168) (lf 1171471) (lf 1171471)) (node (lf 26941189365777) (lf 100067638165556) (lf 26941189365777) (lf 26941189365777)) (node (lf 14832803989) (lf 6493992586751244533782) (lf 14832803989) (lf 14832803989)) (lf 17249050849)) (node (node (lf 117108525670547) (lf 7084324422609508073488) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 738668406630473742) (lf 1515577) (lf 1515577)) (node (lf 9298167940976408625308) (lf 129755660517446) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3309875)) (node (node (lf 417827) (lf 7896125283639350624284) (lf 417827) (lf 417827)) (node (lf 614467) (lf 1153049057083326472) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 7305739406784581795878) (lf 15906676901) (lf 15906676901)) (lf 3178861)))) (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 92369580261406) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 9002749775282748817420) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 8560181059691454447664) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731907719) (lf 1134999476013858856) (lf 9731907719) (lf 9731907719)) (node (lf 1417261) (lf 810742496161595436) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 101165002326036) (lf 61028197523471) (lf 61028197523471)) (lf 1135041812513980628)) (node (node (lf 783713206178758790) (lf 116553870327875) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 864788446912512144) (lf 918834384776822838) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 135804116066455) (lf 130852890460196) (lf 135804116066455) (lf 135804116066455)) (lf 3293449)) (node (node (lf 118208171532435) (lf 117657408552976) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974313) (lf 9002677715489687502856) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321425) (lf 135255903092846) (lf 15101321425) (lf 15101321425)) (lf 3293509))) (node (node (node (lf 1597587) (lf 10939924496) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 7527091324072197799966) (lf 1384489) (lf 1384489)) (node (lf 1630345) (lf 9002677718788222386190) (lf 1630345) (lf 1630345)) (node (lf 68726792478797) (lf 8707908139066776682552) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42333143932939) (lf 13087637548) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304007577741) (lf 7896161321232462676012) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556881) (lf 7674638249566820237332) (lf 123709085556881) (lf 123709085556881)) (lf 7986913385)) (node (node (lf 97316511015053) (lf 14362001475) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622757) (lf 116561118134336) (lf 12416622757) (lf 12416622757)) (node (lf 1827037) (lf 107763951239216) (lf 1827037) (lf 1827037)) (lf 3391773)) (node (node (lf 1261038683465875464) (lf 92369446043676) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 2072769) (lf 17180983304) (lf 2072769) (lf 2072769)) (node (lf 1876131) (lf 8707655926492527198244) (lf 1876131) (lf 1876131)) (lf 3277139))) (node (node (node (lf 10000375941) (lf 918823944650850332) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 117658348077086) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 6125057700878335901710) (lf 15772262603) (lf 15772262603)) (lf 1135037413930401964)) (node (node (lf 95118293082253) (lf 954862082686738484) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943849737030778894) (lf 9298077843139431333934) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995510293) (lf 90170020102166) (lf 51132995510293) (lf 51132995510293)) (lf 141304224653533)) (node (node (lf 14161191059) (lf 85771570872336) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 14227767374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241755165) (lf 135252279214136) (lf 6241755165) (lf 6241755165)) (lf 3326245)) (node (node (lf 10551960965571011592206) (lf 98966515908636) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047669808) (lf 7305703361494888349704) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852630117) (lf 9076689887159191650340) (lf 7852630117) (lf 7852630117)) (lf 3440993))) (node (node (node (lf 4764917767) (lf 878301993499017246) (lf 4764917767) (lf 4764917767)) (node (lf 97318121808009) (lf 864783492666884136) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306960662733) (lf 7674638246268285353998) (lf 130306960662733) (lf 130306960662733)) (lf 135256306770130)) (node (node (lf 25840603750411) (lf 12886237248) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737416605737) (lf 105565196386356) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704470204565) (lf 8781388851895389683734) (lf 134704470204565) (lf 134704470204565)) (lf 141304157438144)) (node (node (lf 810733704834072708) (lf 9297942718657935556624) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543159) (lf 13959299099) (lf 4362543159) (lf 4362543159)) (node (lf 6510338079) (lf 17181491270) (lf 6510338079) (lf 6510338079)) (lf 3424567)) (node (node (lf 29140078370853) (lf 963856087936253980) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 81373255860236) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 8560172046994641551398) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162479)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 774706002561171486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664488512300269574) (lf 7231952416195958210572) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 9003074054247129382960) (lf 1908841) (lf 1908841))) (node (node (lf 11342520453) (lf 819749701120606252) (lf 11342520453) (lf 11342520453)) (node (lf 26941055082509) (lf 9297969755648862617644) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 127553281785876) (lf 1712209) (lf 1712209)) (lf 1135041811574325428)) (node (node (lf 44531361898509) (lf 639043) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031301390908245950482) (lf 116560447045686) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1843415) (lf 96768163708966) (lf 1843415) (lf 1843415)) (lf 3178765)) (node (node (lf 118209782210711) (lf 6346391615862070296604) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717040857256) (lf 90169080578056) (lf 101717040857256) (lf 101717040857256)) (node (lf 17248821469) (lf 17181884534) (lf 17248821469) (lf 17248821469)) (lf 3227975))) (node (node (node (lf 1409359877) (lf 1134986279256612880) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 7822284265248361283614) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027366537) (lf 90169483231246) (lf 14027366537) (lf 14027366537)) (node (lf 68726792429613) (lf 9002947964452679057476) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 42334217707533) (lf 819750800632234030) (lf 42334217707533) (lf 42334217707533)) (node (lf 15906218125) (lf 123156845821996) (lf 15906218125) (lf 15906218125)) (node (lf 5839167571) (lf 8560117993903508357140) (lf 5839167571) (lf 5839167571)) (lf 206716105818168)) (node (node (lf 114910844559503) (lf 15033172035) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702591025317) (lf 123158187999296) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827019) (lf 129754184122416) (lf 1827019) (lf 1827019)) (lf 3522845)) (node (node (lf 253979) (lf 7527046286976412385308) (lf 253979) (lf 253979)) (node (lf 1417373) (lf 8560027915313891016712) (lf 1417373) (lf 1417373)) (node (lf 1892515) (lf 1153018272636338212) (lf 1892515) (lf 1892515)) (lf 3539285))) (node (node (node (lf 13221666949) (lf 954852741669879836) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 94569274638376) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710733) (lf 7305649321597894688782) (lf 59928551710733) (lf 59928551710733)) (lf 61030076637231)) (node (node (lf 112710479093893) (lf 12080930868) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384938639) (lf 116559910174766) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879316) (lf 108861718052886) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1153060609204256988)) (node (node (lf 1946329107) (lf 6715326490739862650896) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669479) (lf 15033172046) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980386013) (lf 127556503011396) (lf 16980386013) (lf 16980386013)) (lf 3309863)) (node (node (lf 10671538318) (lf 7527136358968959959068) (lf 10671538318) (lf 10671538318)) (node (lf 12953526449) (lf 1153018270757289992) (lf 12953526449) (lf 12953526449)) (node (lf 7852564517) (lf 1153055656032239652) (lf 7852564517) (lf 7852564517)) (lf 3162467))) (node (node (node (lf 11208302727) (lf 963877533244899358) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222793) (lf 7822338313941447966760) (lf 101716705222793) (lf 101716705222793)) (node (lf 8707854109071898132676) (lf 8781478919489890746382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727329415253)) (node (node (lf 87420906365067) (lf 1135012667535679552) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524526761) (lf 112162266251316) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232641372183) (lf 7305739397988488773654) (lf 52232641372183) (lf 52232641372183)) (lf 3219847)) (node (node (lf 7822230220957683957892) (lf 7527091316375616405520) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 466999) (lf 16509788278) (lf 466999) (lf 466999)) (node (lf 15101321431) (lf 134154378182736) (lf 15101321431) (lf 15101321431)) (lf 3506491)) (node (node (lf 88255274414891845003001860) (lf 9298113862040845713436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953868503918561476612) (lf 91268860657676) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274535) (lf 1153035864956862502) (lf 7047274535) (lf 7047274535)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 774708755769425936) (lf 1138823) (lf 1138823)) (node (lf 96218610196615) (lf 7084333437505344225310) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027382981) (lf 1153029266142167052) (lf 14027382981) (lf 14027382981)) (node (lf 128108541542568) (lf 9002893914660080746552) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5033271307) (lf 94568939372588) (lf 5033271307) (lf 5033271307)) (node (lf 11068262641749675245580) (lf 9297978762848117375020) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750395921) (lf 135249863294996) (lf 53331750395921) (lf 53331750395921)) (lf 7986667575)) (node (node (lf 26939175837705) (lf 1008922877850550356) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412517) (lf 918839882334961728) (lf 64324987412517) (lf 64324987412517)) (node (lf 761939) (lf 114360350015526) (lf 761939) (lf 761939)) (lf 3457297)) (node (node (lf 963870386419851410) (lf 7822131141761518780444) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516139) (lf 107761266884616) (lf 516139) (lf 516139)) (node (lf 843877) (lf 7305658340891777351716) (lf 843877) (lf 843877)) (lf 3490125))) (node (node (node (lf 4630618117) (lf 878296495806578716) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 112160789856286) (lf 31338833174537) (lf 31338833174537)) (node (lf 1908945) (lf 108861181181966) (lf 1908945) (lf 1908945)) (node (lf 139104127639757) (lf 1153035867104346182) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81000834017446539126980612) (lf 13087653934) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 98967723868206) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916691) (lf 9002893894868871446548) (lf 14295916691) (lf 14295916691)) (lf 1024123)) (node (node (lf 936828446616682632) (lf 16912449603) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322458773) (lf 13690847308) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321749) (lf 17181311024) (lf 6510321749) (lf 6510321749)) (lf 3473695)) (node (node (lf 1279038238836817932) (lf 9297933718055750565916) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592311) (lf 6789149491433807593480) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 8707691955289546227748) (lf 1990851) (lf 1990851)) (lf 3539287))) (node (node (node (lf 1006706695) (lf 10940022812) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 7084360464600666636328) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 1153011674090078222) (lf 59928551661581) (lf 59928551661581)) (lf 13503516619794991923246)) (node (node (lf 7527046280383705464964) (lf 100066497511478) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071953480082833550) (lf 123156980039726) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16443416787) (lf 130851950936086) (lf 16443416787) (lf 16443416787)) (lf 17181884654)) (node (node (lf 5704425477) (lf 6715371526736136437776) (lf 5704425477) (lf 5704425477)) (node (lf 135252279746726) (lf 138552693194836) (lf 135252279746726) (lf 135252279746726)) (node (lf 14832803997) (lf 135253084520516) (lf 14832803997) (lf 14832803997)) (lf 3506477)) (node (node (lf 122056462221454) (lf 105563585773596) (lf 122056462221454) (lf 122056462221454)) (node (lf 140750441873584) (lf 8560117987306438590472) (lf 140750441873584) (lf 140750441873584)) (node (lf 15638241477) (lf 8560081975002093977638) (lf 15638241477) (lf 15638241477)) (lf 3178857))) (node (node (node (lf 11208417415) (lf 1134996726899245086) (lf 11208417415) (lf 11208417415)) (node (lf 6789194545579406164104) (lf 117659019165736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8707854107422429315212) (lf 9003074035555431710734) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389566517)) (node (node (lf 96217938927759) (lf 963882483530252364) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751783057) (lf 1135006070466002996) (lf 106114751783057) (lf 106114751783057)) (node (lf 12618104422856248573974) (lf 91270471270436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3350935)) (node (node (lf 5838659603) (lf 8265006115321614434320) (lf 5838659603) (lf 5838659603)) (node (lf 3825639465) (lf 140751448006736) (lf 3825639465) (lf 3825639465)) (node (lf 14967038111) (lf 130857453863016) (lf 14967038111) (lf 14967038111)) (lf 3440961)) (node (node (lf 99517145063557) (lf 138548935098396) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295867589) (lf 108861046964236) (lf 14295867589) (lf 14295867589)) (node (lf 7986798631) (lf 7305739412282139934768) (lf 7986798631) (lf 7986798631)) (lf 3408249))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 8412490009117514285188) (lf 756691604051656734) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369543813) (lf 134149814779916) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 9076626843361478115376) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140924421) (lf 864783498371137576) (lf 1140924421) (lf 1140924421)) (node (lf 8560118009301034107016) (lf 95669054717996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 61028331806735) (lf 90169885884436) (lf 61028331806735) (lf 61028331806735)) (lf 139104664576213)) (node (node (lf 783705509597364358) (lf 13691805772) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 864788446912544936) (lf 138550545711156) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430036119) (lf 114360215797796) (lf 14430036119) (lf 14430036119)) (lf 3383707)) (node (node (lf 5838921751) (lf 9664315408) (lf 5838921751) (lf 5838921751)) (node (lf 532537) (lf 1152999579059339272) (lf 532537) (lf 532537)) (node (lf 1585320401457348688) (lf 134156257230956) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178821))) (node (node (node (lf 1335435) (lf 864780748316999696) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 7822230222052832739358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077639) (lf 1153052355886694412) (lf 15638077639) (lf 15638077639)) (node (lf 16040943819) (lf 8781587028970692018232) (lf 16040943819) (lf 16040943819))) (node (node (lf 111060205011083) (lf 11543085091) (lf 111060205011083) (lf 111060205011083)) (node (lf 130304007577765) (lf 963864884029276204) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513262256791060496) (lf 9002758786880050085908) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 16577781943)) (node (node (lf 10035389073414974177288) (lf 1135023662652096579) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11363716797751741530148) (lf 1008911876090347584) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1007711) (lf 135251071254566) (lf 1007711) (lf 1007711)) (lf 3424537)) (node (node (lf 3825393673) (lf 7527028272577902870556) (lf 3825393673) (lf 3825393673)) (node (lf 1581237) (lf 130851011411976) (lf 1581237) (lf 1581237)) (node (lf 1925349) (lf 7231916400593078714404) (lf 1925349) (lf 1925349)) (lf 3211601))) (node (node (node (lf 10000343173) (lf 864780749122306076) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 10603839518) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302231115) (lf 134149948997646) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930598604) (lf 1153051260938453072) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 86321394720901) (lf 918833290969448500) (lf 86321394720901) (lf 86321394720901)) (node (lf 91276186993368266130636814) (lf 918829986730311726) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1744981) (lf 1153051256911921172) (lf 1744981) (lf 1744981)) (lf 1711436586065690716)) (node (node (lf 1204243) (lf 7526974222785304559632) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 9298122895628379537484) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369941) (lf 129754720993336) (lf 8389369941) (lf 8389369941)) (lf 3227941)) (node (node (lf 120956816359564) (lf 9297942725255005323292) (lf 120956816359564) (lf 120956816359564)) (node (lf 4228243487) (lf 1153012773199069192) (lf 4228243487) (lf 4228243487)) (node (lf 7852597349) (lf 7305793448880598712356) (lf 7852597349) (lf 7852597349)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 783715955963707422) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160359) (lf 819747496393097256) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713566560397) (lf 6789194530728616263694) (lf 112713566560397) (lf 112713566560397)) (lf 7852679219)) (node (node (lf 25840603766799) (lf 918841539252813888) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416622121) (lf 7527136372163099492404) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416773) (lf 6789140491931134230550) (lf 16443416773) (lf 16443416773)) (lf 17249050817)) (node (node (lf 117110136283283) (lf 774698305979777040) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 738668412469018638) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 130855172161606) (lf 1826911) (lf 1826911)) (lf 3391797)) (node (node (lf 1351843) (lf 112160655638556) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 78074720927756) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 7674674288259443916838) (lf 16443547845) (lf 16443547845)) (lf 3195245)))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 6641602572536254922782) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687948871) (lf 7674593209172499939340) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 9002902917461288992816) (lf 16577781959) (lf 16577781959))) (node (node (lf 11342520455) (lf 783720904101576748) (lf 11342520455) (lf 11342520455)) (node (lf 24741897609229) (lf 7896017206044386557996) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 107762072190996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1135041812513980596)) (node (node (lf 1187857) (lf 116561319460942) (lf 1187857) (lf 1187857)) (node (lf 864788446778294416) (lf 112162400469046) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9076798001593970114710) (lf 134151425392676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217)) (node (node (lf 118209782145171) (lf 123154966773776) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719529) (lf 82472499068936) (lf 106115288719529) (lf 106115288719529)) (node (lf 17248821471) (lf 17181818990) (lf 17248821471) (lf 17248821471)) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 9664225296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 100066161770526) (lf 26940786663461) (lf 26940786663461)) (node (lf 15637995657) (lf 82472901722126) (lf 15637995657) (lf 15637995657)) (node (lf 68726792478765) (lf 8781695115361749106744) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42334217674763) (lf 1135001675037114412) (lf 42334217674763) (lf 42334217674763)) (node (lf 11611185293) (lf 116559775957036) (lf 11611185293) (lf 11611185293)) (node (lf 15101206673) (lf 8560081965106489327636) (lf 15101206673) (lf 15101206673)) (lf 7986913337)) (node (node (lf 114908697059469) (lf 14362894422) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622741) (lf 9298113881832055013440) (lf 12416622741) (lf 12416622741)) (node (lf 1810643) (lf 108863462883376) (lf 1810643) (lf 1810643)) (lf 3440925)) (node (node (lf 153935386165256) (lf 6641602571436743295004) (lf 153935386165256) (lf 153935386165256)) (node (lf 1482925) (lf 6125057697579801018376) (lf 1482925) (lf 1482925)) (node (lf 1925351) (lf 8781442902787499622436) (lf 1925351) (lf 1925351)) (lf 3375445))) (node (node (node (lf 11074117765) (lf 918841536836894748) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061833) (lf 9298122870339612098590) (lf 31339370061833) (lf 31339370061833)) (node (lf 13758980235) (lf 6493992582353198022670) (lf 13758980235) (lf 13758980235)) (lf 9298226494919463764140)) (node (node (lf 112710479126669) (lf 963869287243235380) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524477583) (lf 963865983540903982) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135043605) (lf 96767089967126) (lf 64327135043605) (lf 64327135043605)) (lf 17249050861)) (node (node (lf 14161207443) (lf 9297861653864642740240) (lf 14161207443) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 1135023662652096590) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8389369885) (lf 17181376568) (lf 8389369885) (lf 8389369885)) (lf 3162407)) (node (node (lf 10551960982613777399830) (lf 9297969746852769595420) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028280) (lf 7674638242969750470664) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315693637) (lf 8707908128071660404772) (lf 7315693637) (lf 7315693637)) (lf 3490145))) (node (node (node (lf 4765048839) (lf 864780749256523806) (lf 4765048839) (lf 4765048839)) (node (lf 128104984289445) (lf 7822284270745919422504) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323533) (lf 8781442890692871716878) (lf 130306155323533) (lf 130306155323533)) (lf 2007157)) (node (node (lf 43433863667727) (lf 12885450816) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941055115281) (lf 9298023803242437673012) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002017000365523092) (lf 9076536757075279380502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162371)) (node (node (lf 954848892909928580) (lf 810727102998806544) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543159) (lf 13959651408) (lf 4362543159) (lf 4362543159)) (node (lf 6376054863) (lf 127557308317776) (lf 6376054863) (lf 6376054863)) (lf 3359035)) (node (node (lf 29140078338053) (lf 10469621788) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 7231790286609372577804) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 8560226090190170095654) (lf 1892455) (lf 1892455)) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 7895981169550786134046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736546106338197510) (lf 7674674273965792755724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621353597059760168) (lf 1153055656837546032) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 11342585993) (lf 864785697394393132) (lf 11342585993) (lf 11342585993)) (node (lf 59926672416805) (lf 7527091331768779194412) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412365) (lf 129752305074196) (lf 53331750412365) (lf 53331750412365)) (lf 2023543)) (node (node (lf 26939175854089) (lf 1597518) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (node (lf 1843413) (lf 101166210285606) (lf 1843413) (lf 1843413)) (lf 3244301)) (node (node (lf 118209782145159) (lf 6641539521041959993372) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532897448) (lf 91268592222216) (lf 105565532897448) (lf 105565532897448)) (node (lf 141302345474257) (lf 6494001601647080685604) (lf 141302345474257) (lf 141302345474257)) (lf 3293511))) (node (node (node (lf 2483101701) (lf 734173611149213724) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061863) (lf 8265006123018195828766) (lf 31339370061863) (lf 31339370061863)) (node (lf 1908933) (lf 96766553096206) (lf 1908933) (lf 1908933)) (node (lf 68726792233005) (lf 1153035866970128452) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957888517) (lf 864786796906020910) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062946280693858444) (lf 138550008840236) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 102158438002440724053245970) (lf 9002839851673342902292) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1693418338862825528)) (node (node (lf 97316510998665) (lf 15033983072) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025301) (lf 138551351017536) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728715) (lf 130853695766576) (lf 1728715) (lf 1728715)) (lf 3359007)) (node (node (lf 221195) (lf 774704903049543708) (lf 221195) (lf 221195)) (node (lf 2072749) (lf 8707601867903835865096) (lf 2072749) (lf 2072749)) (node (lf 1990891) (lf 7231952429390097743908) (lf 1990891) (lf 1990891)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 954870333855924252) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 783718699374067752) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928820162629) (lf 8560027918612425900046) (lf 59928820162629) (lf 59928820162629)) (lf 61029808201775)) (node (node (lf 112711552966797) (lf 1135006073083625524) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768768655502) (lf 9298113871936450363438) (lf 96768768655502) (lf 96768768655502)) (node (lf 12544308434414017740820) (lf 114359276273686) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17249001711)) (node (node (lf 1946329093) (lf 7084261372214724771856) (lf 1946329093) (lf 1946329093)) (node (lf 135802102669463) (lf 16912449614) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 129755526299716) (lf 15101304989) (lf 15101304989)) (lf 3326247)) (node (node (lf 122056462221454) (lf 864776895597117468) (lf 122056462221454) (lf 122056462221454)) (node (lf 17248559289) (lf 7231952413996934955016) (lf 17248559289) (lf 17248559289)) (node (lf 6778560549) (lf 6789194543922755797030) (lf 6778560549) (lf 6778560549)) (lf 3195235))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (node (lf 128105521225897) (lf 11274928168) (lf 128105521225897) (lf 128105521225897)) (node (lf 8117504253868195217548) (lf 1153029266276384782) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727329415221)) (node (node (lf 96216999387275) (lf 1135014321366990912) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524526737) (lf 9298077846437966217268) (lf 97318524526737) (lf 97318524526737)) (node (lf 65426780905495) (lf 7674674279463350894614) (lf 65426780905495) (lf 65426780905495)) (lf 3260675)) (node (node (lf 954862087519248516) (lf 100065222246416) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35737953542185) (lf 828759092217905179) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843423) (lf 135253889826896) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 99517413531813) (lf 117658213859356) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940561512599404548) (lf 96766418878476) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927751) (lf 8707908129171172032550) (lf 7449927751) (lf 7449927751)) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 774698305241579536) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 7895990176750040891422) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630405) (lf 8781587004781436207116) (lf 1630405) (lf 1630405)) (node (lf 7449976939) (lf 8560181064089500958776) (lf 7449976939) (lf 7449976939))) (node (node (lf 80396297311661228071944203) (lf 954857689941966892) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11068532859376786292772) (lf 7527136367765052981292) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1513262256791076940) (lf 17181081620) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 16577880279)) (node (node (lf 44531361882121) (lf 14228414548) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 112163071557696) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007709) (lf 127554489745446) (lf 1007709) (lf 1007709)) (lf 3522833)) (node (node (lf 963870385950048390) (lf 86871887822876) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516123) (lf 108860778528776) (lf 516123) (lf 516123)) (node (lf 876645) (lf 8560036937906308562980) (lf 876645) (lf 876645)) (lf 3359055))) (node (node (node (lf 2483200005) (lf 783715955829489692) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999399) (lf 9298077834343338311710) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712265) (lf 114358739402766) (lf 1712265) (lf 1712265)) (node (lf 130307900154029) (lf 9003074066341757288518) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 86321394720907) (lf 819754099167117364) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026184060943) (lf 100067235512366) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309215443) (lf 9002902902068126203924) (lf 16309215443) (lf 16309215443)) (lf 2072701)) (node (node (lf 7674638247921714299016) (lf 16913031292) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1098979476296204436) (lf 1135019264605536332) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510321741) (lf 107764488110136) (lf 6510321741) (lf 6510321741)) (lf 3490079)) (node (node (lf 10478164980977407000588) (lf 6641611578635998052380) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592303) (lf 7305658325498614562824) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 8781478931584518651940) (lf 1990819) (lf 1990819)) (lf 3391835))) (node (node (node (lf 1543577607) (lf 10469531676) (lf 1543577607) (lf 1543577607)) (node (lf 101716705222823) (lf 7822230227550390878248) (lf 101716705222823) (lf 101716705222823)) (node (lf 100344237589254090412032012) (lf 7305658328797149446158) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1648378493358686254)) (node (node (lf 7527046286980976582794) (lf 963877534855512118) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 138550143057966) (lf 1450033) (lf 1450033)) (node (lf 14295916693) (lf 135249997512726) (lf 14295916693) (lf 14295916693)) (lf 17181884638)) (node (node (lf 5704687637) (lf 7084306408210998558736) (lf 5704687637) (lf 5704687637)) (node (lf 135252279746710) (lf 123159664394326) (lf 135252279746710) (lf 135252279746710)) (node (lf 16980353229) (lf 17181474884) (lf 16980353229) (lf 16980353229)) (lf 3359023)) (node (node (lf 303139) (lf 9298023790048298139676) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 8707691939896383438856) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 9002803832771928522790) (lf 15638241445) (lf 15638241445)) (lf 3211625))) (node (node (node (lf 13355901063) (lf 1134993975838007326) (lf 13355901063) (lf 13355901063)) (node (lf 8560118009301034123428) (lf 123156577386536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854109071898083468) (lf 1153051256509267982) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852564533)) (node (node (lf 96217938911371) (lf 1008918479804039244) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318390276241) (lf 116560312827956) (lf 97318390276241) (lf 97318390276241)) (node (lf 16577650899) (lf 96768029491236) (lf 16577650899) (lf 16577650899)) (lf 3449251)) (node (node (lf 2080563207) (lf 105562780467216) (lf 2080563207) (lf 2080563207)) (node (lf 3825639465) (lf 76974940848136) (lf 3825639465) (lf 3825639465)) (node (lf 1826975) (lf 134155988795496) (lf 1826975) (lf 1826975)) (lf 3473729)) (node (node (lf 125906229469349) (lf 6346436652957855711262) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369609413) (lf 114358605185036) (lf 15369609413) (lf 15369609413)) (node (lf 6912794663) (lf 7674674293757002055728) (lf 6912794663) (lf 6912794663)) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 7822176178857304195102) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377247941) (lf 135249326424076) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 8560172052492199690288) (lf 16577847527) (lf 16577847527))) (node (node (lf 2751602697) (lf 11275624488) (lf 2751602697) (lf 2751602697)) (node (lf 3154485291) (lf 6715425585324827770924) (lf 3154485291) (lf 3154485291)) (node (lf 61028197556295) (lf 91269397528596) (lf 61028197556295) (lf 61028197556295)) (lf 139104664461525)) (node (node (lf 783713206245908618) (lf 1135019264605519939) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 797232803100295312) (lf 7527136373262611120182) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16577650839) (lf 127554355527716) (lf 16577650839) (lf 16577650839)) (lf 3178761)) (node (node (lf 47832447049751) (lf 1134986279256702992) (lf 47832447049751) (lf 47832447049751)) (node (lf 466985) (lf 81372987424776) (lf 466985) (lf 466985)) (node (lf 193520556818512) (lf 135255768875116) (lf 193520556818512) (lf 193520556818512)) (lf 3195205))) (node (node (node (lf 1597579) (lf 918813493921603600) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 98966650126366) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027382921) (lf 81373390077966) (lf 14027382921) (lf 14027382921)) (node (lf 130857723322570) (lf 9002947957855609290808) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 1155085) (lf 11544059948) (lf 1155085) (lf 1155085)) (node (lf 11879686285) (lf 11543363628) (lf 11879686285) (lf 11879686285)) (node (lf 15101206733) (lf 6789194534027151147028) (lf 15101206733) (lf 15101206733)) (lf 16577650871)) (node (node (lf 10035389090457605750796) (lf 1135023667417153620) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11363716797751741530132) (lf 12885540928) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 680011) (lf 17181229094) (lf 680011) (lf 680011)) (lf 3490073)) (node (node (lf 3825377289) (lf 7822176177757792567324) (lf 3825377289) (lf 3825377289)) (node (lf 1581229) (lf 134149546344456) (lf 1581229) (lf 1581229)) (node (lf 1990885) (lf 7305703376888051138596) (lf 1990885) (lf 1990885)) (lf 3244369))) (node (node (node (lf 11074084997) (lf 864776894858919964) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 1134993975838097438) (lf 31338833158153) (lf 31338833158153)) (node (lf 5167996939) (lf 135249460641806) (lf 5167996939) (lf 5167996939)) (node (lf 1135037413930598572) (lf 9003074085033454960744) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95117487743109) (lf 918841538447507508) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122169894) (lf 7822338317239982850094) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327135158341) (lf 9076897043945958047764) (lf 64327135158341) (lf 64327135158341)) (lf 141304224719085)) (node (node (lf 1543675923) (lf 702640711941718032) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 123158993305676) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820701) (lf 130854232637496) (lf 6241820701) (lf 6241820701)) (lf 3260709)) (node (node (lf 1302559) (lf 7527082315773431414812) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 6789194527430081380360) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 8560172045895129923620) (lf 7047258181) (lf 7047258181)) (lf 3375457))) (node (node (node (lf 4764852231) (lf 810737553727979550) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402121) (lf 100066832859176) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871693) (lf 7231916388498450808846) (lf 130305886871693) (lf 130305886871693)) (lf 16577896691)) (node (node (lf 43432789811215) (lf 105564055650368) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189333009) (lf 7822284277342989189172) (lf 26941189333009) (lf 26941189333009)) (node (lf 14295802005) (lf 7305649325995941199894) (lf 14295802005) (lf 14295802005)) (lf 17248821441)) (node (node (lf 117108525670533) (lf 94567664025616) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655861) (lf 11811553307) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 134153707094086) (lf 6510338135) (lf 6510338135)) (lf 3424565)) (node (node (lf 1368227) (lf 9298077833243826683932) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 7674485122781442850828) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 8560118003799113007142) (lf 16443547813) (lf 16443547813)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 7084324430306089467934) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834057990151) (lf 9002803818478277361676) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 8560226095687728234544) (lf 16577781927) (lf 16577781927))) (node (node (lf 92918464454789) (lf 810742501865848876) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403964965) (lf 8264952087519248678956) (lf 59926403964965) (lf 59926403964965)) (node (lf 100948774286038799349235726) (lf 108861583835156) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1135041812513849524)) (node (node (lf 9346855575561) (lf 117660831105102) (lf 9346855575561) (lf 9346855575561)) (node (lf 3691421747) (lf 9298077847537477845046) (lf 3691421747) (lf 3691421747)) (node (lf 15101255893) (lf 135250937036836) (lf 15101255893) (lf 15101255893)) (lf 3457291)) (node (node (lf 100615985488007) (lf 138548129792016) (lf 100615985488007) (lf 100615985488007)) (node (lf 864792845495992488) (lf 6124994647185017716744) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 141302345490641) (lf 135256305746036) (lf 141302345490641) (lf 141302345490641)) (lf 3162439))) (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 7527136360068471586846) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712325) (lf 6051207674188580175886) (lf 1712325) (lf 1712325)) (node (lf 59930564993069) (lf 1153055657374416952) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 24740957921293) (lf 1135014320024813612) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218149) (lf 117659287601196) (lf 15906218149) (lf 15906218149)) (node (lf 123159329734800) (lf 9002803822876323872788) (lf 123159329734800) (lf 123159329734800)) (lf 7986815033)) (node (node (lf 97316511015049) (lf 15033172003) (lf 97316511015049) (lf 97316511015049)) (node (lf 16443187381) (lf 117660629778496) (lf 16443187381) (lf 16443187381)) (node (lf 1810635) (lf 114361021104176) (lf 1810635) (lf 1810635)) (lf 3473693)) (node (node (lf 153935386148872) (lf 6715389547731715719196) (lf 153935386148872) (lf 153935386148872)) (node (lf 1482909) (lf 6493992579054663139336) (lf 1482909) (lf 1482909)) (node (lf 1990887) (lf 9002803831672416895012) (lf 1990887) (lf 1990887)) (lf 3391829))) (node (node (node (lf 13221601413) (lf 89620667285532) (lf 13221601413) (lf 13221601413)) (node (lf 57728186064937) (lf 123155906297886) (lf 57728186064937) (lf 57728186064937)) (node (lf 1053954476615417994) (lf 6789140487533087719438) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1135037413527748780)) (node (node (lf 112711552868493) (lf 1008905283517022260) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221927) (lf 1008901980485697582) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308438262509879364) (lf 101165136543766) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980549869)) (node (node (lf 115458788458643) (lf 6198817656675055681552) (lf 115458788458643) (lf 115458788458643)) (node (lf 93696104730989123407757334) (lf 14362001486) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305045) (lf 108864805060676) (lf 15101305045) (lf 15101305045)) (lf 3211559)) (node (node (lf 10551960982613777399822) (lf 7527091322972686172188) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028272) (lf 8560081958509419560968) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693605) (lf 1153049058962374692) (lf 7315693605) (lf 7315693605)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 89620801503262) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 7896071247040891846696) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793800333) (lf 7674674275065304383502) (lf 121509793800333) (lf 121509793800333)) (lf 8389566579)) (node (node (lf 81605370723237347941498886) (lf 13087801408) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 35737416605713) (lf 918833285265195060) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761367) (lf 1153011674626949142) (lf 1761367) (lf 1761367)) (lf 3187075)) (node (node (lf 954862087519248530) (lf 98965710602256) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825655849) (lf 16375513115) (lf 3825655849) (lf 3825655849)) (node (lf 6376054815) (lf 129756331606096) (lf 6376054815) (lf 6376054815)) (lf 3391803)) (node (node (lf 55528894341157) (lf 1134992876326469660) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 1153002877862707212) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 8707800042780114944038) (lf 7449944167) (lf 7449944167)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 112163272884259) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 94568603549726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504384708614) (lf 8707691942095406694412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257833) (lf 7674728341350577111096) (lf 15638257833) (lf 15638257833))) (node (node (lf 756683911430455428) (lf 878307491996762156) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926672416781) (lf 819749695416352812) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523155985) (lf 130851816718356) (lf 44535523155985) (lf 44535523155985)) (lf 7986896983)) (node (node (lf 44531361898505) (lf 138549404860494) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579237) (lf 123157516910646) (lf 31339638579237) (lf 31339638579237)) (node (lf 15034138836) (lf 107763280150566) (lf 15034138836) (lf 15034138836)) (lf 3244303)) (node (node (lf 819742003734659206) (lf 7084261378811794538524) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565532881064) (lf 96766150443016) (lf 105565532881064) (lf 105565532881064)) (node (lf 17248821457) (lf 6789149506826970382372) (lf 17248821457) (lf 17248821457)) (lf 3342663))) (node (node (node (lf 4630585349) (lf 756694358065217564) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 105563719991326) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613961) (lf 101164599672846) (lf 1613961) (lf 1613961)) (node (lf 13429788191944845590604) (lf 9003074065242245660740) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 42333143932933) (lf 95668451000366) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433647) (lf 7527082325669036064814) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 9076626827968315326484) (lf 14430150867) (lf 14430150867)) (lf 206716105719864)) (node (node (lf 114910844559497) (lf 1135030262339436640) (lf 114910844559497) (lf 114910844559497)) (node (lf 12148056213) (lf 954875276826361932) (lf 12148056213) (lf 12148056213)) (node (lf 122060556353738) (lf 134152230699056) (lf 122060556353738) (lf 122060556353738)) (lf 3408159)) (node (node (lf 1286173) (lf 8264916049926136627228) (lf 1286173) (lf 1286173)) (node (lf 2072733) (lf 1153011673687425032) (lf 2072733) (lf 2072733)) (node (lf 1925315) (lf 7305739405685070168100) (lf 1925315) (lf 1925315)) (lf 3408215))) (node (node (node (lf 7231862348606289805445) (lf 963859940924637212) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168335525) (lf 95668786282536) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388872717) (lf 8781388847497343172622) (lf 44535388872717) (lf 44535388872717)) (lf 1648378493627318350)) (node (node (lf 6346382602072256233604) (lf 864791194952532022) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130853696299174) (lf 117659421818926) (lf 130853696299174) (lf 130853696299174)) (node (lf 12544308438262509764628) (lf 127553416003606) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 17249001695)) (node (node (lf 3557007381) (lf 7526983229984559317008) (lf 3557007381) (lf 3557007381)) (node (lf 135801968320663) (lf 117661971955796) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 130855037943876) (lf 14832804045) (lf 14832804045)) (lf 3391789)) (node (node (lf 14899470486) (lf 7822284264148849655836) (lf 14899470486) (lf 14899470486)) (node (lf 17248559281) (lf 7305739390291907379208) (lf 17248559281) (lf 17248559281)) (node (lf 15906709733) (lf 7231916401692590342182) (lf 15906709733) (lf 15906709733)) (lf 3309923))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289417) (lf 116559507521576) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707800064226900869260) (lf 8707800029585975410702) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8389566565)) (node (node (lf 87420906365063) (lf 112163272900684) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751783081) (lf 954862082686828596) (lf 106114751783081) (lf 106114751783081)) (node (lf 12617996332616565440534) (lf 8560117995003019984918) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3293443)) (node (node (lf 1237015) (lf 7527136352371890192400) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 828759096714264624) (lf 4362543157) (lf 4362543157)) (node (lf 15101321375) (lf 17181573200) (lf 15101321375) (lf 15101321375)) (lf 3375425)) (node (node (lf 95119098552453) (lf 9298122869240100470812) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940565910645915652) (lf 101164465455116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927719) (lf 1153049059096592422) (lf 7449927719) (lf 7449927719)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 783715955024183312) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 8264925058224903012382) (lf 127005875364007) (lf 127005875364007)) (node (lf 15637995717) (lf 1153035863212032012) (lf 15637995717) (lf 15637995717)) (node (lf 7315742763) (lf 8707755016679445807160) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 954870334929666092) (lf 9597722763) (lf 9597722763)) (node (lf 11068532859376786292748) (lf 7896071249239915102252) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12396644407632502292496) (lf 6789140490831622602772) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16577880247)) (node (node (lf 44533509398541) (lf 14227767363) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864357) (lf 9298077853035035983936) (lf 64325255864357) (lf 64325255864357)) (node (lf 761883) (lf 129753513033766) (lf 761883) (lf 761883)) (lf 3277077)) (node (node (lf 963870386419851398) (lf 9297870667660967264284) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1007679) (lf 114358336749576) (lf 1007679) (lf 1007679)) (node (lf 827427) (lf 8707610890496253411364) (lf 827427) (lf 827427)) (lf 3457359))) (node (node (node (lf 4630683653) (lf 810737553593761820) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 954849988058923038) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638077577) (lf 127552879132686) (lf 15638077577) (lf 15638077577)) (node (lf 139104127590605) (lf 9003056057440805912656) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95117487743115) (lf 864790095440904244) (lf 95117487743115) (lf 95117487743115)) (node (lf 25841409253391) (lf 9297978763947629002798) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 9002947938064399990804) (lf 14430134419) (lf 14430134419)) (lf 14020088513050675347548)) (node (node (lf 936845489248256140) (lf 6346382602065745772560) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1499191) (lf 116561923440716) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 108863999754296) (lf 8389402717) (lf 8389402717)) (lf 3522847)) (node (node (lf 1279072873654468628) (lf 6715398554930970476572) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 4362592287) (lf 7674593206973476683784) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 9002839860469435924516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440987))) (node (node (node (lf 2617319431) (lf 13087506460) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824393) (lf 98967321215016) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344827939109294114947084) (lf 7674593210272011567118) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943791)) (node (node (lf 7527046286980775231620) (lf 12215148598) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189365801) (lf 7084369478396991160372) (lf 26941189365801) (lf 26941189365801)) (node (lf 117112149942421) (lf 17181098006) (lf 117112149942421) (lf 117112149942421)) (lf 17181819102)) (node (node (lf 46732801187861) (lf 756683907470262288) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675685179542) (lf 138552827412566) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832738461) (lf 114362497499206) (lf 14832738461) (lf 14832738461)) (lf 3457327)) (node (node (lf 319523) (lf 918820091125661724) (lf 319523) (lf 319523)) (node (lf 565315) (lf 8781478916191355863048) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 9076590809066900946982) (lf 16443613413) (lf 16443613413)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 774711505823563816) (lf 13356032135) (lf 13356032135)) (node (lf 8560081976655523119240) (lf 138549740404776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535523139655) (lf 1153055654555844622) (lf 44535523139655) (lf 44535523139655)) (lf 7852433461)) (node (node (lf 96217938911367) (lf 13690830883) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751766673) (lf 9298113875234985246772) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134423) (lf 101166076067876) (lf 14430134423) (lf 14430134423)) (lf 3482023)) (node (node (lf 3691241495) (lf 918813494055895056) (lf 3691241495) (lf 3691241495)) (node (lf 466997) (lf 78074452492296) (lf 466997) (lf 466997)) (node (lf 1843297) (lf 135255500439656) (lf 1843297) (lf 1843297)) (lf 3506497)) (node (node (lf 125906229436549) (lf 6420223629252828135454) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758931077) (lf 127552744914956) (lf 13758931077) (lf 13758931077)) (node (lf 16040927463) (lf 8560118009296671146032) (lf 16040927463) (lf 16040927463)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 7895963155152276619294) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 17181016076) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 9002893910262034235440) (lf 16040911047) (lf 16040911047))) (node (node (lf 9740061023700435124228) (lf 13087604776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154468875) (lf 7084360466799689891884) (lf 3154468875) (lf 3154468875)) (node (lf 61029271330887) (lf 96766955749396) (lf 61029271330887) (lf 61029271330887)) (lf 134705544077493)) (node (node (lf 783713206245908614) (lf 1135019269370642508) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 864788446912544912) (lf 105565330604086) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804116164759) (lf 129753378816036) (lf 135804116164759) (lf 135804116164759)) (lf 3211529)) (node (node (lf 100615985488019) (lf 116557896908816) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 6789068426640514777096) (lf 106115288719541) (lf 106115288719541)) (node (lf 193520556802128) (lf 17181802604) (lf 193520556802128) (lf 193520556802128)) (lf 3227973))) (node (node (node (lf 1335443) (lf 954842291477438480) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 7084369466302363254814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1908935) (lf 6051198666989325418510) (lf 1908935) (lf 1908935)) (node (lf 1941613) (lf 1153035866164822072) (lf 1941613) (lf 1941613))) (node (node (lf 24740957888523) (lf 11543273516) (lf 24740957888523) (lf 24740957888523)) (node (lf 15906250925) (lf 1135001672419491884) (lf 15906250925) (lf 15906250925)) (node (lf 14027432081) (lf 7231916391796985692180) (lf 14027432081) (lf 14027432081)) (lf 1112522164304265398)) (node (node (lf 79724190736521) (lf 14362632278) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363716797751741415444) (lf 7896161332227578953792) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 104576584825608356753915930) (lf 101166881374256) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3375389)) (node (node (lf 153935386165268) (lf 7895963154052764991516) (lf 153935386165268) (lf 153935386165268)) (node (lf 1581213) (lf 135249057988616) (lf 1581213) (lf 1581213)) (node (lf 1876163) (lf 8560081973902582349860) (lf 1876163) (lf 1876163)) (lf 3293521))) (node (node (node (lf 13221568645) (lf 878307490923020316) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 116558836432926) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302214667) (lf 17181032462) (lf 5302214667) (lf 5302214667)) (node (lf 1067481769849749676) (lf 1153052362329145452) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112709673787525) (lf 954862087988478004) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943850287122169870) (lf 112161863598126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 1153055654958497812) (lf 46734814781461) (lf 46734814781461)) (lf 141304224719069)) (node (node (lf 10134659219) (lf 7822122127965194256400) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 138552156323916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369933) (lf 134152767569976) (lf 8389369933) (lf 8389369933)) (lf 3309861)) (node (node (lf 10551816850382935736334) (lf 810733700068573212) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047669808) (lf 7231916385199915925512) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258149) (lf 8560181053094384680996) (lf 7047258149) (lf 7047258149)) (lf 3408225))) (node (node (node (lf 2617434119) (lf 819744752982736926) (lf 2617434119) (lf 2617434119)) (node (lf 101716705222821) (lf 7527136365566029725736) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912724033677) (lf 7305703364793423233038) (lf 114912724033677) (lf 114912724033677)) (lf 16577880275)) (node (node (lf 43433863553039) (lf 107215269249088) (lf 43433863553039) (lf 43433863553039)) (node (lf 35737416622097) (lf 7896071253637961613364) (lf 35737416622097) (lf 35737416622097)) (node (lf 16443416725) (lf 8560027923010472411158) (lf 16443416725) (lf 16443416725)) (lf 141304224555201)) (node (node (lf 117110136283269) (lf 95667175669776) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655861) (lf 11812167728) (lf 3825655861) (lf 3825655861)) (node (lf 6510338127) (lf 135253218738246) (lf 6510338127) (lf 6510338127)) (lf 3359031)) (node (node (lf 1351717) (lf 954848888547295260) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 1152999579327774732) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 8781478932684030279718) (lf 15369543845) (lf 15369543845)) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 7527046288075924013086) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12027736550504854511682) (lf 1153018271025725452) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15503777959) (lf 1153049059767681072) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731907717) (lf 878300894926897196) (lf 9731907717) (lf 9731907717)) (node (lf 59926403964941) (lf 98967589650476) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 114359142055956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1103514964915290292)) (node (node (lf 26939175854093) (lf 1335374) (lf 26939175854093) (lf 26939175854093)) (node (lf 3691405331) (lf 12214452278) (lf 3691405331) (lf 3691405331)) (node (lf 1761493) (lf 17181212708) (lf 1761493) (lf 1761493)) (lf 3522827)) (node (node (lf 118208171532423) (lf 6198817663272125448220) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532897460) (lf 7305586267904576503816) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305041) (lf 17181868148) (lf 15101305041) (lf 15101305041)) (lf 3211591))) (node (node (node (lf 872488965) (lf 1134996725959720976) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 864777995108745246) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638077637) (lf 6789077437138304417806) (lf 15638077637) (lf 15638077637)) (node (lf 68726792429645) (lf 1153056756886061112) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 42333143965709) (lf 810743601377476654) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 9298122878036193493036) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 7305739396888977145876) (lf 1728595) (lf 1728595)) (lf 7852597305)) (node (node (lf 114908697059465) (lf 15033720928) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973625493) (lf 9298122889031309770816) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827027) (lf 127555160834096) (lf 1827027) (lf 1827027)) (lf 3490077)) (node (node (lf 237595) (lf 7084324429206577840156) (lf 237595) (lf 237595)) (node (lf 2072757) (lf 6789140484234552836104) (lf 2072757) (lf 2072757)) (node (lf 1892547) (lf 9076590807967389319204) (lf 1892547) (lf 1892547)) (lf 3424597))) (node (node (node (lf 11074183301) (lf 107212853329948) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 138549069316126) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 7231862345302922264590) (lf 1679437) (lf 1679437)) (lf 1957999)) (node (node (lf 95118293049477) (lf 12080021539) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221903) (lf 11677581358) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544200348022960848916) (lf 107762206408726) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16980484317)) (node (node (lf 1220629) (lf 6346391609265000529936) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1135024762163740750) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 114362363281476) (lf 15101305037) (lf 15101305037)) (lf 3227943)) (node (node (lf 86441664369572064459407374) (lf 100066027552796) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926222979120) (lf 8707655911099364409352) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852564549) (lf 1153052357497307172) (lf 7852564549) (lf 7852564549)) (lf 3539297))) (node (node (node (lf 10134560903) (lf 107212987547678) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160357) (lf 105564391079976) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886822541) (lf 8707691943194918322190) (lf 130305886822541) (lf 130305886822541)) (lf 7852679221)) (node (node (lf 81605370723245044590043142) (lf 1135012670153392192) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 35737416572945) (lf 7896125296833490157620) (lf 35737416572945) (lf 35737416572945)) (node (lf 47834326425623) (lf 7305658333195195957270) (lf 47834326425623) (lf 47834326425623)) (lf 3195139)) (node (node (lf 954862087049461892) (lf 9297969740255699828752) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655849) (lf 16509747227) (lf 3825655849) (lf 3825655849)) (node (lf 6375989279) (lf 130855843250256) (lf 6375989279) (lf 6375989279)) (lf 3473723)) (node (node (lf 88255274378863047984037892) (lf 116558702215196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940565911115702338) (lf 90169349013516) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274567) (lf 8781587019075087368230) (lf 7047274567) (lf 7047274567)) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 756694357259911184) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 9297933719155262193694) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575395639430) (lf 9002839847275296391180) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241449) (lf 8707746009480191049784) (lf 15638241449) (lf 15638241449))) (node (node (lf 1006739467) (lf 918841537910636588) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 100067101294636) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412305) (lf 134150351650836) (lf 53331750412305) (lf 53331750412305)) (lf 7986798679)) (node (node (lf 44533509398543) (lf 138546787237955) (lf 44533509398543) (lf 44533509398543)) (node (lf 29140480991253) (lf 138550679928886) (lf 29140480991253) (lf 29140480991253)) (node (lf 778333) (lf 108862791794726) (lf 778333) (lf 778333)) (lf 3408145)) (node (node (lf 963857191810515078) (lf 711654508266242076) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516147) (lf 101164197019656) (lf 516147) (lf 516147)) (node (lf 1153045214564942032) (lf 7231871364596804927524) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457357))) (node (node (node (lf 2483134469) (lf 774708756574732316) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 918821190637289502) (lf 57727649128487) (lf 57727649128487)) (node (lf 15637979273) (lf 107761669537806) (lf 15637979273) (lf 15637979273)) (node (lf 13429720636300764741676) (lf 1153051260133146692) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 42334217805837) (lf 11678277678) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 7896017207143898185774) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309199059) (lf 1153022669609173012) (lf 16309199059) (lf 16309199059)) (lf 206715971502136)) (node (node (lf 792713258540826760) (lf 16912769148) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16443154597) (lf 963882476215320652) (lf 16443154597) (lf 16443154597)) (node (lf 1810525) (lf 135251742343216) (lf 1810525) (lf 1810525)) (lf 3440927)) (node (node (lf 51129237020685) (lf 94568469331996) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671294636188) (lf 6494001586253917896712) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 1925283) (lf 8560118002699601379364) (lf 1925283) (lf 1925283)) (lf 3424599))) (node (node (node (lf 1105927) (lf 1008895937198424092) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 6715425583125804515368) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162573) (lf 9076536752677232869390) (lf 59928820162573) (lf 59928820162573)) (lf 1648378493627318318)) (node (node (lf 7526974222789667537028) (lf 878307492667850806) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130853696299150) (lf 9298122879135705120814) (lf 130853696299150) (lf 130853696299150)) (node (lf 14295916741) (lf 129752439291926) (lf 14295916741) (lf 14295916741)) (lf 17248936159)) (node (node (lf 5704491029) (lf 86871082516496) (lf 5704491029) (lf 5704491029)) (node (lf 101167352037526) (lf 123159530176596) (lf 101167352037526) (lf 101167352037526)) (node (lf 16980353237) (lf 134153572876356) (lf 16980353237) (lf 16980353237)) (lf 3457325)) (node (node (lf 14899470478) (lf 7896071240443822080028) (lf 14899470478) (lf 14899470478)) (node (lf 141300197695665) (lf 7674674271766769500168) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443580645) (lf 7674638259462424887334) (lf 16443580645) (lf 16443580645)) (lf 3342691))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160329) (lf 9298113868637915480104) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707854109071898132620) (lf 1153049057485979662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389566549)) (node (node (lf 96216999387271) (lf 954875284275494988) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524493969) (lf 12080234548) (lf 97318524493969) (lf 97318524493969)) (node (lf 12618104422856248672278) (lf 1153051257046138902) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326211)) (node (node (lf 2080563219) (lf 864770298527350800) (lf 2080563219) (lf 2080563219)) (node (lf 4362543157) (lf 140751447654427) (lf 4362543157) (lf 4362543157)) (node (lf 1827031) (lf 129757942218856) (lf 1827031) (lf 1827031)) (lf 3408193)) (node (node (lf 125905692598437) (lf 123155772080156) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 107761535320076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 7231952435987167510576) (lf 7986798663) (lf 7986798663)) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 810737552788455440) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 95668115193886) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13356277897) (lf 9003074034455920082956) (lf 13356277897) (lf 13356277897)) (node (lf 16040960235) (lf 8560226100085774745656) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 963864889196724268) (lf 13624254603) (lf 13624254603)) (node (lf 11879686309) (lf 105564659515436) (lf 11879686309) (lf 11879686309)) (node (lf 1513254010252525584) (lf 9002749779680795328532) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 135805995245751)) (node (node (lf 44533509398537) (lf 14228676692) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987297813) (lf 954868679756595264) (lf 64324987297813) (lf 64324987297813)) (node (lf 778323) (lf 130853024677926) (lf 778323) (lf 778323)) (lf 3375385)) (node (node (lf 1543675913) (lf 6641584557038233780252) (lf 1543675913) (lf 1543675913)) (node (lf 417835) (lf 127552476479496) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 1153012775078117412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539279))) (node (node (node (lf 4630814725) (lf 878300893853155356) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061861) (lf 963857187447881758) (lf 31339370061861) (lf 31339370061861)) (node (lf 1908873) (lf 129751902421006) (lf 1908873) (lf 1908873)) (node (lf 130307497500845) (lf 8781713142954398154832) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112709673787531) (lf 864790088998453300) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049810471) (lf 864786791201767470) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309182611) (lf 9003056024455457079316) (lf 16309182611) (lf 16309182611)) (lf 1711436586065756268)) (node (node (lf 936845489248256136) (lf 6715317483540607893520) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 34638441930791) (lf 9298113888429124780108) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510321693) (lf 114361557975096) (lf 6510321693) (lf 6510321693)) (lf 3178789)) (node (node (lf 1279072873654468620) (lf 7895990175650529263644) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 4228309039) (lf 8560036922513145774088) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 9076626836764408348708) (lf 1876069) (lf 1876069)) (lf 3473755))) (node (node (node (lf 4764803079) (lf 1134996726765027356) (lf 4764803079) (lf 4764803079)) (node (lf 128104984289447) (lf 9297969753449839362088) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827939107644646129676) (lf 8781397854696597929998) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040911023)) (node (node (lf 7527046286980976582788) (lf 1135007172595253302) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 35737416622125) (lf 7527091336166825705524) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443482325) (lf 6125057705276382412822) (lf 16443482325) (lf 16443482325)) (lf 16510730462)) (node (node (lf 83418980840616371454885892) (lf 92368640737296) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135252212498582) (lf 138553498501216) (lf 135252212498582) (lf 135252212498582)) (node (lf 16980353181) (lf 127556637229126) (lf 16980353181) (lf 16980353181)) (lf 3506479)) (node (node (lf 352291) (lf 7822338307344378200092) (lf 352291) (lf 352291)) (node (lf 581699) (lf 8707908112678497615880) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1153018272770555942) (lf 15906676933) (lf 15906676933)) (lf 3342697))) (node (node (node (lf 1122313) (lf 783718705078321192) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 6715398563727063498796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 61028331806791) (lf 1153056754067488782) (lf 61028331806791) (lf 61028331806791)) (lf 68727329169461)) (node (node (lf 6420178585566483398790) (lf 13691543628) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751733905) (lf 117659824472116) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967038103) (lf 107763145932836) (lf 14967038103) (lf 14967038103)) (lf 3514795)) (node (node (lf 5838725143) (lf 112159850332176) (lf 5838725143) (lf 5838725143)) (node (lf 4362543145) (lf 6493893499862860808200) (lf 4362543145) (lf 4362543145)) (node (lf 1585320401457348688) (lf 17181769832) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522881)) (node (node (lf 6641602578041397330052) (lf 6715371534432717832222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369674949) (lf 129751768203276) (lf 15369674949) (lf 15369674949)) (node (lf 16577798375) (lf 8707691961886615994416) (lf 16577798375) (lf 16577798375)) (lf 3539321))))))
set_option maxRecDepth 524288 in
private def p28198 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf741fa421383ba084a7c7c1dd0be23e3a7dac5c50c253ece12d834f07253d8e0ee8f9b05823d8a7d8c10d010d089e03c81e506aa089a2cdc59b0c2506760f2819c9ea707747a947bd8a4e1ede3db87fd0f7906761a7819c9f5f01dc74d4fad8b8a3eae2f686129f5304640434f798c1a3de2793cf270e15136e26d85349f4f186c32c47e390061f8a3f5c7f50fd53e9614a85cb08b23e2a7d1c5730b2d1dae409876b07410a9615281389ecf077411a8f669f43077419e82a5070e085415a83009f3f0f5c1844f9d8cc216cc3534f7b8baa3dea7cdc5f309123c4a7ccc5b30cc13e5e1a08f6a9f2b010c04a47159e2603b607687150f213e4e2ac81c29f23168c3304f8f8682084a7c6c50506a606627c5c61b0c6d3e261658eb69f0f0ad40814f4f9d6604021a2c3df068a3d3c7b58f5b9eb61e4a236c46d08c614d27c2c50503353e0e2bb86dc9f03180c30c4f7f8c0218623e9c8030fa6167a7bec5ff0c3108960f282249ef7187c3234f7986a208927bbc3dd006a0fd27bac61f0cc13dce2ea8f718c06098c30c4f6f8e521cd2783cf070f093db612f86189ed707742fd82129d77180c75d4f698af61b6a7b3c2b704213d9615a81089ec71e4c7ad82109ec31f643094f5f8af607523efc70b0ee61f7c3094f5d9d121e3a7adc7c30ea13d6629884709eaf0aa423780d889fb13fc27e85349eab3b943ec4f53857208427a8c6450b661a227a7c5f709e61052384c7c30e113d3602081271e453a1e0ee8e869e971d3c38ac7f50e293d2600781969d0f17c40338212833b01f47434199833a006c0cc4f479e8e3d2468282451a813d26124825119f93d1e5cf8b97048e2e427a2cd8f1a1e0c7c64d4f43970a2e9418f8b909e83078c02581fe8d23051c0b4468d8d221694346464d8042030472a46498c9a168c3244f3f8876165a79ec4a50a9e11ea79dc6b90a8e02c47648633053a3ce640687578fe21d5a595c6790cfa2caa79bc1c3028e395279ac285058d3cce2f382069e63027406a4f2f8cca1a2a796c6650bc61a2a795c57503ad3ca60a381969e4f1dcc3ef41ef83b600dc14b81ee9e4b02740814f23813a0362733ce670a69089e30682269e430f942a6854f08111da63fe87689e3f027406b4f1d896e19a278dc09d02013bfe02f8efe9e330e8c0b44f17856a198278ac5fb1e270f7c2094f1187be01ac20a47f38fda1fca787c1e50c1216f2786c1070e093c2e0a584fd09813c2604387418e823c1e40187069e0b184c1088f03820e1f623d3c7c30f4d3c0677287a09dff0f7c2098efd810e3bee3c688010e093be600d802102011336266880b0f5f1ff43d74ef79ae61aa46b84ef58b7a199c29a4ef38bfa1862778c05102d53bbe24b8b4c9ddb0e0c1b88b069dd70e843ba88130ed53ba61dd83c88ff7202c35886fb8df61fea773c3dd07e52fae01b803f17d5103e1ef840e9dcb20043c64ee39dc63b9468d822b1a093b96121823719f13b8e67d8d2f0462344276fc5dd0d8a3b7c3224ee183b607ba76fc3ab074a1a4428986e88de31e143788edd8fb6184a4adc38312b53b6e0cf8c888d7b1ae435e46bf8d721afa76cc3dd0b8a0fca3a1c7130e852f8e5f1811d021e30ea5f1cbe3022e2fea76bc14702d5037e2bd86dc81b7036c00880de9d8b3b142c04ed58aaa0fe42394ed38aee1a9436d4ed183620f040be81ca9d9f06c41e180eb03993b361dd83cc9d971a1434185bc9d9318cc3614ec78b063b161e68ec38f961f343be4ec18ae61b9436e4ebf8ada06c40bf81c902e713dc741873682db05b400981729d7b078c02285e5066209b410246ef801a1bc437747238c46113220bc07b082d14263fe8722882f0f9c284860b082d3aee0f2834f04c6089275cc5c703dd3ade0f2860304be088a75ac05102dd3ace01081969d630ebc1d982069d5f0a241834ead828e066a755c4b50a691fa640087e88f131f0c3c44ea990061d02753c6650d4d1d26027833902dd1be637c87489d43181c30782d48e031cf42c187010f9d1cce75087329d4b089c304860d0dbd3a8e0f282269d43204c3e24e9f82ca05840154e9d8c163a6e1f384169d333a142c14e9787ce183c20b4e958a9e12942394e938f0e1c4e3fa87129d231b8c58d4e8f968a1b845a3479b90261e6a38ec7ed0e391f963fa87e49d1b19943444e8b8a9e11ca744c8030f093a1e30782248f67204c3d9479d8e521f1a37ec6fd0f391d5640487549d0b201c3e34e838df61eda740c7890f861d1a73fc55b08f139f63b287fd0e5539ee3c288030fb539e630f86449cef1bfc4074e75900e39ca3e8c6b90fa139ce35c854b1ce319e43604e6f9cb20f2a736c7770e5320243944e6b9cb20f22734c0fd03ad399e0a581d48ec720243b14e6587d20fac29a4e6389621342730c4b109ed397e0d7854b037939761a986de9cb71ae41bb867907921afc72cc8070eed395e25785348e071c0c3d984f69cab070c1d6816e8fa3152c360474b8e7e041e400874a820b041400c81068eff1c043bf46ed8dda1f442cf475d8fe21d723adc8130eb5394e0a3802a900f20244034e518eea393e40987328e771f3439d472f877606bc16f83cd015a1df40df86ff8dfe1cba38bc1af015a06fc092872910121c5a726c5670b05392e0d7853f037939260d88569077a072a2c3c44908e116162c385170b09) (q (ReplayFast.packedGroup 6 0x3b245b0813317dd2d866818fd50f1e3a2424080650f2a1d4c21a8cff1d9217ec6738cfd17de343c1eb8b6099d7114c76c4ce784763ff2672c4291a0130b67ef849e984f10a46cc44138852104a5b1c5d50c312d861c98fa107290c16154830490131ca4725478d80de3ca23a7c0670f190d160208fca8687181c74d408b887e08a468183430116314c6cd8da719ca03be0318e7081170d0c114808b01de31246258067085231441a28c57086a313c2e28c590f0a1b4c62a40ef9a060d0c045822900c210a40778d99090233b2077c2291a0617c40778f970ea2041c3c987d91faa33aa209c4351b8503be0308da5068a1f5467388091b55022e0458229085203bc5b18b61185a312462885f11fa610d462785c51f6a1f640838ee51ed6105419e86991d5a104c61340ef9a060d0c21482290e9e03bc6cc848100ca33b62f78f131dca1f647da84351b2d03be1148d030be203bc2408da519da3e5a077cd0300c617c41148daf067a06640e280ef1b4a3f5421a8ee51fe2368a6d7c5f104263d8c676c1070fb233ae21a8ff299cf018c6e48e711b5d337e7818f9690131b4c6d843438452340c13883431012314c6cd8db719be33962148dc699bf12047f24809868609c41148d0319be31246268341101210a46284cdf8686022c6818cdf19ca17ac2f78e9b1b31339621a8d970b8a018411484291b321204671cfc31e25337e0308271045210d466f84291b6a0d143ea8dbf1b761b4c6e04cdf8be20184114878d0ea2041c3c987d91faa10a47f9434384e208a46818343185a31246298c4d085231447fc88098d5a315c7b188090b371b4c62c434384e208a46818ff519ce337c67185f119d633942408f630b360d0c3698cec99d709c40458e9d19d53fd613882291a0610a421a8ff51b8e366c6db84811ffb0dc47b14ff58452340c7fa8d991b2e120403285ef1ff63c4a7facfe71fe93fee7728ff09feb018c1148d031fea084c7fcc33d03323fde2bd81d69feb1d4408387930fb23f547f9cfb51b853fc63ec8fb49fdf0cf40cd4fed82c60532764c0391d9133a62e78fb699c3060c20a474f99ca12046704659856e08422cdcce719be33a403182c104221d3c08387eb0fb2166c32c4feb822e33ea7f4c5310b2d3f9e2f885fb1b8d03be08b80ee9d73093467d4ce199be018c6728ce719c208dc75c4fe586823d8a4bbc96b06ee25da3fec7fd1b6e365411b8da09fc715740e1459d8f0e167477341d38af6074a7f0c25d00e21fd27efc76d0f0d33ae6738ce30d5a33aa1a1c341068633aa7eec4551dcd166677385991e253f6e6e38d99046e369273dce7b1f693c0e7818fb49ecf17bc2408f669fb33ed42e2803d0fb63a247db4fcd8bde3c4a7cbc063056e17c41084f6d8bde3d9e7898f4b9e021282077c063056e08447a580ee9ec73c5476fcf5b1ed53b2622a8ed89d7317ec15b880190023c52752c0bb005539c67ea85fb056e2002409c55303852026240847f18a920063ca875304211ff63fe8da70466366a3fec23b049a364a3fac2cd0fe3182411147ed867a06623ebc53f0b011e162f8878487e70f741f947d58be63d8a3e6c61f1dbd1f2e0f28ea48f8701047e647c180da1f023dfc05d1ecd1eee2ea8f6c868b01ac1a247a980d63e5a3d2c1db1d711e6635c8ec8837b06bc0de41c78362071a0e6c1b1039907c60ed81f0837f06bc0df41b9835e06e20ddc1af03750fbe1ee83ee87e30f741f843f787ba0fda0e7c1b1039d072e0d881ca839306c40e4421583ba0852106c1dd041910561ef841484230774108420f83ba083a3c0c6b91ce11b0635c86c088230f7c20846c38d721b0a04dc78101351cf63c0873c8e631e04398471b8f021c6a3cbc7cd0f951dce3e687988e4b1f3439246f78ee61bda385c7730e151bd63e186f48f271f0c3c946f38fe21bca3b7c7f10f2d1c663f887188ecb1ff43b2470f90121c3a386c8090e191d9e409876689671fb4259476d8fea1e92375c8010dd5167e3eb859e8ec31f542cf45278f7e149a387c7bb0a4d12ce3d484b287431dbc1d0470d8eda0e82188c7610621026e387809a8de71c3404d400d8de60032375c6eb00191bd637a800c8def1bdc0064f518d8a17747a84fd78b6619127eac5fb00d612047894f9b80ca3e6a7b5c06b1ed53cce0f18f3283df17340f74f0b87d63c2a78ac06b1e292fae01d8bea8e470fa43914ecf8ade3b3a758c1e31d61088e0f2822284430794110444d87d21132103c1e3040d08160f182048403078c100420383c6080a10fc1e5043d10261f2840889830fac26041ff83c607fa75dc0791d753e2603a8f889fa701940358c489fa30e441d183929f9f085c0cc4fcd84e23f2e09980949f9303c401547c184e204b404a47718a4e0e843b887c08f0b08dc3c24f8f8c3e190a7bcc3ab06151dc63e687709e0b0c4c0b7480380e209847bc47538ee61d4a3dbc27107ae0e523c6c23b1f1d0fce01c80b107e51e160ee82b91e0913267818612898f008408143f5807a0f7c3a6875310061dcc3c2879507e9104e01e83df0fb61f6440188010f0a1e341fac3f307ea105420984c9098e15ac22185270f6e13da7e3c0951f8b00440814fc39eaa184a7e0c351072519362ae864c9ef307947bc4fbf8f8e1eb640487ac9f7b096c0ce4fbb9cda0f1a74bc07b1d2d3ee603e8e969f6f) (ReplayFast.packedGroup 6 0x19404b84810e29420e0ad9082a1bb17547c050db9e0e0fc22ffc5ff0dbd43664b3897b21af0b7c4b250d58be63bfa3a1c7430171424e02790929dfb3bf486750d3869e0a0a805c05f201503b624480eca1a3019438a501184864042867c05f0829433619c81709e1f187c78750cb8b56191a864c05f0b82093c863c5ef0fbd43167738f07010d309e22c8c268fcf1f9c3c48ee68fdf1e4c3f750c38ad24262860c603044542fe7938fb4a17b0ef41e54e9384863a4a85dc17f039142e61988200a16f02dc0df47698ed21de285ac6230a6942ce0f282d2a16315640508534a15f14fc82650ad8312063c01550938672424a855c3e507d211c2854c57903220752853c53f212942960c681d0a14714fc84a879d0b01428624b85670a7e42543ce8582a13f039424b81cd213b1ccc2c2509b8b0a049438dc71b0f9d42660e690978e66160284ac0ad037d420e2a1867f21061af282dc6210899086610c905a9b972ecc6e5823d1b39424e2f282069d3315dc36d47998a763a643cc50918bb6081a82ac37720a9423e2a885730dc2165a846c0cb0385422e29e8780a1130a141708f3a897b12f40a6508780ea087a842c0b70539420e258906fa0de202a840c5e1040541fe33384c0a0fb1fec3e8507b89563e8e3728fa2a0ef41dc73b81baa0f3085c16a47598eb21bfc0dd50778c66151c35e50758a8e1e6222ec44308b915c62b88596a0e716cc32350718ae61b7a837c7af09a141b64089046a0d7031405e802a8dfb1bf424750699cd61b0281ac5430d6240d436050679cb21b0a832c53308ed418e0668140a0c30c3482b42218c12088282fc4b9029941761178dd8a0b703dc16947b18e621ec23ffc77f0ffd416640386c0839f15bc07581cea0af0c943b2880b0d81415633e86b0a0a7110c2474cef8b4a33ba828c06d0211413e2a18780a09b05540de504b900e1e02824c5430cee1b02823c6770fa1411631989f889b3136429a504383060d22820c6790d7940fe25b8534a06740cc22d503d82ba06ea81dc0f91e5540e63018220a06f0e441ec50358df6202a819c76f0e591dce3b9880ea0631794100502f90161bec35b502d8f02055440786ff037940ae406876f08b940a6394872099df16cc3214bbb809e07fa5c7c21705a52e362ed820080cf33bc033806b00d22e32033ccef1776019c5c74cef80b6017402f8cee9f97174c7e55027808a080a729c0731ca540962fd82108d1f1a3c1d7868898a73f2c08c8f0881a7081c069816c8ebb01d4629474989ce1d221d0c5c700661c1c3828ea9020e1e940f8847b050a0b1e2f8805d08f6084c18683bf058e1d741d050238b8e184a810c5730db5407e025814099d3132c6744c4f80ea313a78bcf1704213e662d68f98a03b3d7478a501b8ea21c240434ffd809e3ff26d1c5d31b4540662bc81d6a02f176c77950158bce014c7385013809e179419c8204a023171c7e5500f8bce014c204500d813e1c8a805c5ef0066171c3ef4fab8b8e3eaa7d8c02f00b23ec2804c2550339401e01785ed02361f7e3ef8086a00b113c773500387ae400a74bc5031d2d400e12d830a99c717b423f8ce2a003174c7738ee1089e0a24791452788ba1dbc2934ff18c0609647f84fff84b239ea7a9c5f51ea53ff613785db1ff30cbc1024ff3863a3fca7fac5d31dcd3fce2e881f09fbb174c7ee4ff18bb618627f7c5f3005e046c23f8efe8c4b11243124feb8bea017408a82c1010e3f9e78682109fcb0a7c19481fe9fb7183c1114f0586523c127e8c74d1d523f42378c6f11dcd3f4e0368127013a31527e8c37d03e13f2e01b82911dc13f2601e831b03e13f0e2f282049f43033423a4f6d8bb6080a7b1c78b0df207c2782c2ab03fd3c0e2e98ee11dbb3a047db4e939b761e9273dc5db1ce308141d582029b93179c1024dc78bce080a6e1c06f0129370602281fe9b7f171c6ddcea91db936be038825d012936ae75481f09b4b00fc2e386130fb63a247548ee71dc2113c1448f4c9b4700fc7db81f109863c1266fc5f119bd366622a8ec91d2602e223dc5f1047a084223ac4750a5a11ea6cbc10718aa3dac0108fee99cb17ec03582b908fe200262ac5fb00d6041c7c3821098a70b443048ea298a3051c7e48f28989f0b443f84c4d9cf63b22270c5ef0fb61f647448ee51db2125478944db89c2136a045c08b1861312601c84550b31196e2c0870f0f8d166624f87a30f423a24772859881db01947cd82bb01d90d160a38eb48117022c6818ce50cb610fc2408065100634342fb8f130f1e3a2413080711a0a1aa4685843519fe17147648bef068a3fac7b6857d0a2a130c2738fb7007a320a32dcce500ca340c240808b087e33f40388d050bde1ab47898d0d1a1e10d43c88ee50c1a1b4c67f87eb0fb234242e286130cb608a415a822296c316ac321459b865a0f4c1ca441384661ea2045c4131892022c5b0842918a23f4c2148c51189610fc6298435189e17ec11b8fb50fb2041c109833d0b8a1e1462a859b1fa23132209ccf9087e104a676c5fd1ee9104e2098d0319da03bc11b8d0499db2d8467d4c278b96025c01c829501723a4c7734413984e10fc5b084130852371c7ed8da51fce337a62bc5d51de52d865b08c308b371ab42cd8c5696c310fc5b04ce78afa14525b0c08b19ca33e468284351a063f543c78e8919fe))) (q (q (ReplayFast.packedGroup 6 0x13aa8a8cb5f06260e8c8a891fca44f0bb469352258b5a1862911c6331689488628c84f6a43f0ee41e3521d851a1afa90dc5db0bae0cea8afd15f166148662d985ab0d4d07f60fe833aa42f15dc36f50b3820242ca90ac5e10c89484e2d58644831b06340c3802aa423483403c82d2a41f0124025833aa41b0b5c16986090449482e18391ba9d5715547555209973e2e4c1188b90a40f15ec8b7520580220252821c69920851f4e10487d2a4071cdc900c509034d3ce614e86bd9e721af28ffc5e11cf147f61d18b30a3f70a1414c51f980da02528fbce59079947d672c87d0a3e7114c7fa506d82ae41b28f8c579032207628f0c2471bb1312e39891e096ff2dfc6318245189547565dc8bab048e2efa8abd1d5172e344c11e8d40a0bb15ec73245ff8bfa17fa736ce6d079505ce34c84b10ada05ca814d0290359369e8ab8b309b27010c6e14bad975a369c82e8bcc975b2eb411e82491b2544d62a29134a3df08c468951ed80da01c416951eb97a2377c1178db0975b2eb41188bb6a3d3055c73151e7802e00a40b551e58496093c11a8de497c32f841218bb4a3c72f0c5e8823717c1469e2a591a6a3c3204435e51df8af647760ea807303ad476e6888c33058234ca8ecc0410129440e7799102a37f46fc5e1506d9cbe1cc483651d7a3ae091411c8cf8a3af2e4c1168b90a3ab475411d8239173d475668d82511725474e3b387269f8f01b47e351d1848e33e28e7c4c121694736037819aa3971eb439051c985ae0b4c30491c780e208928e2c19106b5470e0be8348a383151c22b86c2a37f2ed41188be0a353189c8d451bd87720da41e551bb8dd234e28dcc2cd06b146de3748d4a8f9715ec3e551b58d4a1b7a8c7d18f224546ce7b79122a36302b45f951af8cbe0b54306c60d22b546b61de91609c2b116470a51ab8af644b416781d6a353152c05291a78d8639dc89251a582ea0d6a8bdd17b0799468e3bb83cca3431a4c7b4519f81c23fda8cec3c3039945fe07e917ea3371ba47b450358cee40d23b9d0750ee61172591c0e51645466633586c0a32f075c04e916ea32b01e41115193823606aa8c8c6890675463e73683cca31b39441e6518b877a0e0c8739128a31339440e6445d8a8e18cc22e4a1d87760ef450e5187a15a07528c2c44b22dd1f2e3e580751fed460e7278ecf16a13e462d08f90a303060c0d34f4f80e63d3a8bfc0fb0055454e0ea8e67033545468a986e922a11c960d387250ef9458e499892f0b79454e8b18b008d471a8c8a94f6d80963db272ec57b1cba07528bec04b1e6145ee3bb9179900e41228bbc075044945d6176914322e739b41e74f3b85da3cea5f1cbe317e634b40888c32959b16942d086a69483311c5208acd01ca2872520c0e301ce29028b8d0e71da145be0ea81d700e6040a8b6ce51078d45ae0268408a2d300840cd5163a2c62cc28b3c4ad1ae94596038821ea2c70d841d5915f079e1ddc3948ab122860eb44fb516181ca15bc0e6515f85da2ac28aecf69219a037a8adc57b0dbd456632f85bca2af0bbc53d515585ce3b328a9c69d0b7945461c18d4a88bb02c424a845ca29f1dfc1e5514d83e21d2c109514b877a07328a4c0e103ad451e32e86249e7741d479d881107321dfc1e6514583f60a0a8a1c54b21291f4e32782c48bd30fec2f446718ce21f4a629c24118a5034e02480d29fcb09547f24f67822e3d9a875c5f121d5427e2b3909ea23317bc309464d8022193286bc5d1223142ee17390d6a173017c789500b8ada42ea613c10f184d3f76124900a9eaf00dc7ee4f03807e3c0a32cc04d1ead12ce031865886230f8c25941b383c20c4204dc1b301351bce0d986f29feb00fc7fa502580d6409210cc2f7043117962f290b899d300f46744f0580963c128a0c2671fc93e5e11b8f969f4f12242f982bb1f4d44862f091209b8f014c6e34f3380a63cca85bc549216d44fe2a48fbb216d44f62a483cb1cda42da89dc53f0b0244e63ce90aea26f150c89ac157037944ce10b8356a2630bb41e3512f8a8a4252891c549224544b637480de8faf15943eb512b87060f3a0b9c173039544a62b6817f0395449e07081cca24b152c0df5123815e06fa840c04504d24202890c04b055e081a1a6c5dd1e1d0d2e1a68397069511ee02e847aa23f178415682029b473a247548da2a23b00fc2e98fb6a23701bc7565119863e07c288bc06b19c5445623f8f14a2273a2476c44c989920842888c07302113a062e98e80a21f174c01f910e900301ac4004e81807e3a023eac06b0fa9443e674831f1ec53c5e2fd806b020e3c5a886c03f0ba63b82740cee71d023b82882c5f32209435623f90d4a20b044c88248018bf620027e4c5d31f91442e2408efea00b3a2480280dca213044c043510782b607c23dfc5fb0f7d44162448efea1f7012c87d51039efa1b7a880c76d093d43fe352835ea1fb18247ba50fb8bc20abc10147bb8c061eea866c6050cc14206151908089d313a486650f98e963b82784c5d3007e3c2477050f7859e041287ac22f010d43ce0858104a1e3003c08450ef9fbe3b9a876c23d1d0d43ae2e0823d0c2543a603a8108a1cf39441e54fdb80fa3f6a872c777078d401e2e38249200d438e2a586c2a1bf181c7ba4fcb807e174c86f8fcaa1c316d42d384a70c8d437e7408ee69b7f36fc80847158bde) (ReplayFast.packedGroup 6 0x17c402e87d925ab041c7728ce199c23daa969c4591dcd4b4622985cb21de128a967c2931dc14b360318237056e1322965c34f03a94b264c6863312fd4b1e22985cb1e26000477352c592ca257c174897aa5870f5c18144c98be21322960d209049208f467c41c7877a0c341e381c70ee94afe0ab920122694af61de85691d8d4aee0ab8e5f25731e743eb522d8aea0752198c33124594ade06584749f5300bc11a8fa89f4b09ac7d250f5806643d27d3c05d046a021a7d2c2a11ed93c462fd8f108fcf116401c87e71f491fbe7cd87ef1f4d4ad667e8d13045e2e5a959c29717414ac681d8660a55f0be41ec52ad955618cc59e52ab849609146d452a980e2088a914c01b24514a9e0be83c1212d15fe2a5857f1d0a1f42952c3cb25473b0c2c252a18a7e252294fc6e31da541be827867f20dd4a7603a90c09ecf01947b34cdf846e337a86bc03b21ad4a6e0198d02858f08f416343a1847a0e826cbc0731b2d400601f900098a301cc6284deb848608ac6f55299849a092c11f8bb0a52f006400780dca52b39b40df5293979608bc6eb4a2781c6289a73bce7720e94a461de9128a33b038c8ce47338e66160a947c5690e4e1ca472787c7039a045c2c149ff88de27fa946c5851d860f3a8f7c45917f505260a4816aa3cb08ac1208bbc9fdb12e47f65169972a34bc11e8d1093f747948b4495392a627ec17791ee93f727ec4a6528b979608e46eb49df8a7e14ec29c89dea3cb47949458237049a2ee2945d1e5177e08cc5ec52898786425a113c22703a949960f19264903b4a2440e82df10314a2617682e711154a1e063802aa04f178481352818a7a14fc29d89e4a3df253c174895289bf47bc67e44d989be136293cc53d0a7e14e44f84e159c2a3882937d049158949960f28278a2d733f414b8d4293ff177c8b5436f86de0e041b589fea4b31a741ac47338e66072a84bc569212e072a910c6a30dbd47562b285809b37366c92c9221046209248ea52599b36094411d91d4a4432ebc11e8d949b37366c910822d048a4752910cde5045e2f626cdcdb71b3608e45d851f78a0a07528b4d1691ba637641288bb6a2d345a45e6823b178945a611e82391bf9457e039807506ad27ee17689faa2a308b467d50f38a7a14ec51d50998a7a14ec58e4f2d9c9e3b4215dc2bb056e347a753ce59079d3a1e2d685a10d1139f68fb86c09b4f39bc8244a0d8ad20ef42c187330399254e5008a0d05d6254a63fc2372049289e1e190c286df28041b78a26967f14f429d8539167d31f62b483bd213131de3cb858498e700648b44c618036003c0b841c7878606c40e34b83a4421e024dac729100e449487180a524b10dce33e8e7c857b05fc9019128838f393c3b3876b038e0af41a34317a45649e494083171b4e26d45988a4d16022d441b983bd22da45824daca7b062f26d4940915f062d26d64da8d389483175473c49b5862e0ed48a88e8714820ad417a86d9059a0b3c753836104ce09cc1388b8324f226d25c1cc7f18c2316463b8b830d52171c23d8c7d0e9a1a3474484e309863ddc6394e87a2a243cc52082f5071e0bc4138827304ce096c114833d06a633746928ba91a1e35fc9328e870066171c227874d1d123aa40f88f2d1b1e19e45af4f2d8d1a3cb426183f71ab543ce8a88ea794820bd493746658cca1a2c2d08ea6948343cc93c8a40a1e743cc93cc317074e49e48afc3b122bd49e669c8317076249e2942c38f1a9549be9378d4aa4f34a040859278a5070d4c1c75281874e0c5a902c06d240a040293fc011001e040293ed22f2399498e0228094936b498c4da4ef59cca3bd293dc027003a065c1af52798cde0c1a937d26f166140f62a2903ca4ef315439f52759cb23ba28c3c579230d49ce11e8ddea4e3055c64d526f86ee2c02936c775079946162989184a4d7056c7315269850a1c328e1c30d06ca470a933c76306490c663aa870d06320a6a932c6491b0e488e5af92231561498e5268b51077a439c8b0523787661ba23b4d2370ed20d2a18bc31724c60ecc5af51b3a3664582859c023003a42ca931d22b1602491c4fb4e7d9cfa48e207fc023003a03fa930c6990d611c9639283cea4bf05540d3525d8042006c081434986ca0d2292dc67d1cc5496631382b28ecb05543b2904c86470c34191507985e241e225fc4bf0cd1495e5fa8d3f023a349a92ac67f0a86056c82b518f85ce463a929c1e303ca09ea928c443092a123a73ec15d1cf9493e0b68157191128ce02080d6862f2ac44fb8317245628cc580915f015a402e1bb83cf16471ddc394924494670c5c59849b5964628ca33dc0e5201519be06f82cf1fed167e337867b0b3d0c5e1d489b485330c5c14c5133839205d48995201a4021caa922c155037139d673a87771ce70ddc1e54a8d859e0c1a4dacb5f13ee26d48a18731102239cc92249b5a45626d49238a8ca4931784924524d8096176c102524b849237f2924c0450409491e2a5902ca48b48ac58052438bae18642d6868aa483176c159523f8a96413291ec60322ed48ee3b483c6a47315140ae81bca46f0ee41e55235808605a2919c729037937260298dc88ecb1cac3b28320a463175c3454e7d9cfa0c92917c01300360252625c54b18964492916c04b1f8548ae1d79150a3df47bc6a051598cba4562914c00f02d547f62aa84790a66)) (q (ReplayFast.packedGroup 6 0x24ac0ab88f88ac720542da85af002e009482e92b10a9a153c06b885d23ce240c48f882d015e055c5f44471a3de11c462f858e88e3191c8f789330ac622a449d88950ab611c22b1d31b1072214c32391ef076a212c8a785630aee4bdc499484b876a212a41cc8530c8e47bc2bd889d126620e48a7855f10974bf46c348398b0a1f1c394905d107215542ad8897124a218241cd05d1096155c41c489da3de37bc2c74853a63647bc36b8e650b2224cc98b86e90aae156c41cc5850f8e1ca441c885d216e214c7254839907222740ab8e4a912b16143e3872910ba42dc4814847908e225485b88e28c8f47bc98a86470dae3992323d1ef0c8e43846ba4647a3de16d42d393150c8e417400f80251aea11ac603843b02022ea4623810d10594c562da85a7262a191a98dc3a9074e24ea71bce3703a9163e2da85a70c8a15cc732854f0b1e4bf46b6493b90ba026449d52fda5fa24ea238c01707d20f94012847108f2129c06a51ef876247ba989c5b50b5e4c4a8f7c85d01320ecc49d48ad9a9e47bc6b6484b915a212a41fc3af107d30861f483e507d6136c26c8c20a6330a540df53178dae157c37453158ab61912758c55d1d614c4e330931181f23fda492c9251c954c3e94888db9ca242f2438c17f19b921a643888db02fe21a297bc87711da24ac49d853d25ed4af629f92bca6170dfc26f5029a26a055c81452f78e024a4297acec3079523162498582911f4bdc97a483f918a223c85b883ea097412c3e347178a7e1c5a984c5670ad221ba8a7c55d1cc942ae2a2925aa11b48e43d884d0a0af0ddc33c878120ae20441cb914e9f0b1a2c33c8d349d63032c2394e7f9cb242f2285c5770a1539ae330915a9c6f00a400f83531f09330e2bd8534994315748464c218aae13aa60ec3e907ca19040668e7e983339ac827455f8abe3992483ce3308b23072425c84b10c216d42d3801707ca009406e864b107241d4319880f1c6e30843cb84550b0922b604c89070b6a169c00b83e5004a037432588ad016e42dc60c8c210e52114c8554bed89261e62367c029002e05ac3678c9b11ef055c48f44cb8996247a429c15711ed1b3e73293090052005c0b588530ab6169c00b80251d620ecc36783af1072037441f815b1942330c14b8beca6130f949848d5a924b02640ab8924a61300a400b816b26164c24429530b8052005c0b58099124a4c262658c9aa60b2ea41178d24a5ff49443cd8726a353475c95a4e77905a125c4894def8aa20fa41f58e7698bf15448d44c5d98be122423f8c5c98bf37bc2408c5ea5fb240c31988a8a59f17349674c4b8522312a819c293221939de2ba853491f71224489487182fa060c43847338ad20f0439948f982fe320247ac6771b05225e04c885c902b154c8d445938b2214d22c4ce77216d026604c930511f611a62c4930d1ae90f6e17d81f30565026647d858507b6026423483e50f8e1ca440392ff1cbe44943e890e3029e0294335862723fa247a1edc46907b61f1c3948807224a116487143db91f6161204cc8fb0b0a205423488fb0a960f6c3e287c70f361ecc394880725fe397c89287d121c623dc01e92d30b9e1e0c3c3850f0fca1c4c3c0866d11f223140a885650b2623d498480b9012e02647c5848e8b27450c1d588968b1b02bc819446991f60f946a788fb0b1a1aec97e859308d2129c3748903016e0e94454459391f616349829301224911a641680a511f616349828469015e02b42c9446991f6152c35d85b50b4e189c8718643101e11a43cb85830ac639922c9c8fb0b1a4c142c9930b0aaa16143e388072092247a985c8fb0b1a4c142c981b50d76158444b850f11f2159489d83ab1189164e1f483e508f2164c0a78e5f26031ca4855c7c70b09164e2c9891998ee203a2c9c3e507d61f44824866b09d623da2c6c91925fa16342c98e6492330f946a748fb91f642ac1f29301261624646ad930d8b22162c732530ba156144c982c5b50b5e169c2dc9162a6031aec2d385b909861a2498044cf8e561ebc267530187ca19dc6ab50ab8a9642ac3e3906d260942ae394880709220f9498548fb8922152c1f2930120da42ac47d93050f8e1ca4403930ba24a438c052862708ea4c0a984c0a70c561bac3768181081a1a5c27c53058b024c142b3850f121542ae2488513261223da47dc91911f615548555305a60a1602984c54f21554c1e22b8d52a60b159c2b2890ca3831ca440391c122494c0e489849312054c0622a8453234d4bfe39488071cbe132c3e851a98ae639922c4c5890b1e3992855c3e907ca42ac8d48472a5fb0f946ad43f789960fda974c5c525d23dda865c5a1219526960ad81551349267e52d8157133d4bee02c8115010d3f2e22a8fcaa5a7172c96952f784864bda978c5cd25e14be697c8d2f048e349a97cc243047e350297bd2f5048e37ea97ace1f047e383280ed01d23e54bce01f8fb6a5e30a4c11f8ee0a5df13b40858d969cdf39bc8714f27847a17c408f8f26a5db08f402e84c8a5d70ae423d52e99e0e3e9a7f3c235023201747f38fa6a5cf0194240811118914b9603284811f994b4e01c92d2a5c70cf4276911a9ff3013c7fc47e3806a33aa338c7e30ce218d2970cefb08214b7e2e28f769e4f184c7938fa69dbf3b7c78852dd80960a8496dc1291e4513a602984e8a5b300bc08d8086a5af) (ReplayFast.packedGroup 6 0x3442394913a09239648de490b8a9e12a42cb490382563c8a47dc621013e113200bc0171ca523de00b922091e7005c8c3418d802e0632476c01722b1239e00b917e8d47005c35148d7802e3c3a1a6c0170699230600b90ac9173005c74f4887802e41aa43bc01718a121a600b8eca8b7b005c2de402b802e00aa42ec5f100ba091442e8371042521762e3824500663f42429c2a925b5213e02e83a10d91211e7a592e4902b04548854809809e3ffa270c5fb00d61384811434589ca0d123f7c1470086368a3f3c04920011f565818a8f0c662bc236ac5d50c891b3e7ab8f0725b11b2602e90f48d8f159c89d46ad84620174019847b21ea1e9415a810b1d5d191e2f790228b73047c7ee402f805e3f9a2d7c5cb007e0a4c74945a7892e39322c7c3bd0a7e06fc394928f2345157e1ba930e8ab7055c0dd44cb816e41da238c017017e4a1a234c01701863a921f4cccd1db62e5a1f3c37d070629621c0c9a5133d000e86880031dfd03b601a90db010d02660098f488053005c92c9158804b45a40128b9f046a346a012c24f046e2e4a00fc38105de0f3a00bc0991266205404c893308d2026449980172636007c01284910a26144449d8def020200a204cd31b11da026442e857d002e03b473b85850f9e1dfc23842bb877a427a04cc01707d24c6c04c87c70e520aec47990af075e230215dc7cf0efe0f9c2be82bb08e30e0c85e887687d339dc2c243e791ee14fc72587290f8e16042b3891287cb20243e342bba63611c406f905d0aae1ba20cac5790ac500a6485858f109d005e2dc8029263624cc0ca86e90876024c00b93030c8e30742ad885d07d24174429401788e20f9c6b78d5d002e04b447d8c3a802f16bc2d386191ad6005c69682bb0d8a1b244438d711cca1aa41218e710daa343215dc47107ce0f946b78d5d1a9e34b46b685cb0fce2fec09387ef18750656014847107ce362c6b4843b0faa35d2076c4711b2900a62dc80ed032a00a435682ba80534c6c014801707ca1b54374855f0d9e34ec73285570d8e05ac6a384cb19111b3e98d86e90daa0e0c1b888d70d4a308428a46ad8b5e169c00b82290c3239c47a3419581da06542388029003e456c36f8577032e0d6a1f5c50b1a91065607684710052007c1f58ba71a92456c0ca850b8346336a1f5c4710052007c1f5915b03290fae07686cf08e2456c1f58869199a10e43568cd487d70f9c1f5850a8d9f16e407688470d9e33745d4884b8346352a423cb9d19a620fe0d18d3e8d9f24cc98d84710dd24c0c8ad8647183a4c2442e83e9014a212a2dcc4ab211e12ac28985a70b721a2498685730b2e154c36740ed81da0f9c1f285af0b4e186422084a7095620fc00b82bb175235fc124824f047a343c69c8fe51a4920fe49984910b0a1f1c394931b0dd20e5418983b5075620fa076c0ed08e22f3a3eac47f122503b611480ed0577042c23883e707ca362c6ad8d69175200d402f808721aa1c246ba87dd08723eb46bf40ed88e200a400f80ed1f1a065c27f86de81db169c1f383e501da24cc25584411ee2019c68b40ed84520d84085931b08e20f9c1f2857d0dd20aec13182550882124425393090b0a1f143e78e4f0efe1f540768d631a0233446af8d4d0066016c6d040ed8452042c98d8847117217cc24488e71dfe0f3c00180ec9173042c2388d091fba35e2423d31b10ee452c47647d5a63611c41f38b9b174621dc489890311da122429d8a0c857708a41b0847107ce0f940338d170882124425385850f8e1f3c394877f1b52211c6f282bb17362e8c3ea8b7c857737941f380671b5211c41f282bb1ac630e46af8d4d058217149764847a6360b6c17d83cf076a211a15dc3e700ce36a42388de505b238dc15d88b89c6f11c41f28c41186e30ac61e92d71f593796238801f004a0b540844da9821611c41f28d151726347c68d80351b43021c38487dd1f59345e114810b08e20f9c1f28273087209bc09f8da11a3234545c98d171a3e00d486a4da188e20f9c6d08da9173a2e6c5d18ce5172936a623883e721ea1c140838da91ac63d4c6954da9803e00947b290249b4311c41f38cfb1a12340c6728d009b2b037c98d86e90af6157a15dc0e1057513ce2798d2a98bf15ec62f42bb8576476a62fc6e30db92f6e1c3835a979f15ec71b915a97972f2c6d48db904962eca5e5cbcb17b609046ff4bcba55608fc5e74bbfa37e08bc1248df4912b4c1468747fd8ffa225411f82430456379244ac895045a4782495cbf91a020a5c6b0490b88e2242c23f8925890231021f4c3e907ca11cc98a8474923f2f2c11f8bd6921b172c3f3490b88e20f9c6ae8c390906358a47cc0cd08e5238e68191e5252522a62a184b102b641ba44ec2410456090c5df47bd8f7a3982367c6cf1b1d225e6ca8da1046a2eba44acdd3046237f2437d16d252121866e682371b3d20e698090ae8b6b171401f82430de1158e07c81d688e3158c49984710b6a4c0a416c45508a62ffa2dac4710ac616d4499849107d20f94416883908e6214e0529309109714fc2c087c70e5206fa41cc1b50ab624ea416c4710ac64c4c73b89328b6b158c49984711cee11c424885b510ba191e1f483e51d6116d62b18933260611c22b1c8150ac621722c7c90d121621bc473838302fe4afa2b1c56310ee2054014801f0a2614448f3891f032e)))) (q (q (q (ReplayFast.packedGroup 6 0x7b41da868b18061b34431c88d0cf222aa366c5a90b761a2c6018863117a1b34176808317e609c45bd486383ca2fc40f18bef04520054013831f17d205bc33c88ef05da2fcc139827117fa2dec2f8805d04261d342728da317ed07b60f18bef002a009c0b48be900760fcc0f686cd83ca2fc40f18bef045222f41768bf304e609c45fe8b7b0b8e17c402e914c83db07945f881e317de08a40f6831f02aa056c601884310a20bb45f9827304e22ff45bd85f100ba084c3a684e3179e2fda1f9c88d02aa20da180c8a5021a1b34180886311060ea41d183f290c70434180810b078a218a180c6cd0602042c2d481e5002a078c01180d510da33f41ac83ad03820ed44408c89063e3cbc6a3486d82161b3400a802301aa0e9c44183ad06ee2202366c301021a042c00a802305d61b3406a886d074e0c2a436d06f21191b360f281e317de2fc41168bf48603042c18082eb215a0f441854301821a0c0408586cd0752220c431c2ed06162fca366c10d06c21b341c3905d11051b36086830107e7220444485a90b761a2c33c8c028603042c2d480150b76008c06a83a7076a0eb4180888311122204176868b0cf20c2c69a43018216005401180d5074e0bac18590ac821b042c0f1906b114a04341f9906710fe0ed41d383ad05c222241808883110221241dd8e5a87e7043445280ad07e6042c436883b074e22cc3668ff710c60ef489887751c9e458445a486d821a229408582e10d9a3fdc495838b1856038c073886c9857042c86d492b9fee079400e802706b20d5c35281968d9b00740118102821b229405685a903ca005401381e3021a230c16a8e79076a0ebc36586cd02d220ce7a2883c821b229405683f320d6042c2db85a903c624ac41980e1021a3fdc18590e1076a19148b5827121f120ce45283f3021616dc2d48c3110663b4c36586449067042c1f988a5186202b42db85a9003a009c32283b510aa39747fb8197106605fc6154e5d803a008c08086cb0cdd30c600e81e3004645ac6188101059e3972618cc31052e30fa495c2f5074e419a1f9c3f3114923861c1889287e70d8483581e506b20d5c88490e707e5230e4248d07052234c2424c297052a33ea1f9c0ad0162029408581e5003a078c01190f5109221641d683a711860fe420b892b11c20a5c67c8c3119fe315488586310f060fca885c8d306ea23ba470c1e5003a078c0118d07187e34746a98c550f063fd2461c015004e157472a484990920eb41d388c306ea2382884c0ad0b6e16a487a8644a1f34acc5c850e7815a044408685b70b5243d432281e321ce0a5c5c8843b1a0543d61d783b5075220f41ba8842a1cf2e8421d8d6ca1c320cc072884ca1b70c1c61950d191a619f449050c58cee231a83bc6451b0541ae83b88a505d642b4452810b20d608a40f28015003a078c862506ba0d60f44868506b815a0e1c83583ad108543461148394a18b025495a50ad83ca34440f18cfb03ca3b8c117843f172942360f281e319fa344c1158d26a0ef08a408581e5002a00740f1809523ad41be0f281e322a23442835c3c505de0214114810b002a007404a830b1729419e43e80ad10694176011801d002a0eb408580d503ca078c5fa8bef17e20e2404a83af16f608bc444887d22ea20d21a4c30d06911b6635186d8a0af18047d75027842e0d627ecc49715493f4696489649ecb0b5c46b82d29ea7262c4c1c4931305006600c800f01ad3d2e9008e5e9e93439c0e54f238d72150c3874efd8aea242a752d2ff22453a7e1dd8f22824b3a9458a83b5162e14f40928e9f16220eb457083a7160e3e4c0a790569d3f3a9458a8b0f0ace24ec3e388071d3d39de0bf9096824b39dc515812515764c4477e8ea5162a39dc51580a512e62c3c24b8ff701c2426a77ec3a7160e3d2477e89729e9339dc51581251e474c4455d4125874e2c1c09282e705be25cc0648a96824b3c8c585812512e639dc5158ea5162a3fdc587812b0252124c69641259e462c2c1d38b07077639dc51580a51d4a2c5424c8ff701c2049438c877b07993c8e15a8e771456032c06092069cef0ec4791897301962c2c1d38b071cee1f3c3bf8efe9cef3a9458a853b0ad239da791ca97074e2c1c17683bd079a1dd47279161161d3c3e7288ece9d4b3a941da8b169d4b144c7528b109dff0e0c85e4ea5874e2c1c82488110efe3a944b98383079e3bf617683b1152d3a961d38b0707622a5c77e908f162e3a942898b109d4b0e0c75290491456204481d877f15763ba616f8ee89dfb12a4585859507622a5c1da8b170c9218cc6c34e8d8bae3a3277dc93b22f21f1a76dc0f1002d1a8633e84d08d371a8434d85bc9d873b0c2c04ecba45a30847954eb1a0ce0f32757c383257d3a967528735252214445894ea58e52201c89a89cf1d3f0ed48248b169d2715cc37286da9cef160c2498b0e9cdb15d4795801703a9399621d8ba89ca70ef490181ca9c9b0e0c71bce6d226937be2a2815d211937961a791649b5700cc117805d21f2084a6d4c033023e3bf26d0c5fb219e3bec7d34d95846a3d4a68bc49b1e023f32628c03500ba4312610c09d0092005a60ecdc7204e11d2325c2ed22e642521a6c34d0c3e1a0c3254bcf80763a24754910725e52df601d86131fb21f6c0ad8daa934b0164884499f9ae6311408a8ba6927714e42c0493387fa) (ReplayFast.packedGroup 6 0x35141818129026204b41148bf51a7e3fbc5cb48478902211a3f9c383124e4c3c43947458712409a38ec5b70b6240ec735468186ee39fc3c046639d0a47520afcbeb07120d840f183af02be33ec1e787770e52201c3318681126a237c29f83b91d8a159c48a46818a9644948718297112222841dc8ec50ace2262331c85710be210429e83b9109a0c3e2b38ec482bf078c1d78beb07120d84189822919f634d41e7803b21ae1dd43bb87450ece1ca438e87f30cc6217c42083b9122621440af850d061e410c42a46639a6a078c67d8b6716ca16dc2d481571136198c3228d308cc7174400a81e300460a5c1468849224a035434088670cc61daa44dc5b10b76224444d850d0d4e227c34c8d3697d7499421f9252979f005401180d5108220848d88890841b009c00a816903c6343c69c8c9b041a301a5d8c36911b922c60f18d2719fa0a4c2db92530daa350a424c8491761219e1dc83bb10ce21b44584bb197de0a4c5f942f585ea0e5c92a492b861a495247fc53d0d8123868fa83ca82e706140b948c783ca064487f4867877a0ee443348b58ad222ae29e858090a321446d3885e90db079441a427584ea21b446347ff87961ffc35a488d91d21a3c41441ed83da22ec1ba88d4910722dc45282df11d10c762b4919c856f0adc4524295875216a42dd829507460e9c1e9868b110620bc663831d11a1220e00a802702d10a56452829503c607943fe887d8452220215bc9370c6623fa14ac87d056e0e8c1d388850b76494c918801503c6008c41782950126035214ac883052e0a546d6488398120a4c606487d856e21f41d383a30b52005401385bb03c63c64345888310c634e41498d0e9107078c7098dd11106331a444cc870526320a441c29307e521f61e9887d03c607943fe9265110316c42d4861890ff434433c90c490fb0f4c9328884906f08dc5d8483581f20b4a18ec15510b10ade18e82b69067225c5e2822f1ba50c7611485b10b5207940f186191dc50ade1d383a30b5216ec0f18837056e20d4440888910fa1a2c33c88b4856f0e9c1d185a9002a009c2dd82b707a63c64441868b10650ade2db81e5002a16ec0f1802324a621fc91886d501aa049c6988d431a0e34746c182d3187e0c7415b88ae91070e9c1d18015004e0f4c78c88ab11a6223444191a6916b34d46258d0a915716a42dd868b03c63d1241bc3a70746005401388ab111a20dc78c88b491570e9c1d185a903ca005401385bb03c622ac13c83d31e321a2c419888311c120ce0f1883291c3469c45a88d2910716dc2d481e3110522d62db85a902aa191464948ab874e0e8c41a88811112152c455873110224102455c8890a9616dc2d481e3037e220e32288c290ff16dc36a85bb03c62ffc6a18d07118648c4446831d1b0520be4688679126d207e4178679103d21b60aa8850907b079400e802706b2066a1ccc80d10221d5c3bf829d07320f2206cc3b101b1207696092091a3608bc682468f85da229218dd3110cc2037a13fc27f10510c061dc83bb11610bd68278e591ce509d60ab815b107909c62b6817f1ca5083614883f283db0d941b488bc83d714fc466410d821616dc2d4801503c6008c086830103d607b41068271075a0ebc1d180d517de2fd43228bff11c20a4c5f982750d5e2ff2138c8d103d609c40f283590a0a0d5a138c10b002a008c0f1810d03d607b418d80d5041a0c041da843b087e494c17a801d03c6008c081808b063a09c218dcbef063a2fd213fc0e301ca22d2106c1e3060207940f5827f03da08a4086833d041a2fbc5f88bf516f6174418e803303e21cfc0838f6b084e2fe2106c10b060207ac0f68015004603541d688d103c6079413c8015004603541da82f5074e083217ac67903c60bd4477837719fa09c618f81c1191108360f281e3060e09e20f6c1ed03d60c04114810d021616a400a85bb03c6008c10680d517de2fd434784c309ce138c5f48bf717d6174c76e8fc8841b07940f583590b520eb41da8f2e83db008c00a81eb0216043460180d5075a0e9c0f18d0b1a8e070464b831b070622f20f5c301045204342d481e50b760cf41c4838b03da07ac436868b1a420834854881d04e609c46bd8ba50be2017410981070fb2079469085b70b5219148758d82903b078c685810b002a008c06a81c1192e00ec69a81e51a42078c68585b70b6216a400e8e9b1aca3dac3a68ea9259e41da106c3010b5216ec1c4886d0d1607ac0858023067a04341c581ed003a207408081e31a16042c00a802301aa070464b803b056a079469080d90452310c169806304e609c41068d7b174a1d342e38e891d52441c43f481d83ca348408580ff188620741838d34903b207415b88b290ff044c08a8d351ae209cc2338d7b25be355a436c10b002a008c19e810d06020e241c581ed076a03520f5c10b002a008c19e810d06020e241c581ed01aa0ed40f546cd9d860f3a0f5c3010712042c00a8023067a04341c581ed01aa03641b0886303d622f446982ed079e1df43cb8677118e143c4658513119a14f48ea41eb8cd60e2c11481e3067a19e433e88ef12420bb443686cd04e607040f58f43190634140cf86a919920d4c68641eb889e07940f5831f170a3214648805d0be2084c1fc874d2226322a366c1e30d9921b600e81e30f861b3667d831f0382321a0f6c5a90b76)) (q (ReplayFast.packedGroup 6 0x3bc6918d7d048600ec0f382db259e3aa43ed9023033e17b466d8d89189e434c3ae421f9afa090c10f8ea90fb6107c218c6471acd087e12190110f4a4b3c60282891b0a11bc7a64003886635f40018d0d0b8e090c10f8ba7083e10c46b38d7325ca3d5488c42259f56362210fc113086635f40018d0d1fba106c6b34003886635f464c800300622e9c2f5821e8007179c0298003174e089412b8e708bd7095c80a422580062e9c2198d7d043f348c7cb87510f26107c6b392e5086235ca001c4331afa3264089824f034a067c6a48cdb0006348c7cb87510e123e9a001c34f04aa402403c821f044a359c15a85eb0c12000c2448d888b9b10b46b945af8a06336a259c19f193110f62198d7c858f3bcc6c44105887a30141638ba7046217c42e386130fb23f4c08242c7887a30140778d370252027432c8d850462171c0708b6f16e200cc87592ed0fb61f6415a8ea9020e1e940f8828d058e445c6b380771e4910f607080ef16de2dc421a8ba700ba046c803884e886f1abc6c64105883e359a077c105174e03bc217c4291acd04160828d7d085e35642e9805d01de359c11584231ae6047c6078c511e123624227845305123dec6c24105885e35642e9805d01de359c2f885af020a1e146c282b521be3622217c03301de359c2178d7d0b8e10647938d72885f03bc20e8d66820b08ac2f8847b020e1fba077c437020a2e9c077843d1ae5041621b85fb00d600cc2178d73020a301401b81191fce17343ef82b51b0a33b46c4442f806610dc2fd806b0456339408f8d890d9217f438387051d52041c96782111b0a0ad47ba4105806610dc115842f1ab2174c08287050e7e1e0c4d292cf1dc23fd46228d850512113c33841058bf601ac083821109660ad4622812b013a041462a80731ebd10de0358d7d0b8e1efc5d380331e4e00dc21b8d728f7f35f42fd80ef1ae62d946be8437980a17ec035822b086e2e9c3f781070f7e11ec62282b502560274081807325aa336a3f7c5c71ec110de2e385fb04563d840838fd31f2e3112077c5fb045603bc62284371afa171c88c8b650fb23f4c6024437845603bc62287ef180a01047e981270e7e1e0c80084368fdf08ac7e58437886e3562109c5fb00d61fbc3a6878f04264b8c7884c0f823e1f7e3648f0d123519c60958649076a036a19bc5ed023e43543ef8d6700b63a5c66d419d845219c464c819d1b1a0cdc81847e984a22e9a0cec5ed0b8a0f7433686af0ec235240ee8d23033a336c0cf8429174d19c68098bbb1b1a0cbc32ac6af1a91001e229861b0bda17141ee847f0caa4b1c6758ff507de1e3c003803d1a1a19c464c90131b19195623f861b0f061fa432a425d9a9209741238d0d008a1abc6c683371f8530360228fe498131b3c0d28c0517d7308464c409f813e118439147fb8a7a19e43fd878096cf004c007819a96cb090c6df49cf85f6418a4dad2b9215d24d61de8e72911f223c6814717892e1c5a499c57b1ccd249e2ae893282e70f040b9455b8a8a156a265c549099505760ae90aa87ef00f41fb492180ba3ea248dc05d1b29245609289ce91f7119447d46258c761892472d1dd22a50e8602e83a091bf079493d48d986e2410a469c371230100de01b8c52919b0f048e148cb8aee1a6c36d48c78a7e26a41da88509177125c53948b38dd23b4a44fcf5f1db63fda428c53d14f9212697a85808dff22941d286ff114a23a41d983b110b20eac40b88b7077639d449b46ff8dfe22941d288e88dff22944248851113e06d41e282db126e152c459862721c6203c37f83ab209a205a459c1b5078a057c00a802703c60acc1d580a502d2205c892873110221f4433586e91e89227e1d8885890930ec442c82db03c60ec41c1889f217a1ddc3be89b50f2e0ecc424853f114315a42c0489f90da21ca3a1c0370e863b8244dc5d318a1226611582431be9225e44b822b04822ee243cc09324c921061d28294863716dc2d8831a83db20a41da885907520ecc086810b002a008c06a81ed10a2079429f887910822fc40df87290eee1f1c1e783cd0b4e0cfc46c48418a7e02b442088991fb20ee42b38ec682230ef42b492bd079a04448c441ed83da16c42dd85a90b6e458a3f9c7f3079d1c5e17080e70e2d224642c90a7114921e6421889321422392420c841015a224213fc27f10e5219629f864a83db0ed40f6485f88ea113242bc2ed181d21562b986dc84eb23541df88b283db0ea41d785730dc21b6c2d88015004e16ec1d9810d0d4e14340b8827503da0e3c644485187520ecc446484d8a9206f2424c15f1269205e45e815f119a234c42c882f0a7e23fc40788110f2e1dfc8ea91bd119622ec46388b510c9057e00a802702be14340b5881704ea143443f85a90b761a2464b481790b2212440b815e9093057c286885106c22164424884c90a316a400a80270b76078c0b59190909b38dc4904849877a0ee443c88c711bd205e286906d12351fce1bb836b1175057e42c8937248e057c1d588d082bf216449b87f30706152c1e285b1003a009c2dd81e3076e212444683cf0eee1ca44038e5f224a1b040a7866b0676057c185830707121a9c0cd915b059e074a0afc3c5111a16c42d481e5002a00740f1815f0c3202545d69067102d21262db85b1003a16ec81d871d25623d7c7fb8e9b11061a9c1a98d271a7a) (ReplayFast.packedGroup 6 0x36140248f7b10a636247f58c4481a700dc691805d000635640d28c9904720d8401a807f0346021c66d8147084e359c21c8d73133e302400a883d1b4613b43c78f10806f079c64c80031ab2034c12c8d0d0ba609945d3803504c6352412f8d37045207941128d6700be00dc602821f0e0e3a247548ff525e24434129844f1b0a0a246b981711ef643546c4421f8006356401a89a50346087a129c0031ab2034c12c8d0d0ba6097c69b8265174e08946b3805f006e301401a82631a9208a4978910d1b0a0a242358f7b0ce236248828c44844b000c6ac80d304ca2e9c01a82631a92097c69b82591a1a08a411287071d123aa488e92f1221a3fcc2618d8505120e846c6422583ce32640018d5901a609945d3803504c6352412f8d3704b2343411481e5134a068c6228cdb084630846b98fcb1809079e0698265174e098c1a641719ae62e9c08f899f1f1234da069c43f174e034c64c81a5033e352475d8cda82073f846c440d38422040c66d80d31a1a3ff40d18d4881a7040c66d84391ae601fc0d18d4901a6090469b8f89188a05c46c892c3054a3e7a069c0d3087235cc0818cdb00b6000c6ac803509da079c6228f89189e34dc6c4811f21aa3ee46b341e78006356401a8603022a021c3838e8923e62d8c6c2410381a613b4301807902063a6c6b341039012343475d8d490206051c0018d59087235cc01a807f03ca017c3678c09180a267c02480871b461c1a069c439000635640698ffd1a1a35cc0f3929d21823f6c62280571ace1204208878f1d1247cc7b98d8483cf079c108c43f174d07be23f8c4883cf35cc0018d5901a63ff468685d3007e3aec66d805b03ce31147c48d37048200dc08f80871e1230143838289013a01240e0900483cf000c6ac8d731d76336c02d807f0ba600fc070811502e234dc09f8241134a3c24383828905263a246c28ee712ba113c2418f7b1b1105c608a80031ab20b346c4848302e21eec6c2417188a630b48f940d381a604162138d6681a710fc5d3805f1a92000c6ac810301a63e2462788091a6e362468685f30ba610546d480370f1e35cc6028e891d5204ac3f340d39a9210fc5d381030872034a081c2451a1a013c73d40d3988a2e9c02f80031ab200d46b9899f09024b840434003800610d45d34003800610f201dc481093d000e216803b000635cc06984e5201e343201dc03b1a46000c1fd842d1ae6034c6868103042201e41f540d38076348c20d8d670bde09240198815188a01d40f785b91a6d00ee216803b07f60fe40698705020e11ec15a81e700fe000c02881051a1a3fe419782671e6634dc1d889cf1f2e05c463084c71889041606987090fba08f42f89022807708f400184e5083610b48078d671ae600ec68640d380fe034c68686c9085a35cc082899e81a7079c00185e71ff20cbc1338d371242301411283f901a5089600184e5201d079e11e80031a92079c42e8d371a1a094c1128c050542424c21b425380061c14083874f0d5e336c6c6814721260ec4274422580ba10620f3c003044a106c0f3422585b6184403f8d491a460a0442e8d0d202610da10fccdb184231120f3cd4903ce040c03c850a83cf359c6a481e71b1217bc16d82510c2201fc68682830066313c62288150b99040e0f280030bce08446a4850b000601440a3802b09ca040c80741e7849e079a108c2551ff107be001805103de09441248d491fca34320f7c41b1ace17bc0f78d89059a1fd41298d0d006610b46b98815188a3f74085811b1e4a30120f7c41b1ace079e02f800309ca10b46b98ce31fde170460289ff1b09040e3268ed6807717c4019821e8007000c6a48c99086a06945d34003800634dc2198d7d0076014e2f781e71acd00ee64c803b1a46000c69b8435174e067c6c88cdb07ae3eca01dc4331afa32640298d0d046210d45d3805d044a0044007804d180a00ec6c690d70e7e1d1c083870904221b247d882b50216040c622403b844a013460280531a1a10cc6be8231086a2e9c02e841909c610cc6be8c9900761c1c75487a503de0a246c283a19ea23642112c0531a1a10cc6be8231086a2e9c02e8c990076000c5b78b71044a301420d842d1ace35cc7f7881507424b6220cd2d90b9908960298d0d086635f41188435174e171c64c82251b1a36ec86b4225886635f41188c990076178c271840908ce106c6b98d67043f041440a8c4480a7000c69b80530bce099c73841e78be217b46918d8900fa096c3fa4003886a079c6868003188a10cc64c8ba70062087c1128d67083201dc5d38d2300ba35f412785e703c635cc793811f0b8617040438d8d1b0a1c1408392eb1b121f34303861f11963a6a112cba7043e348c2198d7d049e3264018842d1ae633947938d890b8617046c68d850f9a364210fc4331afa326401882251b0a087c6b390c9023e173210fc4331afa10c46c481e71a1a326420c821f1ae510c60f38d0d0006311464c8c4f04aa0d360d28d48844b000c62282251b120cde16890fc844b10cc6be81e71a1a32642e6821f849e00c408f90d5033e359c66d81a5201235220f3c003188a10cc6be8c99007603bc2e382431a46087c5d381e71b0a177c11287db1d5240443d290d7180a0a246c6804d08de27fc481834d1ae60cdc6c442259afa090c21880ef1a4635f412182250c1e0b447ba41e7974e))) (q (q (ReplayFast.packedGroup 6 0x40cc6028d0d013a04ac02580d91e3d040e6c2849101de348c00380d3174e000c6ac803500fa1f7438489a5188a00dc6be87db1d123b6496f87d91dca2dbc5b883371b1217b40818541006a017c85c90cf010e121c24284b10232149a03ec0ef1a46001c01b8d7d000635647d68d890c120b6c0698ba7006a171430985ef1ace108403e8d73023e05c404387071d123b2460281ef027e00dc6be80031ab210846b980d3174e001c01a8171010e1c1c7448ed91d3614447a941ef80fa1824168875d013a3a6c8548108833b021c0b8c05b0b5e3a6a077c0031ab2034c5d38035006e35f42e28f271ae603bc081c4211acd03be0698ba700ba00dc6be85f10006356401a800701de1f643ee92d7020e3b943848cdb1f2e433c04392ef188903be0778d0d01a62e9c0018d59006a00dc6be85c51e4e35cc8758d85020604640898c05188a012c157846b1205040e01b8d7d01a62e9c0018d59006a17147938d731b2216549748da1098613b428a40d382e206746c280d31a6e040c69180ef1a1a011401b8d7d0be2001c0018d59189a337c6028c45024e448415783ad1e61067601b8d7d0206348c2f880d31a6e001c0018d590b8a184c96687db0fb23114744806d25a630147e98127013a359c2128d7319d600047c384c8820700dc6be81030bde10ba081c103000e000c6ac80371afa171430986f10fb2113c772843b1ae6114c6268d85180a10a46b392e5188a36947a682af1a19040e01b8d7d0006356401c803d007e301464c8d0d04ae404c6c68f050ca9034e00380031ab200dc6be85c501a6361421d8d7308a6040c30986f1189a1f64016803d007e30140838c991a1a04cc15082691b82364c1978cdb1a921d3c6d78d22820700dc6be85f10bda040c69140d382e24204686819d1b123f8469180d3006e35f40018d59000e07bc6c6910f193210a46b392e5042631140968f5f21ed07be30f80031ab2001c2ee8d910d8a39e43218289089e3a020cec0031ab242046868007006e35f42e285ed0c261f64772843b1ae631346028da5188a3e6c2174007800e36140f7819d174d07be11480371afa093c12882491a6e35240f78d0c833b001c6c282111a4608046c48229006e35f40018d5900e206746868243048e34dc6a484290876359c6b987c308fe30147ab92e70f06311477282cb1f9a37940348cda833b001c6c282290339084601b8d7d047a08c411b8ba71a1a420469b4201806e35f41008d370422348c11e8231174e42046864211840234dc11480371afa08440f78fe11a1a09245d34201845200dc6be824f04862e9c686819d808a447a003c229006e35f40018d59000e34dc11b8243049a348c6868d491e0a3014613890d188a313c6c44171887635ca003c2290006356401b8d7d0b8a001c691823d046208ec5d38d0d1a92011475e842908761f046c68d671ae6311422992e525ce1e3c6028e8905423d041fb832f1931001e11480031ab200dc6be81711a1a09245d38fe1085210ec6c48d67000e35ca0b8c2110452000c6ac80371afa171410087f51b1217b430d8c0d1fca2e9c0258c0525a611643c187870f123b943f28f8b0c6a0a240ce8d6702e242e2108c0371afa352412e87e8840300dc6be800f00e22e9c12891411a9107be2f082a3065208020f3c0031ab200dc6be85c525ba214c686804916fa32620b8cf9b08fe31146b982cb026201d47e28fe48237017402d8d231f7a336a029c03700a635f2082c5951b21034e0018d59006e35f411885f11ff500de10880d31a9200dc691805d0006356401a81051a1a03bc1178d3704e610e46b986cf180a046c6c48feb188a04a40b88f7f1ace11fc400901d056a0c146c24171806e348c2fa822f000635642e9803503ba0f742ea85d71b0a36348f984530c361e0c3c3878b0dda1f9437c86350ce607c208dc0d31a9200dc69181051a1a03bc69b84391ae609cc11780031ab217f462b8ef31b0a168c8f984270f063c5c6b34105820a336c0698d491ffa12ca082c0d31a9200dc69184271ace04140b88d0d0bb609bc08d8d3712360b1a08dc0d31a9209bc2ed80371a4601740018d591f4a10e46028d7302363bcc0f78d8882e300dc69184271ace17ec0698d4900ba000c6ac803501de174c1178d371ed609cc21c833d1ae60e4436788150626301462281f1013a04a40399276820b109c6b380371a46000c6ac874d0ea23a2438487931e2a04146868ff50d92125421c8d72820b1d44384874d1d1200dc69184271ace17ec0ba80d31a9201740018d5916de2dc47fe826f193233a41fa8d8d0b960cc42f28d85180a0a8c4908d3681a700dc69180031ab200d45b78b7101a63434082874d0ea23a243c981a50346326466d8147084e1d246b38d8d1e223c542e7856b1dce3ddc2218541098a1ef2082c0371a4608e402e80031ab200d408287830f163b9438580870346042c0b88cdb084e359c78884ed1b2d041608280d31a1a00dc6918239000635643d48cdb034a326402781470e9236342e78f7709860cd40b7417180fe10e44cf40d3806e348c11c80031ab200d45b78b710ba6069464c80d30e0e1c147448ea9020e3b947fa911d221a07c42a08289062a05c46b984231ace40947b58f111e2a0a1419f84b10ad6110c3b84171800635647fa844f006e348c0778d3700ba00d436791f3180a) (ReplayFast.packedGroup 6 0x24bc44280d5002a0e9c01b8f5f075a007443c871d06a6079a00ec5a9004616ec06a80150aea00dc1d6868b1ebe3fdc2d881e5003a009c0f18511028a144c260881301a621fc236844f1c0e36b46ed8ff51d361e0c6cb8e0a80470ed406a401581aa0ed40f6803701aa03fc1d885b70b5207ac32280150952008a00ac5a90b6e00dc06a80ff076219140f680150196008e15b8d30802b03540f585530ae616a42db83b10c8a0054013802310263954272885f09b507ae0f580d483db221406a81ed03d70ec41d381ea83db00dc07f83b1074e07942a9857311060b541d68879071e12ac2cb85110da6237a07fc3a701fe0ec444640ff806e07b407f827f186507b601b90b283d716dc2d483b50c8a1ba401b81e31b0e34e468782930dfd057e33c88bc81ab00dc420885911d203540af81ed0706083401b8d390766005401381e3075e05a464383f30d96230c94a81ef03d508361d78383002a009c0b488d10dfe078c0f7829102aa320a0f7cb23079507b60af803703c61ba469c8d0f0dfe07bc49b415f91d20054011815f076607b4106820101b908360af803707661b841d7820c83db07b40af42018952423a0f7c2910526469a0f3c037071e21e206ac88503ce00dc10080d50772219c5e7868f1041035601b8295042200540118893108623541e0886b262207bc44680d52361084618082748403080401b8295021a208c4218893002a009c0f18879071222f41db816902aa222464d86cb192508061de8873077600dc14a810d002a009c0f7883b11160e0c10083af02d222bc0aa8883190d080601b8295076e0e2445841ef806e0a542db85a9002a078c01193111032223406a81ed0c8a230c5f941e783de079c01b83b311de0a242d485bb0dfe0eac7c2881683df00dc42041e7806e0ecc0af83c505121bfc8dd4105825a3fda081cdcb020637cc1178bde820709241188bc0806f08440f3803702060bfc082888483cf00dc08182fd0b5216dc0f38645114a0be445b890f0b6219840f18135025a04cc0f782010422084c2418e47052e373a109cc7b052e3162108c3d50205080601b8133025a040c10083d517cd08062db85b1006e040c17c8661116e0bf445285a903ce191409a812d026607bc487848307aa308a0f7c1e503c6340c0f7829717ca306c1608c0a83df38fc6f682c118e9079e1d48103820616a42dd85b10b6e079c8b1803703de0bdc108888483df16a42dd85b10b6e079c8b18103121e23a401b82db116e0eec1e687751c9e3b3c43986e10635079e48788e905b6079c10088b7077607ba100c1e7121e23a401b82db05ee221410981ef077a3fdc43941ef90b214fc18741e7876a040e0f3888503de040c0f3888511d216c42d481e503c6057c30c820126160eb43db41038b62079c2d481031109079e11285b70b6200dc17b86610b520bec32288e901be079c3744225806e0bdc45b890f11d20b6c439821f9e1e3b32100c1e503c60802109c03703ca078c096820084231b84081c61902050806440881c83cf15ec01b85b7002a009c011815f1fee154c0f341ef8b6216a430c86e90205079e09881291026395427284db256e11320cec82d17ed05c604b8742828b0054013851302dd046e456882d260d040e0f281e3020504162d882290b52078c0f2861901dd040e6878d7f04623492077cbbf237e367c11e8dcc81b314f42d340d3802a008c06c8812806f07b441482db01a624bc07788e902be24dc35c85b70b5216ec0f183ad07622344417868b0c8a04344528b6d1a16360c46e828d0fe60ee401b40ef905207b42d480150b76008c1d183a7074a20bc345885901aa22940568c0281a7034c47483a710b206bc06988e903da24dc35c88290b6e16a40f2801503c6008c1e883a3074a234432280d5021a229444888dd015a1c9c1868bff17de2fd45f8828d067e1daa069c1ed126e14f441482db01a60f343be87970b4e243a069c3c50afa0eec1de88b7235621ca03ec37720d1014e29e8eb0806f0c347754007828a018437540038006356401b8d7d01a62e9c01a807d1a6e03bc6b980531a92001c3838e891db21f8c764844f1b0a30146c882a90c921b1421b4007806e000c06980ef088235cc6ac8ba7006a001c97d8c4500ee040c02e8d230c1e05c2081c0370006034c0778441174e014c6a48d590346336c2818035000e35cc97d8c4525b20694602883d17d5014e01b800301a603bc2208d7300fa34dc6ac8ba7006a001c6be80530236040c3ed87dd1d121c2476c87e31d92021c2278d85180a079c4cf4103806e000c03e8d3700a635640038fb51af903be03e8d37000635640698ba7006a001c01b8d7d0842359c02f80ef010e042c08287830f16041c37c8d91020635240ce83d71a461ab423d8d0d056a099c184410381a62e9c2108d67006e35f42f781050f063b9486784ed0206129428a81a50d5e32642738d8c833b096c1eb900302570eac1ca4105806e35f40698ba70006356401a8ed9089e040e0698ba70842359c02f80070006356401a80ef010e042c08284ac81df00dc6be84211ace17bc0018d59000e42fa03ec0ef1a46001c0698ba70006356401a807d0fba1c244d28c4500ea00dc0818d730882047c307819c8207001c0698ba70006356401a807d0fba1c244d28c45006e35f43ed8e891db2113c754810325a6)) (q (ReplayFast.packedGroup 6 0x2cb2273c5a51fad006600c8f1a8993159c5a644b387fa11d2088c5690221127e26a84e6890f159c5904121a35204848ab431d8ad21c0418e41218bb6440a041c5ad0b6639aa03ecb5d090e127c4c4807d155a0bb489587751c9e29241de84b280fb117c264848700fa127c4c48aad010604843bb8729228627ca090c2ed2255020e4c48aad05da15d42a78e691e563d7c0ba8083030e0304409814f07061c92041c0e11ebe39a41d6898905da113c1e288e503360e0c1c78147079e349c7f1877b0ef22a3418582cb014a23ec23187190df61b7c6a282291a2604846a18d3b0d2617d404186310de21ad2264c487093e13244c444b3969a45845244487876227cc1d5848680fb127c03e8ad50b1a262203ecad50aae127c03e845f131245543bb87290b3e27cc28984b28b3f15d47fb916f232e028432684db1fc5155e24f855708bd16361738b4d043e29222abcad513120ec44f991550eee1ca489a80cf8a262d52003c0cf000d142e067859e801b033c0064503819e1bda274c0cf0dd5139e067876089c7033c37644d5819e1bd2269c0cf0ddd13361c188da80fb127c4c4807d09932d0479d8aac898b0eec540407d9312131403e44c7877a0eec50d44c593122d041608ad480fb13144f98b4115aa151c173807d075a2bfa262c3bb076226fa24fc469093e2cb2259d143226e2aa208dc11b1159127e4f983a3090d11a61d38b2c88bf117c23482931311123640386b90d861afc28e831888bf2624777849f131212345ae89890a7a2d3455680d90f8e201c1d5845e893f11a4596448d85da108a0c7c567031d11a65ad83a7074a26245a6856708d1121e9238afe88df1ca4237448587f247f223dc37d0ff511c69238aee88df2bfc85789f288d70da48b841118ace28fa087c58f0222043c08e8a0c88d32ab485189f288cf2e3c070913288bf1e0457f443d8a7a412c45a44378f022ada218c677205e411a03ec67900f910be146809d1e55108e1c1928c87c70e541ae43e1870621221d0c6051f390c163058422819f0f8406783a10a7e24442b3838306090f8647583a912720e84067853f07c60f8435c81af0cb6159c48844258aee005485a86dc81ab155c06a86d088473a6c20b841980ee074a1eec3df03ad0e762ab86d10c7a18e40f182551e3a079a0c2c1850ada3d2219bc69d0dbd0bd625d866885830eec8c742938dd20c5a060c0c101a200aa067c29310b6033c49c83b510b5033e067892884eb159c5f6418f86e20ee442440cf8742033c29e86b90831033e1d082c110ea063c29e83dd07c23d7c7fb8275014a02740af80d1019e209419b881a84eb09d40c782f51f26209a13ac57723ba3fdc0c782f5104e12d48588144831f3d7c0c8818f03123fdc10880f1076e0e9c1d6838f05ea23241be827485830e841ce853d08461e0440787970581108e1d383ad117d0fce1f98f5e85830b042c244218d4a47121cec3a107060bd41ce85670a1e242220cc3e307c206c42b4865a87ef41d416f927487eb159c24643f38a0a3da21f5c1d107bf03d4078802a833b0f440e881d7030e14c4108819d076d0f4607a90a4873b14f41824293852605fc1c88874873714f43318780860b0f8c1f0884907360e7432d42c1892e2442149c3a107be0f8c2b284f51d061f242c285810a7a14ec182885b05260b041da887b120a0b1c4188497122d0b1e19f8ff685830ed4491429387be0f8c2b284f50f721cf40d882c103960e74149853d10b60e9c16343b7828a3e4a19fc0f5067d0c1626184ed060a14521d0c30512610e460ba8f5e869b082c1a542b782b60ada163c2c711e10a4e1f183df05250ade33e82b6867f03c40a28ca0862b0dd47dd904c860b0cfc2488305094a240418a885b12220ed41d889390ee6229a1a4c67d1bdd0cfe19f908f12710cfe28982f512390a4e14987b509e90cde83a8633101a1dbc22f43318f6244d218dc7b30f550c561ee83e1224615242c642c18ada4a4439b8e8305810c3e1c18da6860b12ac41543018cee39f217ac3dd07c619dc2a184cd20910b1e1da884485830f8c1ef817f09e90ade269851909a90abe15780e701c6290a157cacf01ca287a0f2c1e503b10a961bb82f4852b41348e9834885270f841f1870e833b0844051411b82360672148c2f1171d0a362ba827f831a075201bc03f006d09d635d83130cf21a346a34265a60244da11ccbd10472377a12fc12723b109762ee862101a5096e12181f0802b00544654259802a227a12bc0151841095600a86d884a7005434d4225802a39b2109c0151d95084600a8468841b00542384029802a00a200bc015002d07be00a88f683db005447941eb802a3bd20c6c0150319079e00a88ec83cb005447341e3802a1a8a0afc0151181051600a88b8821b005444340ff802a21da06ac01510d1034e00a85bc805700540154037a23a174c7b1401581a600540f181e5006e3b8a069c87d0029009e1208bc2804708d45da401d846608fc5d54015806e03541d38015004e0ec443688830046035400e857d074e00dc8dd40278046221406a83a7006e16a42dd802701a60ec41d6868b1a6a207c431810d071e2ec445840d381aa007401180270afa0e9c47780370b5216ec1d6868b02be1ba4709401d803a005406a80d3074e00dc1d8886d1105034e06a8027874e1bfc144888c803b) (ReplayFast.packedGroup 6 0xf540fe9075254e29fa1eac49f03260f5476941939032064c29d87e68327127c1f288190e3a193c29d85690b061f1c40387c50f362b3c2f680e10ce2064c0c58815042204dc21d813c902b205424f46718d4a2f6c1d3867090330f9424f85690a76160c3e28e4f1d9e20641d28aa490331f1c403907516a51a1e5ed8af683fb4a9c55e41678d0e059c0fe42b99a5a35bc15c8d188fdf1f1c39487ee902f2e54643819f199520561d186718a7619c441c8ab89013284485b89968feb245485b8a968fe7252485b89648fdf285485b899a8fd72bdc41c89ea8fd3159c3c447e7a54e2aea1f2c3a9093d06860d083e48b530e0c2d44185878206123c9c22f11351e2629d88c48e8f1e4c08587888bdb124c3a345c78c3617b212dc5c704b516de08785b684bf01b412f41c786c6071a3efc3bd1e911f0e1b892608dd70eec1de8a1e8c5f0ee474f449f8f861bac317849f0fbe2b0c51b8b3b077615a43f2c53d07c11f7e3e186eb0fbd1f8e1c183bd0f9b14f442447c38dd62ce43e186eb8c5e1bac2498acf0dd6127c1dd853b0926290c1c18569109118be3178b390f9a18bc3efc49f0ace1f7c2878b3f07c11f7e1dd8ac91df6143c56247db8ace0f823e6c3b50c5e127c3e18ac313ba0e0c1dd8e370a1e2cd23e1c3b5093e159c56389e307060eec3d4c53f10911c360928b5315ee17ac5a4462f8e1a15f431786e90f511c361da862f8dd6127c24989eb159e0e0c1dd8e370a1e2d22314c0eb2185127e37582bf9636124c59240b5857e1c32054d12521c602d405486290c5e127a3dbce4b034242f2375c7b70dd60ef43dd46eb8dd6287c3de87b680a70eec02947bf8ace290a3dcced116091ede56086eb0f6e2c64516909d1d9d1ede375853b0f3a160c3e28e4f146a1e967678b248f3b159c2b48a2e8a431e6483a86330a4240aa37bd0b7209a2a1a375c6eb0f721e7456486f71586159c2c187c7100e143c937479d8f7a1e92029c2df0c66014a375c7a50f7e14ec2b388c50f8a1e6c3ce87cf0efe1edc37547c187760b7c1e646d98db224ea3dcc7b90f4a1efe56787bd87761eee1c192a48f731ee42b383b50f4a2b1c3da850f13bd1ee629d8567118a1f143cd879d0f9e1dfc3e38729076a1e941d987b90f7642dc8de8a7e8f7746f44de47b98f4a1ede2b3853b0f6b0eec1f047a9875a19ca3d2cb2516361ea484c87a4817b031405e81ec8f3b15e48da91f10c9e1e723d2c5670afa1ba406f88c50c9e1e923d4c3b50f511eae0ab8ae48f532c942b389d922760ebc57447a58f8a1e6c8cf87468f3b03843a3479395820b8454f4789a1760bb45414121845204823c2c119172d1be601890c886bb15dc8da86a506b908e611c824b0df11dce1248db08e871d0c68147719ad6346411b8d2c8ec3093c11a8df48ea3093c1208dcc8e9f02443a4c3fd08811d1e2b390528e8737ac6eb82311c191cfe8668e9886bb0b441ae473d81ce280a392c5d5248114a62948f58812b01c404a471d8aee46d238dcc6d1bf6044c5eb410f874a043a091c5850e36048a338c9c30f0226ea25dc4bb0ce11c661a08ede8d3f062c25e46718d3e19a2119c6712516092c11947099bbe383c1188db089bf137c384823b23a11c26682822d1a351c062d08b608dff02145d6889d106e2eaa119c23317791be61198bc28def14f429d8ac88293052423646f5875e1ba232bc7910fd6195a378c93b0f3a44da347c6f10d1e28ba378c0e501ce2862377cd5b1e06343a129c6d304a51bb617382ef14a91bae8de8aba86e70dac587410f8756043a129c62504a5043e087897b0a1e0ec408783730ace1bac37686ef0f8e1ca491c89868ddf159c49d89868ddb4a844a38377127621243e383970ec616a2375c10f12d90dce4a2898112d648e4394877712ee1734739410f8a1e0dcc08783b10dd61bb429f86f08ddb0ec408789d88dd72c7c4e9851f8a7248e439487c70b0219f428f8dee86e72ba4087c3b1021e125c4f586eb0a1e125c1bb86ed0e521ddc739839706e62d22376d23916911bae08782bb892e2bda087c3b10dd60aec377850f0a7e043c37686f1a272169a376c6ed14791bbe29f810f1442169c3e387290a1e44d451142bb85760ddc95190bd13350aee4e382bb13251bae1d986ea8ddb4c0491c46eb8afa1ba433946d98f8e1ca489a46d187622722365c64f24a11b264cd883914491ab629f86a38a7227ba34dc53d0a7e276a348c53f0a722752347c0e3157d19ce854838f0c7e352a338cbd71bc608d46fd46678c7e0e3c69f46638c46196e050844c8cab3b4c32a863f87060dc431f46598afa1ba432aced32509191e2be88b28c7f0df456e463b96562bac33b8ae48c6b0dc453046318c7e18ec06944d18cee134230dc49709322ce22fac43b085a01521a3c20b068d17b64c1897e8bd70d944954027804e367a2f2c5a520e516ee06786e300f9155e7778b5a89c300fc27040cf965a01f42dd898907660ed42ab8aad13e60ebc57f80cf06ee44bc1b98729072e43922f1c3830baf45cc89a45cf8cfa1ada2e6c39706e5138e27187d88b7b125c2c242998eaa0eec142829924d116ee5ad859f165a26242db8aad13e60e0c43245b98cce052c26045b7876601f22d8c08506f206aa2d7c691191116a633e815b0649167e1da807c8aaf155c556458d861a0d9c1b9455785da))))) (q (q (q (ReplayFast.packedGroup 6 0xafe2498b4c8247048c05e82bf0dee11a41d6853b0aca16043e387290f6e2a7a054c40d081602a2234ca9d08d2275c31690b68f6f42dc4ec46f787460afa2b0c18302fe2542237c14f02ca05840d3817503c911a654e83b5164209d459742bf88de0ed4234812308de0e9c2b282bf0ac22cca234c0bd08d211ba314d2ad16b111be091853b017a1bdc29d80bd075211bc2b285810f8e1ca440386290f6d11be23787e70b111bde59685650b021f1c39486f713b118a6314904d0faa438a3dcc99120ea26722c4caa3169e16244f447b78f8e1e2640387290d96422c4e44347877e0d1a3c0d21922b51da63f48b4c8d972c0c85789f88c8f02f467341238756048a316c7290fce2c8230dc18d1ebd048e1d880bd02460e94574853b0aca16043e38729215e2762091c3a513ae2b9c09188388a43266c8268a2487eb1d9c46c43e58aca1ed21a3c36d068d07f60c181fc869b060c34c84f6832b2a0c83a8ada832741d4556418f96ba27cc2c48aac8247124c590410f878639da05ec34d024602f4087818f0b8e108c2c287cf0efe46f44b882ed1525063e0c783b5032502f605e8195069a048c51c8569077a0f8429c83e48327064c323434d8326048c58d418f87ea0d34091818f1286043c4d882ed0846125c4ee418f82460d3408783f503421484854853f0706063c3258a930c361e020c7c971031e25f2290c10f12aa283c8508a3687eb064c1a6810f024625d454d89d121422c620d0c53f0ad20ef42c088490342425a1a6c1230a4202f40918193069a03e48f886cb0c5a274429f83f50e521f1c15f85848d970d3405e80f923e2048c0c99281163618b61c185ed0efa1e5c2c08567167117b631783ca893f0ee43f2434d8246064c24f834c88d70ef4235449f9472127c290c53f13c5127e45087c50f8e1f3c72787290efe127c72487b713c5127e4e883f5a09a0ebc571434d8326048c2be92810dd23b4c1a688a114710d360c981230f9e1dfc1a687cf0efe1f147278193024615a477f87b8869b28b48de8a2883fb02141b681aa832702f40c98123032a043c59c8567074e278c4bf90a31541064e1d38123147215a44f1913b0325048e09187f50b8d048e091857d093e1fd408781fd095a15e406d8ff717f6075485480e1069a02dc3dd83b90a410d362c287c50f9e14143cd877f0dbe17b41fa41fd83fa048e1da87f5021e127c05e82b509da3fdc070834d0c9215f42568d6d1fa218b431980b102462d4a1a6c10f0af207544b285850a0a2a943e286df0ace1e6c36541fd8afa127c3fa84ad021e036c40a80e1069a2fec0fe80b1016e25143b4894083fb14ec3c4893d135e26cc0fe85a68f1302bc4b189610ed316140fec1fd18bd0d3606d864910121da41a689b88ed32a942b387890f8e1ca43b448159fee127a404c5850f8e1ca440390b720ea20244a54769a246259232bc3690ed10fd68de8a948247110c2b385850f8a1e6c1fa9251024617cc32b90ce901302c48228bfe8feb127c2bc856301791f9e3e387e88f030ee43dd472381260502386ca170f02282a290c93f016226b224fc521093e1c32290c7c7100e127c29083b507620f52364c0f301ee00aa24fc53b0ad21604290849f0ad21f147278ed1024919561748a5c893f14841da849e8ac31e6454f449f893e191a290c49f0caa1b242b087ef0a421ca43bb8a35237a28aa290c5210ace20222b0c5690a4215a42b046c98caa1b243f7870d8f7e1482364c655093e15f42b48ed30dd214841d787cf0efe1b244ec83bd1ce62722364c7cf0efe1f1c39487c51c9e14ec37b87b71c91195624f865486df0e4c1b78d4a8cab15f491b83ab0ca91a1e1ca8d4b0ce30e141f3449f874e127a314d04d216e2a422b0c7c50f8e393c3948ed10fe9127e24f85610752293a2b0c49f0a76158431492a7122917b632785ec8c534a7c4fc4561893e0ea42b0853b254e2c5a2b0c3a3253e15a429d85810f8e1ca48268b028a4314ec2c0449f874a127c3e3880720ea422c29083a31355148635d90e307461f5224fc53b0b0222d43df449993f20d364f58275136d0c7624989ea85c3023413e40e786da0d3205ec0bd158e02f424f80e70a7a0ea45a340e7893e02f4073831d093215e41e28b471d220b8224cc0bd093e0ea451d431d863a2ce21f2c50f16790c762b385810f8e201c845819387462bc2073c3c301ce18a41d48b3a81cf0f0c31488b5254e425c3e38b0902ea201c3528bdb21162bb205ec0e709262b3c1f280bd01ce127c249853b16a616244f5831d1486143c85483ad0e1902f60738499092602f40878962817b039c2498acf01ce0f9424f8493092214ec5528b5305fa15dc18e8a432032075407880bd0326057a18ed289116a4a9c0ba87c7161e201c352908b0d0d0b868fb86da8327023c0a040e787ca039c170819301622b6c29d852083270b84073819307ca1b244b442e181ce064c0878a8281cf127c1f281930ce21c8c05882e10a760c7484d80e101ce40642b047238ce2043c1d385850f8e1ca489189b68ce319c44c686c9923241d2338c10f12c915868448a4483fb1f1432781fc87ab293c83a8a148327127c1d3819283fb1e6c2f6419383260f9424f857d0aee07f480c80f103aa143c2b0850509fa1c8c90b41fd87461b220c9c8190a7615a42c187c7100e0f9424f819305fa) (q (ReplayFast.packedGroup 6 0x29320bccab102f20ba453d82db01662d442b78383077a42f43ba8e4f224e2e3a06ac0d5073a18e431e868303ce09520bcc3bd01660e0c1e387751c9e44a45ad83af0e3a1a9458083210c8d02ce0598b1515622b6431683bb06d60ed44fb8ee90eee06f432b40b3864a293456c862d15620ed41d789f707063ba43bb8729226a2d5c2878b5b0ef21bec28487750eb606bc2bd833d050a0eec4968b0102aa0a2c15f8b51035a02cc0538175030205e40e9858909a6140c07086930e9a3cd416190ed0ca2194c28586b2864b2b6431683bb24da460c56c41bd835e055418681bc86430ef41e387751c9e0f1418a8517039a072c070817507c60d6c5c7839481ab451c1ce80d50d0a197c12a43198af618e431e86b503de3da40f386c51e390a667cc8336852f11d423b8407089600aa145c729037e06e428d8298837b1d8c39481bd03720c84192851b052e0a2c18c46b58c7218f40f14657875e2c02323c3b513ed0f8e16682f707c518b616f8ab085bb0b74767415da07a1ec40ae45839eea1b7a05ac0b51ba506161b58184869312c41a441df83be07843b545598aa21b9c2cb44fb813a0422268c4b109a1127e331915a89331b7436d8f990c0a433435384fb2169124e1da829288d311a403e42c9873e0b22234c56b1d490ffe255908e85c71a3447a40e786d20b8c91d80e687eb0d940cac19520990d561aa904c87ab146438143b78c5a014e2498053076e126405e84690b3e0ffc2b286cd07aa2b7c24f8af287ab0f5418683f489330e9c23443b7876e124e1da83ff00a602f41d4863f093215942498adf138a2b8c1dc87a889271594249830d0ab20fd61dc91bd07ea1dd22acd13b13a1126624c89e08a431dd418683f4892744ec4e643b787fe02f424983b71ebe31cc290453b8d321fea290cff70af60ffc05e86470ab2103647286630f0211321dbc3ff00a602f4940810b081a15948ea87c50f8e1f243b387b30e52201c28486fb076e413456f8af30306234c34c83710f86438c0d58153069613e435a85c9047a11c603590c6881b2d0c23889e087ff10341d6840d076a195c2908053017a15f436580cf0d9a14ec37487c90f9e037c7b486fb0efe1a4c34e86f7056a079c2e384ad060a16fc71c851509860ffc71983ef0f06041c2c184231c4e1ad463f83511be11bde37b8af3086e2b2237bc56507361f941dd8ab48d9b2b8c1cd8b1c8d97148420681450c8d195e1d3840c8c5b0eb42064521881a0eb4290453b8a7647522c4c6df0fa60d7a2c1c37d07062b8a290c40d076a124e2068053017a0e9c5a08521017a014c2068b41074e124a29dc53d168d148629e90f32132157c579440d881a0ebc234c053017a278c29f846889332bbc89d8567166d103602989e3250202f4029840d168247542b28499168e1f1c403872921c60eac58d848b26322a82262c3531ebd126694080bd00a611a65a091d50f8e1ca42344493a3aa1f147278a3925222c6a245c3830d9910361d19281017a014c20691d50f8e1ca494083b708d34134578440d9686278492383a315dd0f561cd8b0c833b067439343b793ca0e6c4e2435582aa0df4900431d86ea0f1a16ece511dd10afe1ba925e84eb0164784419d8f6639820cac1552401063e16e91fa828b0f440ce80f1076e05140618211031a417a091c2e7131904463a390d881530e241ab405380a60ed40544053824614ec05e818f057e04442bd80530aca16043e387cf100e1dfc83a87c107060f3c1768807131a15ec2b1819480a714ec03e856300a62d3c56b85670f69014e02982751595044629d81110aca16043e287c71c9e201c94883d4822314ec08883e1077a28fc13a8a4a857f063c0548123078a14ec05e857d057e15ec18e85650b021f1c3e7877f06aa103432486e91506037c7b4865d0ac6078c2e384ad16f22ddc7218515154a15641ff8443120e1c3c8068e56881b10348de8a98881b0e6c8de83ad15090c7603e8aa30ace4c4426283e0857f14ec15f85650b021f143e38e4f100e4a441d6870c857f2abc50981110fc5063e1d880a981520afc091853b017a27cc2b285810f9e1dfc8de818f122a14ec2b285810f8e1f3c3bf89b70f820c744e0872908460b6c17482ed13521fcc1f2c2171069063e4f9853b0aca16043e28e4f25221fba054c2bf015202f40c787d70f8e1ca429d904d216e0ebc547418f955a42dc39487c70ed102a615f849902460afc05e83e5031e14ec2b285810f8e1ca4426815101521ca485b849323822a9a054c53b0aca16043e38729100e1f143cd857b216e15941e2857d0dd22acc4518aa50dba23fc33684430c9e02a424543e5857e048c29d80bd07ca15942c087c50f8e393c394880725221ee485b8a1487cb1624206811109261e643f18a12857f0ecc09180bd057e14ec2b285810f8e0f9439483ab0d950f961e2857d0dd20afc29d85650b021f1472792910f8e1ca423480df0c9e0eac29d85650b021f1c40386c311fe1ca43e2879b0f12470472581bf209a1fac0a88451119e0f9424544698a760eac2904437877639ca1f2c66d01510d5629d83e4857f01f41e2857d08d21ba47b48693057e0bcc07c81d305a605d410483550cae2c4a15fc2bf0a7610dc2b387bd159510de2c187c707c2201c1dd8ad7075610da234c9f303422922206ca4b034227d2205c3a900f9) (ReplayFast.packedGroup 6 0x1b16707877317a11af63178e368c2b478c3b092731c1d171e45d895e88732d240ab89ea84d334b41218d6a84cf0c4c1858229006e343c1348267066a2ea407ec6bd1a95005e34d8313021e15f47fb80f9002e171c8b340178626043c34d80171fee03f407c8229087213b422780df0246197432f82d1075a0eac6738d691a4a0fe42618f171ab61e0c01b83f11a1e00e48be8c0682cf185430b80d2802f1a6c21c84ed0626043c1d180df1ed219747fb80f901f63d7c673801703c606341a98166802f0e4c93e8b671a962ea400b86bd834a326a34dc57d07461bd21b9c373131a261c836894888730e8c21c460d85a218348bb464787f23b5423a8e9b0892168432245a780f6048a21cc43906264c440874439819e15f41d785a687fb10e4216843b1afe356c5d48ed91eba433a087c3a3021d0cfe4cd914312ad043e1d5833f0222014c1d783ad021e14f42ab869b0ca60f0c8c69290821f043c1fe91d50f9e1dfc7668a348af33dbc89b433f87460cfa2abc53d0a7e267226bc13d20a2050219fc111067e0eb42ab84d7078615a42bc853f0c8e31f416f80eb07562a922bcc7e513f1135e0888b330a7a135a2abc33f02220eb42ab81a113d63b3c72787750f820ecc4db4557867e04441d689d90a7e135e1e184d6867f014c52480530afa0cfc3748a35149e3b4c51591bd0efa1e5c3df88aa867f014c08883ad07660ff451a850f067e291a26bd0c301d62c921feca3505be285219fc5e31335044655c83a300a60eb45608a1f03422702029c05302222ae20e8c6730a6902f62bd91dd041a3fdc25384b307fa11040a085d505fe440a029c11100a602f41d48557074e04444e481d10a7e2c0c57f91d509ae1f1c25386b283a304442ab80bd074e0ea44e48f5f02ea3fdc07890a903da14fc57b8b0315c2159c1b885811e9615e43e3814f0aaa12d42038807233213aa0b0c145067e05840e891cd02711ad6566915a8aaf155c0888651876216dc1d986510f8e201c3948b03076e272472f912521c61f440a780a50c4e19ac24285788ca347543eb853d1395155e088896d0ca204442ab4651874e02f608880bd15d1135e4e484d71605155e57b89c90e2e2a3a1d0c57d0ca215942ab4123860a0d0c8ad4111817a04441d583a302460ebc1db8f5f1fee15f437480df074218b4342c1870965048e1d683af02450e862bd80df1ed21a141d0412393b2048c59946b38aaa1ca44038e5f224a1f44871814f014a19ac31384770ce714cc3394123964a048c594434d869a2452088c3a3022119ce2aa83f909d519467ec90a30b790dce24b85bd169241b45a941118afa0eac08883af241502f61b98ab906e6014c339857b06e602f41e2857d13920ed465082c70aba3d7c3748651028e037c7b486051f32473c3304651878a15f437486508ce70dcc3598af686030dac1804651878a19ca2bccaf702462bea26bcaff25762bea1b9c373076e0eb44e083af0af20f142be86e909ae19443e38729100e392c35a904915a1135e06f8f690c0a15ec29f8555219a3dd43288623216a1f1c39481bf014a135c23c46b582ae2b4a2bcc3af084215e41e2857d0dd2037c34286b520da2b4235acad3157a0ee472646518a7e16043eb856715950dce05e83b7075e0dcc35a83ad07560eec34186510fca15944f946b5878a15f42d3c6e907e50dce1db83af078a15f4374853f07760dcc76984c907c10dce1e2857d0dd23da406f86051f3a0f142be86e901be15ec1dd86850b4e1acc1b98da71691169e1dd85a70ace39345a546b38776159c29f83e08d0b3aac224873e8ca327d42b28651058e27e2341c2df136d13262b284c88ca70b7c55944b3894e03d41ef820d0965169e36c8b58884347c438e84210d4a06441af8389189d048e2b386f0817b02f455c8123017a259a091c0bd07560f140888423092e2b3a05ec0bd12da048c05e85a7076a27222d3c65322aa16dc3be87970fad0c0634c9034824702f4091896f0a7a0eec3ed896a82470b9c09187cf0efe3b32091c0bd05ce0eec1e281230a7a475418080ce8247048c57c43018b4e2be4180850f15e9195e29e853f139502f61d780bc8b7b125c4f5445f8ace27aa091c497084502f61d6845f077602f42db856525420f8205ed0bb02464a841dd83cd0efa1e5c18083c5254247540678579017a3fdc8b780a11d5626042b388aa82474a841dd89850ace048c762445f875a0b9c1dd86570afa0f343be87970d06117c2b285bd0fca27b2341c0bd0af23fdc8b780a11d5649e42d389ed061e279a32bc53f05ce0eec1e687770ef21ca428481bf1ebe05d421183832325194e29f872f22aa1df43cb85a71511194693c8ec48c8f14fc762463d877a21ba18ac54b062918e633c86b10fee1fe43d988071705073e1e181ce86470c343bb86390ec60c8a31cc6b90eea1ddc3b5880724390a6e35e829a8c5b3dd42d08e788b130cfc80c448d891a1dda28dc1311fed142e0398eb32221140e03d819688d7004487843e3811e022401543d5828e3bc2059c3b301650e760948ff6864b403c08d4321877638da161c20d052d09560aa81a704aa0652059c0b307522cc2145ccb519621aa4659425587aa1c7a0c0c4a708e905e60be8371257d02ce0598179162a09540c041bd87720f1c0de877684ab2d442b7846a82f302cc0bc8181a622))) (q (q (ReplayFast.packedGroup 6 0x44ec4ec41bf876a0362075c9d90a3e2ca206cc0d9014615f423d86932336036429e908b101e1e5c2c08567087a290a06cc0d906fa0c4c051865881b303641db80a3037e0994067834116b22d4c1db81bf01b20994075857d0146466c067857b06fa1ba406f865d0cbe0794128858483cb1a4c2b283b70aba1f143e487b30a121bec23786b1076219ac339853503d612bc25c840509ee05d40f280d1124e47f48ff85f484cb15f4163851481d703ac5a98adb07761eec128c497131906fe0758a4f0abe2d72075c0a3166503661cd853d248e422c407879708be1602051c3a9002a028c1db83a701d6036498881bf144a2c0c2b48491139222d477d87c70d662bea0dfc0eb002a0e9c32b8251002a028c1db83a701b24c4451289c90ad222d40e482650afe1f1c0a78afb0cd61ca440381bf0d860294313848484a30944075c0a301b20e9c98880eb07f1028e1d283a706e6028c1fec01515ee27248508a8e86e70ea41d38373090e0e6a1b9c3a9074e0fc44c640eba48e12f206cc3a9021e03640298111074e195c51283c301d5036626880d91fee3d7c1fe83f906e60edc1d389f308f60e940c4869322b618b425944d187fa0fe41d384bd887a266a1fed24707f30e9c1cdc9f90d8e2d4a1b9c39b074e0ff206cc0d900a60fe41d38373090f491c845880f0b7a31da1b9c3a707f2121c2db8372890f03641d3805307fb26d44fc43f9931a036402983a707e1036606c8111021e2c0c29e896d144e289206cc3f907fa422c4078797116a036452143fd887a255a1fccadb149e26341e1909f16a50fc6923894886c70d8c90f437393f22acc5a9871715b50dbe037819683873d045dd81c2869b198c29a426b86fa095205ec0550f55018e2d08fae80ab05540ad89d4805f014c4da856509da0edc4e0802f13f201544ec8f5f0b4e3fdc0788f5f00c624540c380bd031901561ba83bb0f9900be02989b51382159427683b7075227641ba83bb1ce621243ba87790efa146435687b30a121e5c2c2834d09220f4409183f907a20ea47fb8f5f01e205d40c3818d034e083425983e3029e00bc320874900aa09ac18140bd87c602f21b3c93309810a5e07c81d306320f440c384a7052d058665080cb02c10d062b2893b0a7219f47df926a805f0504017808f0a6209fa075d0c301d62bda14bc555052d0b0e2aa82c2867f0df42e74335877a0f1a15dc54309a10a0e306908684cf15148f4410f8626043a128c015160508e609f8257028107f633e8b58839315a43668580831718cc599416385da252208cc7a51581044e32a8a8e81fb147c51e40ed8c163eba05fc2bb12d902a61fb8aaa814700544b6406386ce14ea02cc565090d00de34189c0802f016c01b401587560edc00b869b002a129c6ba810b0626043c15a8059026604b421f8429180e311c6bf87151ad1016634d8017002a129c6ba844f0626043c5d4806309860ebc1fc850f1ab600d41f887831dca016407b812905960b3c3238d251b1644546b44059975200d422783f10f063b94253810b188e04e402c80c701da028c6bf8fa5084e22546b482cd1f36362a031c69b002a0c4c087801719ce0bdc17c8ed300c5028e17b8251047a09246a58d251fca343a031cce717520e4c42580be802f1a6c1d18d39002a129c6ba844f002e024c21f8429086a35fc6b48d5b0bde16d46878c1d024e311c2408a73164a0ba455240178626043c00a805b006e006c34d84a71aea042c00b8ba9027e018c051821701520e240c58f2901f9028e00b857d014614540cc8fec814708a45d48d390626043c27680bf014610cc2138d5b1ad200d486a8da11b160b4469240bf99ba141427f86da814735fc0ba84bd01460cac14140a3865e0ce46a586af1b1d018e189810f002a129c09f80e10d362ea402d8037074634e400b857d00c63b4c28a855507f212e40b18c9b09d60cb40d28d4a80c70e4c1b78d4b0496231c63e90c30782298202dc0f3089602fc0514037894e0f8c09f814101ee0832017c4a71da9005634d801507f2356c261844f0a1e00bc1d18266805f0c4c08783af0986005c0178229006e343c0fd805b042e0e2401482d480b701f40cc8cdd007b060c0bf8a2a805f0c4c08783a31a720ebc03e83ad0986005c15a8953007a018c02d887112a6370c1a78f8d1752349400182350bf201740178a6f1352163c076405b874634e400b8d4b0226311c77c915f23f23c6c0cb8ba9180e3374125805b023203b2031c07d033233740e4817f0aca155c2c087c90a121f1c3948a4f14560cfc0fe894e807b02644384015889e005c189810f056a1a6c11c8ce71f0615dc87b82cd0cba1b6c6238d25002a018c2df83fb1ab613b428085051ad2337478885fb0f1e1e5474487531fea3b9c10a8d0f007a0d041948335196d08e6189810f0d36339c7c183af0aee3b4c32e865f0db600541d183fb1ab6339c276844f002e14042828d6919ba08e430b81fb075a35fc68783730bde00fc1fe8d74847334e41c98d4b0226311c93f917723f2349411c87188393159442885c70b021f1472786dd141205fc2b4873314c603940e441138226092c1268ba9087e35fa089c5c712b635d40898e648dbb2564768894c8db31c2443088990e111b3691987c68d973a847d7452b8a564192128c24704a2343c5d4813318391b16362875117c1) (ReplayFast.packedGroup 6 0x2c44b641f58d263a4a0c6d06d021a2bea0b4c10f02d2130c0c686bb03ea27240b681570d1a19dc66341f5825e289485484c3031a1aec1d3868d0c7e0e3c33b8e2c831b04bc512810f0dca2ba40c68afb2152244c570418d8a1a043a097c18d025e063457481f503ee462c57f41f79392043c2868afb02da49c20c6c18d074a07dc4b6810f095615cc1d48fa312162c0c2a686490faa0b8c57d4015802a2872059c01501650f8600a8d168793005442343b7802a4b421d0c01524450e6e00a922a873300547b3433f802a3a3a178c01509390ab600a84a2855700542504291802a2d6a13dc015093509de00a8b5084db00545a2420f802a2d5a0fbc01516020ea458186e503ee0e9454741f795ee00540fa89c90a964254396876f160215cc22e8af10a9e12942cb41f5876a0e9c5748b03077a0e0c6d381f515f5063600a86e5160104be0c68ae9025e00543708b00831b00545748b0103ee063457d41f7802a2c043708b0320da2722097c3bd16060ec454781f515f6369c824917b06c20dac40282db05be19545708e4f157204bc23341f5802a2c040c6d18b0a1a2bfa0b4c50d15f504be2b78af6821b00542898b0081f30e541f383811911028e03d806f088101562ca84408053085c17880a3021a0aac178810d01f20a4483c80a3042e01540fa83a5055a07dc014826d025e0d7c34e81e6825f063409780730d96065c77c84ab0dd205a20c6c0fb031905a603981971df2042c6bf8c9b175234e46c386f91ad104be34f86c90a2212b2086d079042e0bc402a810c81f341e410b82f100aa03e4086c72506460acc137802881f30a4483c82f100aa085c0fa80a301f20ec41d283ab056a05a477c812f09560cfc37482ad1afe2ea46928d870b824bb207cc0f901f60a3425640a3a0f20154178821703ea0a4405180fb0c35028e02a907905e20ec41d283ab042e08a415a833d04f6028c13b826d01260acc7c785df073204345fd8d031a5a346480885f10e96083a086c39b085204321cdc94912ae26344b6897f12f6152434043999a0a34bc6b58bfd1f963542051c21720f20bc402a83a507560a4419f81f70282028a05ec0bd0881028e32e81e71df2078c1af8073032e22cc28680a283eb07d4048833e84f7085c02a907905e209ec392802884f7085c178907904f607dc014433f87360aca155c43b04f909e607d828c821b043408e8bfd17ee2fc45fc84e117dd04366958d111a5233ec2708d2e817b144c80740a38d1a0bd202ac3b1052241e433182f1042e08a414483ab05560e8413e805501ee043430b865d03ce078c25f868d0866130c26c86d70ddd0156144829120f20e941d582b105560bc410b83a104fa09e402a83610c22029405e80a3072e0cfc9238af0872f0fc44b6433fa0f2193c14880e10862491c57d850f08d22bda051c2290512028c396872b0e521dbc37d877707960e5c5a38b03131a152419f876516a6110c24a8f0308b502f64fc89c90cf2278c2a3902f0d8101564ec80551e3e012402683a10cc6085c30b833d0ae619740f381e3017a153481f40bd817a18ec3468399194633045c48c9f198a172c2fc8daa874302740938a3281474914051439b9f1e175413e439982da18ec3468cb886e703c42d38299030e063426083e309661d2429a85d50bfe18643108166868315d479590b104490c8e2ea8f8e86333eec89a43179a4e1e145fa42c7802a29ea161c01513ed0a5e03b83428527153c47c42658952273a128c71b022e047c5c041eb83d629dc33c8a5a83d719dc33e8a5e83cb35c45d2811f1a6906fe0df80be8393005418b41bf802a0a4a089c3b9022506862a3868082c700545584161802a2d7a089c3c920d2147419140b185da18cc058839920e90156374805482230054526410f802a2c0207ec5e50981020e29a907f01061302075c0150925036600a8b14817f00544c54059802a2b6202ac015062e25e2029c015166100be2c48160802b005401780bf00a601549888a2480ab00bc57b856700aa01643f18b02817f0154017896d01b22a3c17680bf084503660178650814725bc57991231395016602a8053005e01641d98af70706159c1da89c90a7e06843d4848b144a18bc16d83e50225016601783b507660ff44b64055805e028c5744053805e043c0298a2500b20154087802f02222a3c1c182dd15ed016602a81a1021e00bc3684055805e028c0878ae8805f036407583b5005e143c4f984c9227500be06c805501d603f402c8377076e0ed44da802f037e12440b1862f122a14842f6416381f2058c0e941bf876a00bc07c81d3076e1eec31783d1030e083414b416387a20c640c382c280b303ac06c83b50146276489d850f00b103f6075805501b2028c0df80fd03920ecc0f284ed136a26dc0b183a1084507967af817506fa4a840ca894881fb028c0df80eb01fa072628780ce81fb028c4da89d881d703641da80eb01fa27bc89d8567169103f61da837d0a3e056c33e845f03d503ae1da80a301d5015602a81bf03ca03f44cd87bf227503f62af81a10a1e27ca02ac1bf00aa0724128856701fa265a128c37d227626640ad867d03d507262b483bd03421a8c1f04055837e028c348805504a2147c0e48a3084a3028c0df89d883d714e449d88490f8e0e5c93341e5814606fc0f289950f3a44ea0f2c0a30ad2)) (q (ReplayFast.packedGroup 6 0x3d7c06682fb0aea10d409c80f51dfa10cc14f83b105e60bf4085915b0c4a094c20b822703c6366c75683ab0ce2119c52e81550635119e6588b87195e3f7464e4407851a101c21d445f989e3f8409c40f982da03e222eccd71742067c649445999b2067c64a442d94ce268c2f18a7088432684535840da0da2cca190c40d084227f41908a04884318f453c440d934e18f44c7432585420a8c19243f99c2e388422a8c1487eb168474d43e581ce2d521cbca7d22f629d21a5c52d1fd10cfe08d80da863727640d589f284db1434594426b93de19dc4fc40db867e036c08641958636398206dc0db163609b4135922d02ea0e9c4f183a9168e152c0ca83f51615065606d8b1b04da09ac9168175074e278c749869308f62d041be819484d709b406d8b1b074e278c749869307522d1c51c833f021a48fc3938767119a2c2c23d8b410ada05fc135433f81b60e8c58d42bd875a043206dc0db13c60ed45a3833f16820af405f88fd0706462c51c83b11ebe2a840ba8b3905da0eb42b583cf021a18e43bb87790cf21a5434b88070a121bec35b86bf0b621704309862b09c50cfe136850d06962c2c1c18b3d1da60cfc1528da7021a0ef42108a3886972cf406d89e312260d2a06dc397168e036c136833f1da62c2c2868b3d0b1a0f421cbc0db04da41b42868b3c81b70e5c06d43d1875e04321cbc383057a02fc19f854b0c960e4455040db9682462c51c8383057a02fc7b4869301b6065408683af168e152c32583ab1541036e8c58a3901be09b42b9817503b2036c1d98b470723491c1b5c3ab0219036e0da82bd017e0f1455080db151a02b442b42bd84da0af42898b3c857b130c15e851104d90d2e1da8b46857b039c5a041ab82160842073d18b006f0dac15e8037148e266c89a815706921cac08687af075e0aec5274037857a042c81d803713de2b441c183bb07fe3d7c5a48b5902ea15ac73a88e11e9639bc1e5810d0cea054c3ba87790ece1ecc28481ab07222c4434c834b01ce1ffc23884f887230eac956854f087500de085803707223aba1b5c2bd058602cc10781610603412433b880b0f5e099a15ec10b04ab06d4108c0370422462c0884211806e08441da83ad021a144c12a4295a16a113212ac255148e22a45274255870605fc21683e516b108468c5899a815304340ad89ee806f02fc10883ff042200dc27680a916b227e40a2829481530e0c108903b006e0af412a85530762051421d8ad101522cf215ec211006e13b412a82959ebe2d9c12c8ff701e215d42a98ca10819095628989ee842300dc27683c50586083c05981f70dd20eb40a28161021a24541c78679057900de1e28037016607dc374829502c100de81d825507fe00dc1d6810d06ea084201bc9c107760e0c4fc85430cee22a4834810d075600da108d22d030e130c276857520760a642608f2b07be0f442a983b1076a0eb4108843b0a6a043434688130c92198c33e805122b60d4c4548d83182e386422c8b4684ab13b448a83010aea40ec2618ff71ebe0d8c0788b6713f22b6c11283b1075a194c409810d0d1a0e740ad867d195907d60598160817f02fc4c683b512920ebc08681f5072e0d244c341f5817e26340fa83a912f507d60fa8957131242a44b980bf131a0ee4234839708f1065612a851703290af634c8e2f0cca38b214ad1a1206902fe14a897b017e25cc1b583b9072e119a05fc0bf057a19dc2898986857b07d44ab90a913120af44a483ad021a22a44c383978a2602fa15ec29512f60e0c0da87d120fa0e5c47088110d260eec3bf8967079e1d141d592c4852b02fc37283a3021a19e41be83a7129205542a5829520c225ca14ac3a3021a19e40fa8957074e25240aa80bf245a1aec749835307b219bc1d2896509960fe44bf41f588be0af44c681f5131205fc14a897b06ea0f9214ac1f5131205fc2b6845f017e0e9c74989490d2609aa0fac45d12f607d41d3894883eb11f44b9817d078211744bd82bd131a117c05f854b03ea0a5223ec0bf08ba25ec23dc6e51da5117605f82bd131a117c152845c88df05f41f2c67907c90af622f846f075225ec1ba83bd08f60af44c4447b875225ec1de80bf076a252428684799c9a261a237c15508d30ed44a443e5a17a1f7c1f2877688cf369c4c3445f821a117c1d1897a88bf04341d7898d077a02fc1c1918b1b4e262422ec50d130d116e0788ff688870e8c81b443d88fa13d221dcf2b0aea0754854903b09520dca1b1c5510dc212620e3c17d06c6071c3ba85231e5910b61ba815b04e1108e3ac829c87fb32245cb922f24690fe68c28ec10c5a153c2b991971f4610b423c43f18b42484a1f3ca830c662b1a1f2c51720b10b8e6a18ba1034a324a0fbc38300a5063618480b30dd105a602c8ecf04ed04be120822f1a66347c7c4812f188217542ec8d811aaa109c22991f31ac61e1c2409100825f08a47c0410d81622c0c08683a915d1043e0da924e821b04344b6810f025e28940588b0307060f1437083b31ebe3fdc06f8f69151e2a349419226821b043c0978a2501622c0c0868af10dc23bf2086c12f144a043c81d8ab9077602c45818383076a0ecc4e4913d151d02c60b48aff021e04bc5128575031a27241d38ae90706043457d8543060219dc8248ae110161ebc7af91dd0762398c0c38a8f029e204c10880c115e2) (ReplayFast.packedGroup 6 0x1004644804f009234ec67e8bf5015a3c0a0b0c2c3073604340aa810b029a08a41bc808507f905360a68053016302c40b480be8163072437180b0829b0d840a680bf02c204441de90bd0eea393c0dc416182c23d7a0dcd16104ed05860a680bf03920f14374839b021a05d40b082c302aa0afc3908729037202b41d9816282c30f14075414d82c2044405983c50dd2462c0a641619ebe02cc1e28353233504c605880530dd207dc6a5813102224c3c0a6ced3052104c62628f688163058409883a3016104c60b09247026104d6046901e81e712a42728474804f0be481d8023004e110c10c813501e6153c254890b0ae20d2c297819908e6053410640f3826a008c17c84430452009c1d183d9074a0e9c1d4903b056a042c04984ab0a2204fc0a081990a2603cc365868d01ba1104016804b04c61924033845d0faa3d0c04f80870e0a041c8128d21190a0c7c67c413585f2008c2218219004e0e941d3903b012612ac288813f02820664079804d005603740a6852f1215027e668819f1919009e17c802308860be41d383a302da15341ec88550ae63e8c48580270cc60b4c16b8261013e04da013c4db02d9008e09782f902d20ea481d802707460e9c37286a5074a15cc09a83d912160d441a986490046282408c81e319ee05fc4d34023874a1b940118dc1087e1b620f1c64902aa361c6928d39193604641158bbb1a1d063633c81fc82d307d41d183a702d20b0a09ac38b255d009e74980b3026a0582011c615171a009c8f5822b004504d609a8171874605a692380b0826b3a4c098404583fe3d04022814082630e9c161412f87460432096c2f5097e065a08cc0db14a218cc53e40f5a5f2341475c8cfc817311547648fdf055902a608681550151025e2a48354804f009c6ef405d87760a142468ee8802b129c391400b8c4611da004c1e306b10016005800505f60bcc17e829f00120b1a005c00505f60bcc17e82db00a6002c1bf82c6801700541e387751c9e05a40884009820a0e7428d818d01be3e4422f8ef301dd001617d85130262423c00282fd05e60ec416d80090a26423c1c2800b166628d408c8b290af22762005c00b133627ac10f89c080171bac1e387750eee393c3949135148e2b447678b48801314441908420800b146c17982fb01ea00143278f5f22b63fdc07880df0aea144c00491030a221644566837308d100260828f5f22b6105c22040058ae603d417d82f302160024002800b026a025c6bc82532206176c6848ff5025e1e1c5d1805d0eda04b449282f0812f124484782fb05e60bf4144810b1f223bcc11e8f8f1aee114c13a845f17fa00e496987870e2602e404b8397187904d66aa8d5102673e44779405d9af22e8c2158d628017002407a805d0016355202ec2fd05f60ec41798491211e144c21080f51f223bcc1ea400b80120bec002810b1af2002c21f8ba28017094c14482931a120a8c2ed8d811f02172c6288d1e800b002424880f505f60bcc144810b0c2205c42e2823b000a2e8c1f4851308823f6c68f805d18a23c2422783251a1100160858133026a3004002800b1b310fa60858ba3025e0a7c684423d85f6033422f80f505f60bf47d082a3047908ee3088491211e03d41d882fb05fa144c11d842107ab0f547fb83b105f60bcc16d851106430e0c19043d5825a110430385111f5d08ee24882f31f22184484780f504ea0fa411d4397825a04ac8ab427585f60bf409982a102563d1a11dc4910c220bec17e845f047608f609584de8477124407a82a31f42036a0b8c0090922423c07a82fb05e60bf46aa8f911f32144c3448d57047a2e64099812d1fc22fdc1f48c371a2a05c411d812b1a7505c62e180f507620bec17e82db0512042c0b88cff05463e84216423d8922144c308908f01ea0ec417d82f305fa0b6c03f823d0882108430385111f5e3fdc3758396801303d400484ab1a9d08f6124829f19fd002607a82fb05e60f547c884ab211e00247798d6a80130bcc7c882fb0512042c13a8bfb08be00e468c83e91db21e1c3c587130e1602e40048097187604b45ce823d010d0fa62278f8f023509d6144810b02660a840948b9d1a0630ec124827487ab12ac6b742939d0204be09782491af1094e22984551b020aa4600422389520a4a09ac12d026604d40858d6f18023104111803908aa025c66c80b900c21c44389859d09d1088e0858133025a01bc6008c410072115404b80b90e221c4c77287871d9235e42158eb71a3e3f546b140f587620bec17e80f50a2610d41d5816d072a088a113c3830c69088e33883e882730e0c1c28a6e81f3078c1af40f587620bec21a813101ea0bcc17e85130a2210cc04c80f9019a142c09c40f9a01e10241d585a101f20e548ca8d9a8263165417d82fd07561a1a07ac0f502623caa07ac0f505f60bf409540f59fee0bf41d8812d01ea116c129829f05f60bcc08585131ebe0f542ba840708d2440c1d58511083619c45b382991e16088c29a85912042089c6cd8381196d088e22685ab0446366c1c0846688d315d42d285a31e1611342c9915c880f0a3420481ed05173e4435a425387f6033417d8435027203c42a782fd04a6101c1c9425387623d7c1ea908f019a0bec21a8efd08660a7c17982fd04a63e64369845f1b360a2a1eac4e507a90a2e1d586710d160a2c289838084a7)))) (q (q (q (ReplayFast.packedGroup 6 0x1840db83cb0eee1dd40d786b91cde23840ef85c90cda001c26a800d0fc206cc188876b0e1e187414784510c6d044e33c811283b3112c26b41238b4e106409141c78952142c09f418d8852109c6cd411f88fe12046384117823e0afa071c5f308fe0a6a029c2eb01c60bbc1d889d901c60bbc08b906d01c60bbc02980e305de063417583b10a2627542a583ab205a0bfa0c6c2eb01c60bbc08bc3b31665038e07182eb076629f207dc16d038d038e17583b1072226a206bc04f058e0b6c06b80e30aea0762071c39301ae0c0c0df8c3481af0e4c06b83ab05d5035e17580d70762038c0c6804e81af0c14071804f05d60b1c1d880fb0aea129416d81d501ae14445b340d7821647e406b831681c7013c18382eb01c60ecc08582db23920bf48f6825f235e0a0c93183ab05660e345b187fd06120b9c2878305071a1a3408b8e248613038c16d810b05fa48bc2b991cd03a9038e08583071f8e3fdc0718393037e0c246364307837e0e4c1834309837e0e4c08b811f037e2e5a08bc1170612124416d92568613097c61a43079a7e047c5cb41d9a4220762182c11105de09da088c11114c20d9452c411186f204420c6c4a5060a0bbc5928a3513b22c1c0c680da860b0c1406d8a651352282453983b923650c1653489a1140229840c68a6686070c0c59280e514690c0e1778a7301ca2822071c0e305de1a3a163c10b0dda0b1a175c30305de0bac54f430394a20bb453742ff95ca0bbc52d42f9894a013a14dc29b1e250bc6288804e85570194240813308210a6e78082aa84d7165402741bb809e14447dc418f88fe07220bcc10b079104ce78082f0820735145d181a319b102c6002813301620ea455940b18266064402780b105fe040a099c19101b602c417f804f05b61aec0bc82850c6641d44068757210a0e9c83d81330a9a09aa0bcc04f000a0bfc5288e93074e41ec34989b70a9a2aac33b907d06f604ba081c0db07520e9c83d8a7d13f214dc2a680b702f206ec39687570206063a0bcc3a916b20e9c0ab89f88267151c31982851e720a6c05b83a71352040e0f4812e8163013c372804f05f20e9c058850d1da60fcc50f89c115a205e455d40b185f20c1c0028303009e02c41f386bb0c923b0474982ff0956295450f8f2b060a04146278133017a040a183c04f05f23a4c34983a715aa270483d856d02fe15340ce8ad086070be41d48ada85fb48148e440df8af6037a17dc15705750bd60ab842285e70dfc18c4291a35240e47a340df9ebe037c7b48ff705220d32173c50d03d50b5e2b9804e858f29bc161c23d017d07466f48e05045637120b2cea103a103ae1d380ea822b05941a0403b822a00ea15fc035076d09e613c8f2a85270e9c59942918a0e16e20dec369037909de1ba836914ad09d64f98e5f16b9098e235821902d5098618180050611095620580ce81c7038c39e89fc81c7038c0728a528493092466a42538a9e013a128c2511a4d08f617782e5158104de0378f2b032d028647d844d014204da11dc4591745089e050813c843f183c30184408433008400d8108816702cc37383d8812f036c18d80970219083e51a817f165907fe1f28b2883fb29e40738a6e83ef115c70a41f59a7a30d469f83991a4d078e2a8804e83a33ee47d782d2839309ec1f087a30002444a0e3c68d070207ac65941bf870a089a03dc07b068506e61fc8c1108a6304a0cec19d22690646058804e831b0f048d941858dca013a0b4c3830631058e847804e829b1434027414587620c2a088c36d15b903666178cf119ea0e6467940b586e240d2058c54f09523e8a02cc18d0219013e05880b500b2051405f9311028a02fc0fa814d00a6013c06c836508de04420a2c053029a013c06c8365030a058c17681bd01d60b0a05ac0b500a605a417380bf03ea013c06c83b9029a39d40a24169816a013c06c8053077205340c880bf02d207d20c8c0b5030b48dc0e4416987620c5416140b580a6013c06c814d02c60d9477487750eb61ddc029804f01b205340b182df038e04442bd83b906ca0c3418980b522923cd205ac2b50f96193c06f838f0dd202cc1838b750169053608683a3021a0e6c05f80b3009e03640298369236e04340a68291073602fc0fa8053009e03641b483b901660eb4161854b02d21ba448991bd1cde238494a820f0eee189c33580a5096a1ca41ed8e5f0742053c2aa91fd080a10920b4c04f07250536086839b00a60954086839b017e02cc0fa8053009e03640c184ed06d20ee416192bf041e06143748e6f11c204447a5866b225a15ec7b4814f0756181435383a1096e15540e8414587620b0a098c1e705a9013e0b4810d009e04440588053026202fc13b91ad1c9e1dd449a404f8162064402c8169021a014c1dd804f03ea0a9473a820f028a0b0a027c19100b205a40868053086e1de437d850906ea0534027820f20aa056c34991a5034d013e05f81bf0a1e0ed40274191829a06442bd81b90ac602fa0c8c19106ba47c20dcc1b901d6013a0dcc023074e02fc854804e816b2dcc05a4169873602fc098c0b30261013e14882c3029a0e6c0868155009e05840b481b902fe3d7c08841b9829a33320b4c39b0b5d05861be810c809f0e6c0868291029a013c088809902fe0df4666404f82c20b0c1cd810d029a3d7c1be8175073604340aa92bf041e) (ReplayFast.packedGroup 6 0x27642a98ca1052a399a088c04f26221f2c2ba8b070c9e0544599850d06e23fdc0788f5f02be03840ba931115820efc0028b290bd604341d689d9208e10c440286110eb61d9c0888a6f03f20b820a8c363009d05165838b2d164a15ac7af81750d320804594819505f504ce23a833e824b4084027411b9f72110200ec01d19f6046c419401d912e092c00e411b845a09145db4119800a129c0a080cd1ed904563fe924913f5044610582c9068d04165d982351b3903ce23f84811c02313c63140c99baa08bc5e34047800a011c06440eb82663c4a06ac0050952032c32684d681a30bac05f40c9809a050205dc077088101be02780bb005e01bc2ba855d074e3cac1da83ad23ba075406a80d1018203cc217925d0312399c23180c9071a059422081bf2486144c074c0591a8d035605d84a5075a02ec7f1857503aa051c07483b51e5600bc03783b10aba0e9c28880d4805f001425480cb005e32840a0864d0086089205dc3ad017503261d38144817702ec064810b00de0e9c02983b1076a046a064c0eb017702fc082807f022a0e9c06480c31e82013c217838d018610bc98882910176154c2ba80c9076a07040f688e511f604641714105822a049402780c91e82030c98883a7085e04141c68b97052209dc08841258762013c03783b50c923f445d04115824a0ec408a83b5074e19247e883950ce2350a092c04f0762045403783b5074e014c08dc30b0c922e546988085023104560278005102615d40eb80f1044a010c25581408227046c5a4908316a5041612f8f2a81e7154c2ba80d101821184217818911c903a675a84dd0229035623a847308921b548c2844106161b2a037d22d00de364c8ec8812816f3d6c78940b18956013a055c0050281029e0198241010d025e42a804e80bb02a402c8cc0802b04142104007800e0af41d38b2d14920ef41da8b5d07622ab402e82e914f200540d080da802b0014065801480bb0ddc1d88aad1cb63064313863316aa03cc06d4007874e0ed41d89311075a2cb4556816116ba2b5408682df00ba044c1fb8627024a06cc06d4005839e02ac1c18005016e025c17880b1009e0b6c4f98a49077a44fc06d80070dc20ebc0868b4d037a0b7458980d515a9001e0e780b101560e0c16d809705e202dc52483350eee1ca43ba8e4f13e600141de84c316ba09d473a912502a2054c0538b4d0ade072c76880070399001600282f1012e2ab2058c1cf07060b6c0e783cf0eee201c1da804f01560eb41788097016e00145ae8a49021a064c1de8e5b035e036a055c09705e202c4596820902d20eb4086818b03720ef402781690aa602c400282db0216056c1ba831d0eee1de43aa87630f5a14240d381ad02f602ac0e18395095634fc67e803303d2021c38382b70b523a24367839f23e60a72055c2f7045206e40ad837505b60ef418e87790a12069c0bd8177035a1ddc3d687630ef6062c1788097021619f415b85a9064e00d42e9839f03c2021c3838e8909a63b9c22280ab0de603a456a418b83720ef40b482f1012e00145458375076a369c5574169831605a41788097016e0b6c0d582f704e6291c503837f0bad09ce0d582f7031605a4178809705b60ef453c82f316a906ae0b480b705e2025c26383830355062e04b82f113e505a604b82f10162275c04b82f101622c9c89a873110221cac37d804f0316412459986e120421a4c1d781690d610966241847f187108261788097016e29220e7c2f1012e02c459641b985e2025c5aa41ab85e2025c05882db16aa0c6418d418b870a0e0c04b80b1165a0dc41c180b1160e062c17b838306c21a9438e835906b608240d580b1000a2a7a0d5c175070602c432780b705b628d456083c3050a0b143af873b039d062e1c18361012e02c413081bf14da1a948dc871c812f062c16d81b9009e144c0d580b109da0c6c04b80b109da09ca04bc18b02fe06ac276804f0dc215cc058890b075e025a0c5c18b0356096405884ed0635096616d83830c7a02dc2f18a470403144c02741ab876a0af416d81ab0372013c0588b33115207de2898b28839f073c59241b9870618f20d5c1b50356062a0d7c62701e7032c0798ca0831702c405b8a3482d32b9c33e8b2682531b84027411b81b62d4c3198aa4820b039c53c40b7809e04a485481f70372001416d851b020a0e74847850d01b619240c5862f023606bc0b480b7227e2dec0d28be882d305a4555418b809e04a428d850d211e02c4002818a825307dc0dc81b5009e15d498880b1000a12ac28982011e5604a4078828d211e0984324829904b1062e0c58a9e84b3036c08d900f035e100c34482590152016464b425987120cea100c1f701b64c440278513095615d40028f5f073a423c12c8b6702360a2c204418b837207dc06d80b70a924c4405882db15822ca40c5828505e907de027851103ee06e402781c501620b6c289820104e618bc1e687770e5244d401b8b5484e72ccc59483011659096627383f10d4e160a100c201009d07de027854f0a2610ea0efcc7316ce03720dcc04f0a261444058931104c2013c28d908f073a3d7c08291df000a048c18d8553075a204c1a281611d5a110421d82730c92036c0dbc3f903ee06e20d9c5751e561a140ea41af80a209620c5c0b1000a055654f818b01b501864f88155001b2bf40ab89ca800f)) (q (ReplayFast.packedGroup 6 0x52c2364015875e00143628014817b080405880050282026405881cd088202f40d980cd040507360cc80990a060eb401081cd03c30eac06e41cd800a03341018fb903830e2414041b385e2009c0e08005009a10240e68463036606641c48281042e071a0d9c1ad036623920e0c0050b4207ec8a2827d071201e40cc93111d4506de23f848918d905f65fa8d411a7e02e469d411383d60e0465f8cad185232f41cc8cba811b05f4001407d800a01bc055813d039e023407881f6803f007c2488162805306dc06d401f81b606dc03e801f05e2080406783b1075a044c086401f817e01f413980db036e27ac89187290eee2d4c1608f3b003e46f45678aa5038200a4587407d81b606dc1d3820105e201f40eacb53169210e44f591370f620aea0e0c0db14e606de24a80be835312c40ab855b0a8a133a0bec4f3199500f601e8b1302fa292209dc0050275057614681d480c313042364051809a01440e7400d801a0c4c0ad80608203065430c407580ea04020aac167173904d624f8ff6821f1d2c12d404594da05fc5004027821a0df410082f100ba01fc04980a7075201643468435004e02c4022810f01b605541d8816d015204d20aac0db00b21a3408680b10c52056c1d3816d026b0a2c2298cb8821f02c429483d303c10116058800502163864712811908a636f406d8fa10089029e1ca867103fe043c05381350a86151459983b50635043e0ff806f021e0c6a09ac10d03fe056c0538b2d041e06a48e5925a814f04340ad803704e2001c08789f2806f00dc524405d840202c405581c1014e017405880ab014a009c1788201021604340aa80a902ba06dc14b82bf026906de05480b1000a092c12081b707520ecc1ca8045193906de346820900b23724685415d935229d40ae8a78826b00140858ca7083610cc6e48d2b19563f7467d40a7804e0bc410081b7014d017605880ab03da009c02e82f10402029e0aa80a91709017601382f1040202c400280a7026a018c0f9805d086642441d983b10411017610082f1014e02c4002813500c607cc09f802702aa081c02e8440840f009c17882010162106c03b820907660fd4103420981521a341458059022e32e2031c005016204fc055816d0762032c848820700c602f20f9c02705e2080400281f2814f009c1788201000a029c0db81f382aa02a464341b7816207b405540a7814e08a405880ab036e07b610081c1838205b20dbc0b1004e08040db816305e2055410080b102161a341458d0b057e00cc65c805f083632ea0aac10b036a001c1d383b5076232841088154836f0434054815b076a0ec46508628814f0bc410080590752043433e81fe806700cc9678741014d0176058805c82cf323c0d28d3e825b08bc5c8811988a609d202ec0bd044a3cca015c0b10216109c08c4027804e08040b681b7016207040554027836e02c4055805d004e08040a8868d036e0bc40588005027e0b8c22e809d072a0e3c941807300560824096814b1b0e069c0d785350dbe188c1a1866302ce11b42204027836e0bc410080b1000a06140f683a7027e117401381c7013a0e9406e405d818608040a8868d00b906de05880050216024c214843f086a07cc1d483b3072a19c46e08e211c3a385c6ff8e291b720e6413a8c6f024e06da0f9c201087e10d414484290d1a01640f94289824e1a3402c80b1021639047228e350172307a0f9c0b1000a39047088e3b1c8a0e6463c41ed87521a340f683a700b9053e02f80e2823335840f9814f05120b8c137811883033db46e3818085130a2422787071d1210cc6a98ff51a0d0a2602f8031029e001414441f39ac2017c018814f000a07cc144c0871a62117417182351d7634720f9c43305e2017c0a780050e0e1c147548107015604fc6988d5308ba0b8c6b68ebb01c634746c08235204a198c7b582b5067a142c0d688e50342077c14483a5221a0e4c1c781f31a0d0a5e00280b119510a561af8392852314d427e814b051f04dc1ef836e80871e3488d8043051b061c1ee4227800a23ec113905a851701640548cbc850b14cc677836685070abc05f4279953e02b44ec422f973234541178cfe84ef05ec69484531a6109d6156822b9fbe3fd2082c105048208ac5e0427381b602fc24a8b2484db00147bc40d5800a0c2a027c0d5009d06ce0d9804e800f001c027402f805e013a0e3c1c7009d04de09b804e84cb3a2c0274027804e013a116c47b009d0896132804e844709e4027405580aa013a05ec0bd009d084e111804e841715640274209885e013a0fcce93009d07de112804e83db084c02741e99dfa013a0f0c90b009d075e7d1804e839f204c02741cd9e42013a0e5cf3d009d070e79f804e837b3b0402741b99d2a013a0d7c58b009d06b62ba804e8357165c02741a78b22013a0d0c553009d065686583b30e01028631080a0832700142148297027d062e838804e8017013c304854f11ae002c06941899fea3c1c053417b800a042c67d8d29172a1e4c688417788fe17cc0754169809e423c520416597922edc0b0c06b0bf608520afc04f0a9e17f467685870cc1054e00290dd05b1051602784a9000a10fc0a04111809e2c1c0a88b33028a04448ad8693016a09b20a8c3ff009d05160278b07028a456c34980b503ed05160278ff701e2477c7af857516ce03fc0cd81450296) (ReplayFast.packedGroup 6 0x33ec5bf82451bf637e46fb822b0075002e22090150421002602080110452002c4fd801d0bb618642d580088017002c00880d304020be4227822900ca3e042ea90c1253a006c0078057012a19c412880a9004e0b0a054cdf91bf605dc7004095a4360eb40b540658022034c17c806188820844114901480170044069820105f208a403a8f9105ae0bc43f88ef30016006c030844080a70e14020833d0022034c10082f9089e08a45eb8bd500a62f7404a85f308fe2f1413d8b250f420bbc77280bf01ce103a029cbd517ae08a40298bc500ea313c1288b81090201941cc8bd908663fc45e98baf007e166203ac22913f6405c00e405384c20b3c16682b500ea2e045dc84810bf602dc10a404184520104130805300220b3416b812080a708a40208005037e0044069805317aa028e04280be80a708a402081bf0022014c04ac26105f2113c5eb8bdd08fe17cc03a8f130f221db413d407580d601945dc82cb1701014e04281ed008308a40df801101a6080417c8041012a01d47008bc51bf2014c6fd407580ea2f5406e824f0482386c7f88db4812b004410082f90452025462b8ef30866009c95b85db1f22486c00e922905a2483204ac2f90022034c1148441042227ec1fd8dc7019a002a03ac07505e22d340738b2480eb08a403a8bdd1c46093c11a811f1c5648f46f34075845211fc0db8bd70466093c91e8e1e808308a40df80750082035c05f404185f20044069844f178a37e46fd805f012a0104700409585f237ec0698df900222f14227822905e2025421981e71bee16fc2ed8acd006a3b9c00e8e030f0603cc2fb8ee5217102565e2805f1bf608a44fd8dfd01e60f8203ac229037e0be400880d305862f146fc8dfb00a638047c882211de627ea029c05f089e010623f85f3010a03aa008c2290082014c91780111f8e0bc409b81d280a701040d6801104520be412982f1011e014c010827f22ca01d40eb839280eb08a40478435087e00143fe807504be3fda03ad11f0395014e14783ea80830be4129820305e2013c0d78229040248bc260836f00223f1c21a843f05f2034c129844f017e0a0c0518be30082025403a8f91216a075c07c8052814706141304075889e30f403a82e5046e2b3c62e8c5a80eb31ac6328c69031e319a027c19100220bc4100804f00fe04ea038c00503b20992008c271045200440028435087e01c403a80411b5e035412384de80eb08a417c8011086a11d415380d480e3004417c825300e20b5c0d540718452004402dc26d0729004621a82f904a6075c02d80d304520be421f82f104a6113c008852908ea010412f91d91fee025416c80a300a60d7c36981c280a70e4c0df80531bfa37dc6fc8c631bf612040e44053819e035c2b080d88023016c0698229087e0ad4008805300e201b493183ab0ffa0e4c19e832d05aa113c11480d119f6032c7fa8783020e01d41188ddb0db21b4c3548ddc80eb04ac704407180220b4a029c229072a0452008c0d304520bc402d80cf0022014c11482f9087e016c038839505e2498c97c808a80a701c47ca926300a60cec2ee8f6480a7200c1c9834f07560344046401184520be402d807123b20994298809500223e54931807500a602a4965839281530cec8d7825c80a708a410083950ce201bc05f80a900a6329202dc1910452016c0df839305e24c440cc803d1999016e11482f9011e0bc4100807f0046016c88f92b7027708a409d405b887e016c771412b82c23762065c20503a1016e11482f9087e04ac178825f0116016c40192f880b708a417c843f02560bc412f808b0196016c1f18023040201fc129818b05ae079c092818d08ca14d4112836102f9063611485e90b364be209dc13902f904ae17c843f025604ec0c5417d83fe40a418d413b85a204f2095c8030046042c114813902f903be16b910281a7106c11480ef0256034c0dc85310276183c17c8253045210a40c68243072a09b40f74243835607be0558242827703bc0dc8531039608a409580d305f2094c31881bb08520bc40c68faf027607bc0d58242840b08c46ea412b8c0210745b181ca81df03bc213812b0452035421482f11f7200920f7c22901aa03445d640ef8852109c069818505e23ee4077412b884e10a420d80cd01a60be412982f11f7207bc2948d9b0452090c0d5812a83df0334154824281a7106c114828104e6034c11485a1040a43ec305860705f209f414481ef075248520f7c1b90a62168411481ef07250a2611481f9025508160e5804b06520812069c22905f209f4140827301a6178478281ca84fb094c13e428185f2094c300841d0bb6034c13ec4490b0e43ec132427384e208a4214841b05e23ee44fd8005048e0c2a138c2f903f5091e15182a1039506ae1eb81aa84871bfc05f422582960d6a108c211253233ec1228247179908461088baf19f6093c6db421184222f641218bc48423090492542098ada039433d8ebf0e72149437e420784a6080e16b81aa83f7094c0eb41f78b4a48920f9c3ab01a1001e003859e83db001405f41cd989e04fa06ecde11bf208d45ea404d875e0ecc7bd8026802b0bc400b84330029005e10089fe802b005c026801507f60eb41d580dd252e3aca00bc005009a06b409f809d07be0eb40a5846d03c100561d18099000a08040d98409019600540d781c7002e))) (q (q (ReplayFast.packedGroup 6 0x69c02d81411ebe0bc401181df05620192009c013004e00b40588013004e089c4994013805e004c0108023000a02c401f81e1028100fe017801300820084178803f089a188c3c0403f802606b41488f5e805f02c41788201000a00bc0a891df1ebe3fdc09a819b01e20f7c32d83530d3a0f8c2d18689241e0502017c2f1262208040d68082805b02c41788201044e00b41d98285198500b6058822705e208040d680fd0a69008e0d680b1000a0684017807d00de030c049813f07be0eb473380a1004d005600a8063004600b402d8093016206141c98d3e805b016c04980808047016c0d7843f011e024c01682f10162057401f83610086082c1d1802306ae0e9401383f12551010e058800519a634b46b5824d0706011201fc2f10402024c01f81fd016234fc21f80b1000a09a46b587711a06200c75e8ef6807f016c04781af02ba024c10080b104160e8c01180272492010c01f83a702d9010e21f8093016200143a192a90b5a013c380403f874e016c1d180b1035e082c0498201012a03ea016c0b1005a34fc016805d05e2016c0d78043012600fc0368127039e01e2040c185037d01e610080b1000a01e405983a3011901e61008671075e01e2036c02d00ba0bc402d81af008610fc049803f040201b433883af075a01e61c1842080db0804058800501660e8c1d3868d0225017605880050472055201fc02d002a02c4002803f1a06223c21f891e807f00b40588005007e34b46b5824d1a7d00fe11482f10162001421f823300f23ffc8609311013100b600a802d016210fc5ce402d840202c4002805d00da00b40588d0304020bc4002808100b6023c21a828f035e051c0428199067a0d3c3a18095072a34b46a78d191ad60c4c01f810f1ed502561058387074e02361c081eb0d1a32f2042c041030a0e4a040c01500c702c45ce402d840202c4002802d00bb024c2208141002e06ca016c0b1000a01740a0808f223e00b202ed0fb005b0ca4013401580da02c4002807f00c6050401680810882005c02e83290029020600280b100fe05041788ebb010209bc194924c810302c403f8005028204fc68c85fb03ba01cc05280e100be042c94d88e3010e01243838705067a041c772819b204a105478981430ad6134c223828701361e7c247864f057100b601680808093017c0858048810302c4669407b840227fc02e82f1016200542f380bc80c700b40588cd300fe02c4002813f0282095c0b3402d816220fc01680b1000a34b2024d01b1ed500b603f80b1000a00b41208d03203e080417880b1005a0904681807f033e018a016c0b1009200b494d803100fe0bc410080638162323c1978062809301fc05880050092050203acee5020e17ec6704049833e01b40588c8f014a0804178805f0216021c3838ea91d1202c40248075004e05b40b7862713fe4484003814316d22dac6a78d0309e213bc2e9818903b63edc2a084d3088a149a03ac0b106260ccc1978d0304b607c42e985d11c7a10cc718406d81623572032c3ab004d018605383ad02f9016e0588d75087e016c03081271afe05e46234061886a10fc6038d7f1ab6042c05c405b885235a202ac06d0175014e08e80b8806f0134191401d85ae14d2008c33104cd002e16890e8801308a400181f70012002c80a81bb0881002e00580090452000c0fb8211072a0e4c1a783510756004410d83af09ce0cb425d8669097e3ee4295820d01a2023406740118022000a005c229000607dc06a829f075608a400540098452002406a800303ee0a7c40e40098452000c0fb89fb07260024008cf9905ae0cda004c2f10452000c0fb89fb07260e54004829502ea0b5c19b812500f601541698f4f06520072004c69d00070044069800300120be4220400b872a3d1a004c2f903f6000c008800b004a002c1148009072a0e4c1788037019e034c1a78fc1011a08a40f940378022000c0698749045206440048393006e01060d6815c806f06440048229072a0eb41b082f107da080400880410156029406681ff0636083c0d48037077a2ab41748318808306440048229072a00140018011003a418c6e3401d803a02aa01dc1ff257e0c6a00ec01517160924664400384520804008843305f20bc4138800900160e4c0018041003a00ec2ea8f7d06be3c2c02981ad038d014e129853511f602aa020c22904e20024001839300160be4219801106a2087c5b18529039a1b7a001c041045210cc1388009072603bc2ea803b06a2000a020c22905e209c40678009072a0be4219800b01a61a4c16b86df02be0eac00e80d11d76023201dc2f901a60044220800b003a08a401d82c3047a3e840c0804111c500ee17c852901a60044220800b003a057c1148009072a0e4c36f832b06a6205a00ec2290012004417c80d300160e54227801d08ea00ec0858229075611047b688e302f601061178105022e04b201dc2f9001600441148009072a0e4c1d580d30882007423a8f6d056a0cf422780d119f603247fa8783020e028c0b2401d8452004417c80d308821754077400b8452016c004c00900a60014051400980a6010417c801101a6113c1148009010a002c16a821d00c23e047f88b6307f62f2c01d8cfb048a0204054400b85f20044069844f0452002c1148075189e315c7f884331796007401dc2410496340c08b8db2803b) (ReplayFast.packedGroup 6 0x2e2a004c2f1000200840048093004a005a004c2f100420054011800f0016001400080130402315c5cf8d5f00b606140fe8009027212046a08c3d072a0b441948ee280470bc400580010c22007400b805b01260614100813900c1005e05880050282005c220401d85e20074010c0b10325007600782f11f72001416c80ed0315006e00782f1001602c4002810b1a5a2e54044801d083e3ee421583431a5234bc00d82d8803b0014695800b172a10fc69780b11a5a042c00e83c918650076002800b172a10fc69784351a5202c4696810b0037049c011400f803610fc00d8435000a006c0858021001e00740938d291a5e008e05c8bf28043008400a401d8162000400d82f10026003c0938071003a06547d7401d8026006c007812704320bc4285801d011e016c0858201034e3954131802301c611fc03484391901008e5fc8d5f00a63532007c01d01620014000801b0126003c09e90fb01ea008412c8a72804310a400d401d81620014000801b003a0bc40858d331ade35e40108d55017230040938c410732337c6b18fb91a3d008621a801a803b004c0588f7502c60fc40ca80cd086a01c200dc00b000202c4002810b027e05045ce801b00ee015c5cd80e3174633b400b8054801f003c0c2800b00b62ea200dc0130162001409f84fb0281003e1ca8361075a0bc4005820102f9000e2d680030329002e178800100420014058807f027e009c07b8ced001e006c00e9057002a17540a088fb0216080400b802d006a002c16b8163004616cc2d584c10c3214d411481a121aa05ac04f400b80420014058807f027e415c000802701ee33b40a08017005a00d4100800b003a004c6b18d330476336468f8263046a01240c18006804b00140588141002e175447d861f004a0134011402780020014058807f027e004c0a0809d0212005c0008005001600842ea80270b6604c2013c021000a02c403f80010baa050447d81630047190c109864480430014058807f027e050400080170045002e00280b100fe0504000800b05e2005c08d400b8002175400280b100fe050409f809d0026002c00e810b002e109c7b88f81002a00b40818229006a435466881a31a79007600280b100fe050409f809d0002004c88882f1002e066400e821f1f72085c5b18440803b01fc000802104a60014058814111f604fc039801305e2065c0a5801c804b0014058814111f6005c10982f1032605a42204021800a02c40a0801705e204fc04e8013222200840c980370881008600282d4801329cc5218b25169a0dfc9874001800a042c000802f004200245ca8d2f086a10a46948d2b01720f245f981271865002601780210002009c100810b006200245cf843508520eb46a88d5f08a6172c15687a31d123b9c01c8bfd024e0ebc61e848103aa0aaa010c0b1002a10a45ce40098062170400280b1000200bc0098033027e050401580090042106c03d875d17362e2c0338b93004a446403a87d8806700c42e080050162009c0858435085200cc6a681190172114c6808bf9055a049c3d18e891dce0fbc0ac8c8d06720cbc6b286af03e900ce0138429086a00c405882f10066049c09940338bde0e642e080b1000a042c61b811908a6022c15687a30f4e3a243ee8ee707de184c0ac824d184a0cbc0fa403181620004017810b1ada2e846bb84350852354c6b080b907322ffc0938c3e805f01fc015841b000a02c40a08001002601ec09f809d0012002c0338025008e009c10082f10216008401e8cd119ae335466582d7006643246648031201e32041d681488043000400280b1027e050404e80130012002c012802704020bc40174009800a02c40a08001002600ac03d841b008e04fc04e802704020bc401d90e9075a00841d1821703fa00240f0402184020bc400981bd004100ee00a8013000a042c0128067005e00f466880e319b100be00283a3038207f2015c005016204fc000802385e2110402a81931d3a062a000c10b087e109c21980150056000401680231b02053c6b0402d802a042c6a6814f1aa9008e08582be800300540858ba117362e640118ba301c6172c23f827b000243ba015c005016210fc09f8141013a109c00a84330026042c005802d00562e845cd8b9917262e542e582ad04ea1e8c3d08b911d12041c77383ef02b22e1412b8ffd1716104c5cb402b800a02c421f813f02820274009800b005a109c00a843305e2042c015802f1a9a34a468a805f046a0ab43d0810700ea3dac3f68cce805f0014058813f02820274009800b0216045c2e582771a2231442ed82291de500ae00280b1087e050409f8433084e042c015402d884e005400280b1087e050409f8433004e0bc40858023005a00ae6a98d311a3a35840158035046a01ac649808704ae1c1403a8cd6805b0054002810b08a635346948d1500be08d40198cff00960ca469d81a3034a333c07f8c8a80472e842298b9880433bb401e803a8027004c010804103d20614088801305e207a40c280230636004c0f4818500420104178820103fe3bb435e40218162001404780c70281004e00981e3016200140d3805b0282008402080c50c9200140588013034e016c0a0802100823d7c013802d241e0d4c092402d8042004c10081e3000a02c40d3805b027e010402382f11d0e3ebc2208e8d0249008600280b10026)) (q (ReplayFast.packedGroup 5 0x34333400f8012000c4db8005000627644f789f90706005c7539048801300240028003076227bc4fc82a506d5002600183b113b1001e1c7863f1a8d00160008003000a0ed44cd40058026078c09480de800708040018007070600140048b591556152c00e40098706151489a87311022412400e8ab2800f000c100840d165100160018201075604349238b59069200d2001c3b3040200141e8838300062aac2e68e4c800b08045948157036a00a42ad872b0f5e151400484b10069000e00d801720150006003800f000208045944001800a000400182f10049003e0138032800f0614000c005036a071400082f9000e006406d800f180d00060198015000230ec103801e8003081c0e28033000a06d400080db0032003c5fd4007806600546234005800a00cc00389d9004f13340134007800e00141d4822d03f227e448a8693016a05344f74007805e0014019802b1c9e1dd400381851dfe2762003c03302fe00540e28cdd0062311a002c3a705e2001c100817f007200dc0028033002a071401d8031007900de019802b0e6e3a0c39a817f0ade06c401b918b165212c421e8f2280730bc40038033040200ac7278775074e24540b98038807b09ac61d403b84d6334a01cd1bd165100160198ed3024a025c00386930c9e001201bd18b076a2cca019c03313d60e9c59283bd006e0c3c5a4918b029a008a01bcb5300660ed44f54033806e2d4c0b88032806f0ea4019403585e2008a019c0350066008a01ac14d164a0ef47268b488067462c592400584120012014c279000900060008028803f000400f403180023d3a017c00104a900b60f28004805719ec0024027a35a001200cc0010031009600085ba80470004067402180022a3200ec64b0009006e0568004802f0bb4002401581ca0012007c0af0009003600082d70c9a45bc1d8806f076a477c7af90a9030e088c09180c1001a014400784490daa072a009c2f902c500460d08f36801f0be43a7400d85f2249a005c00f0626002c006868d02da19f464b400f96b2002e92389ef0cfe056c189868d02da061466340098d420f42002c001017d000e2b6817f00224afc355819c800302c4002810b0002008c00480130016023c0078d6b1af200746af847f01c601ac53980691a36000c66a91c7069e447c07a400f8016004c004800f000217540a98127028a0402005c0130012008c00d82f1001600040588005021604fc0a08b9d17462e7c87d905717222e6c23f80e314e601ac034823f17262e2c75d8b9680270024011800f056a0bc40058013016200140858229012604fc5ce8ba3173e415c5cd847f01c620040348b931f9e) (ReplayFast.packedGroup 3 0x104020ea41d3800b025d00061008001000a001c0018a470012000452782a50219002600080071469000e000800700060eb44cd4007801e0eb4007806f03420024002868d000e00347af87d506fa01647fb8011002609ac06f40139fee351c01692830042456a006c0050d1a004c0078293070600341c780e8800f0014346800f002a005c0068006802f002400286491b05005600280588027003c00283ad0026003431f838f0d1a03a2009c01f001e0bc401180090026001432481a1075a037c346826b002a4ab46b640158c9219dc45487d51c8100460488f4d0021004e00782f9075a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28198 : (runProg 6 (evenMask 217) (s28198,get4 s28198 0) p28198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h56 h60 h64 h76 h80 h94 h100 h103 h108 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s28198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3866,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,Z5197,Z931,Z931⟩,⟨(R u100 Z1753 100),(R (R Z6942 u16 16) u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2604 113),Z7639,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z149 12),Z4262,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1040,Z5425,Z1040,Z1040⟩,⟨Z1984,(R (R Z7173 u16 16) u80 80),Z1984,Z1984⟩,Z2971⟩,⟨⟨(R Z348 u103 103),(R (R Z4607 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1248,(R (R Z5643 u56 56) u120 120),Z1248,Z1248⟩,⟨(R u108 Z2223 108),(R (R Z7402 u16 16) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3339⟩,⟨⟨(R u12 Z521 12),(R Z4876 u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u60 Z1431 60),Z6737,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7479 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4002,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z984,(R Z5239 u103 103),Z984,Z984⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z7030 u64 64),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2713 113),Z7707,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4350,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,(R (R Z5477 u56 56) u120 120),Z1133,Z1133⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z7214 u64 64),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R u127 Z3042 127)⟩,⟨⟨(R Z374 u16 16),Z4666,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1328 u30 30),(R Z5726 u103 103),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u45 Z2303 45),(R (R Z7420 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3433⟩,⟨⟨(R u12 Z568 12),Z5077,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R u29 Z1483 29) u30 30),(R (R Z6788 u16 16) u80 80),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨(R u113 Z2506 113),Z7501,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4142,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1001,(R Z5287 u103 103),Z1001,Z1001⟩,⟨(R u100 Z1867 100),(R (R Z7078 u16 16) u80 80),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2780,Z7809,Z2780,Z2780⟩⟩,⟨⟨Z282,Z4428,Z282,Z282⟩,⟨Z1167,(R (R Z5538 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2133,Z7284,Z2133,Z2133⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4757,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1368,(R (R Z5803 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u45 Z2334 45),(R (R Z7438 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3489⟩,⟨⟨(R u94 Z714 94),(R (R Z5111 u56 56) u120 120),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u29 Z1565 29),Z6813,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),(R Z7521 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4184,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1023,Z5352,Z1023,Z1023⟩,⟨Z1954,(R Z7106 u64 64),Z1954,Z1954⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z300,Z4518,Z300,Z300⟩,⟨Z1204,(R (R Z5594 u56 56) u120 120),Z1204,Z1204⟩,⟨(R u108 Z2175 108),Z7308,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3293 127)⟩,⟨⟨Z492,Z4802,Z492,Z492⟩,⟨Z1413,Z6113,Z1413,Z1413⟩,⟨Z2381,(R (R Z7456 u16 16) u80 80),Z2381,Z2381⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5159,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6873 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z7579,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,(R (R Z5204 u56 56) u120 120),Z936,Z936⟩,⟨Z1763,Z6956,Z1763,Z1763⟩,⟨(R u113 Z2614 113),Z7654,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u100 Z174 100),Z4306,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1095,(R Z5435 u103 103),Z1095,Z1095⟩,⟨Z1996,(R (R Z7191 u16 16) u80 80),Z1996,Z1996⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z352 u103 103),(R Z4623 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1252 u120 120),(R Z5672 u103 103),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2235,(R (R Z7407 u16 16) u80 80),Z2235,Z2235⟩,Z3357⟩,⟨⟨Z551,(R (R Z4890 u56 56) u120 120),Z551,Z551⟩,⟨Z1441,Z6761,Z1441,Z1441⟩,⟨(R u108 Z2466 108),(R (R Z7484 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4034 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z5249,Z989,Z989⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7050,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2742,Z7718,Z2742,Z2742⟩⟩,⟨⟨Z256,(R (R Z4356 u56 56) u120 120),Z256,Z256⟩,⟨Z1137,Z5488,Z1137,Z1137⟩,⟨Z2071,Z7230,Z2071,Z2071⟩,(R u60 Z3054 60)⟩,⟨⟨Z382,(R (R Z4679 u56 56) u120 120),Z382,Z382⟩,⟨(R u94 Z1344 94),(R (R Z5734 u56 56) u120 120),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u109 Z2313 109),(R (R Z7424 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3452⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R Z5084 u56 56) u120 120),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R u94 (R u93 Z1530 93) 94),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,⟨(R u113 Z2510 113),Z7507,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4154,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,(R (R Z5299 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u109 Z1905 109),Z7082,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2784 u120 120)⟩,⟨⟨Z287,Z4443,Z287,Z287⟩,⟨Z1174,Z5557,Z1174,Z1174⟩,⟨Z2154,(R (R Z7293 u16 16) u80 80),Z2154,Z2154⟩,Z3198⟩,⟨⟨(R u65 Z441 65),(R (R Z4764 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1383,Z1383⟩,⟨(R u45 Z2338 45),(R (R Z7442 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3496⟩,⟨⟨(R Z746 u16 16),(R (R Z5123 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1628 u30 30) u64 64),Z6820,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨(R u49 Z2527 49),Z7537,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4208,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1027,(R Z5365 u103 103),Z1027,Z1027⟩,⟨Z1964,Z7110,Z1964,Z1964⟩,(R (R Z2942 u89 89) u125 125)⟩,⟨⟨Z314,(R (R Z4538 u56 56) u120 120),Z314,Z314⟩,⟨Z1212,(R (R Z5604 u56 56) u120 120),Z1212,Z1212⟩,⟨Z2182,Z7316,Z2182,Z2182⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R Z506 u76 76),Z4824,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1419 12),(R (R Z6317 u16 16) u80 80),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2386 45),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3575⟩,⟨⟨Z894,(R Z5166 u103 103),Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6902 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2574,Z7591,Z2574,Z2574⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z959,(R Z5214 u103 103),Z959,Z959⟩,⟨(R Z1787 u36 36),Z6982,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2628,Z7679,Z2628,Z2628⟩⟩,⟨⟨(R u100 Z183 100),Z4322,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1107,Z5441,Z1107,Z1107⟩,⟨Z2030,(R (R Z7196 u16 16) u80 80),Z2030,Z2030⟩,(R Z2998 u124 124)⟩,⟨⟨Z357,(R (R (R Z4635 u56 56) u103 103) u120 120),Z357,Z357⟩,⟨Z1278,(R (R Z5689 u56 56) u120 120),Z1278,Z1278⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z7411 u16 16) u80 80),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3372⟩,⟨⟨Z557,Z5058,Z557,Z557⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z6779 u16 16) u80 80),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u108 Z2473 108),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4043,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z993,Z5261,Z993,Z993⟩,⟨(R u100 Z1857 100),(R (R Z7068 u16 16) u80 80),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2752,Z7745,Z2752,Z2752⟩⟩,⟨⟨Z263,Z4374,Z263,Z263⟩,⟨(R u94 Z1141 94),(R (R Z5499 u56 56) u120 120),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u45 Z2084 45),Z7242,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z389,(R (R Z4695 u56 56) u120 120),Z389,Z389⟩,⟨Z1348,(R (R Z5743 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u109 Z2319 109),(R (R Z7429 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3458⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5093,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u94 (R u93 Z1534 93) 94),Z6800,(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,⟨(R u113 Z2514 113),(R Z7511 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4162,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,(R (R Z5323 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1934,Z7086,Z1934,Z1934⟩,Z2803⟩,⟨⟨Z291,(R (R Z4454 u56 56) u120 120),Z291,Z291⟩,⟨Z1193,(R (R Z5568 u56 56) u120 120),Z1193,Z1193⟩,⟨(R Z2159 u44 44),(R (R Z7298 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z3205 u125 125)⟩,⟨⟨(R u12 Z460 12),Z4772,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1395,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1395,Z1395⟩,⟨(R u109 Z2358 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3505⟩,⟨⟨(R (R (R Z771 u77 77) u80 80) u95 95),Z5139,(R (R (R Z771 u77 77) u80 80) u95 95),(R (R (R Z771 u77 77) u80 80) u95 95)⟩,⟨(R u94 Z1643 94),(R Z6828 u64 64),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u49 Z2531 49),(R Z7565 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4232,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1032,Z5383,Z1032,Z1032⟩,⟨Z1971,Z7124,Z1971,Z1971⟩,Z2952⟩,⟨⟨Z328,Z4547,Z328,Z328⟩,⟨Z1228,(R (R Z5621 u56 56) u120 120),Z1228,Z1228⟩,⟨Z2207,Z7344,Z2207,Z2207⟩,Z3320⟩,⟨⟨Z510,Z4840,Z510,Z510⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z6343 u16 16) u80 80),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2409 109),(R (R Z7465 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3595⟩,⟨⟨Z907,Z5176,Z907,Z907⟩,⟨(R Z1734 u36 36),(R (R Z6933 u16 16) u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2579 49),(R Z7611 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3990,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z968,Z5224,Z968,Z968⟩,⟨(R u100 Z1845 100),(R Z7000 u64 64),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7694,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4338 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1116 u30 30),Z5452,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2045,(R (R Z7200 u16 16) u80 80),Z2045,Z2045⟩,(R u60 Z3009 60)⟩,⟨⟨Z365,Z4656,Z365,Z365⟩,⟨Z1316,(R Z5717 u103 103),Z1316,Z1316⟩,⟨(R u45 Z2298 45),(R (R Z7415 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3395⟩,⟨⟨(R Z561 u76 76),Z5066,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z6783 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2490 49),Z7492,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4132,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z997,(R (R Z5281 u56 56) u120 120),Z997,Z997⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z7073 u16 16) u80 80),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2768,(R Z7775 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z270,(R (R Z4408 u56 56) u120 120),Z270,Z270⟩,⟨Z1155,(R (R Z5517 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u109 Z2116 109),Z7254,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z401 u80 80),(R (R Z4715 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1353,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1353,Z1353⟩,⟨(R u45 Z2330 45),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3464⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5100,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u29 Z1554 29),Z6807,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),Z7517,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4174 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,Z5341,Z1019,Z1019⟩,⟨Z1943,(R Z7094 u64 64),Z1943,Z1943⟩,(R Z2810 u56 56)⟩,⟨⟨Z296,(R Z4482 u103 103),Z296,Z296⟩,⟨(R Z1199 u95 95),(R (R Z5577 u56 56) u120 120),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u108 Z2165 108),(R (R Z7303 u16 16) u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨⟨(R u12 Z474 12),Z4787,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R (R Z1408 u89 89) u95 95),(R (R Z5848 u56 56) u120 120),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨(R u109 Z2362 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3533⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R (R Z5144 u56 56) u120 120),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R (R Z1657 u80 80) u95 95),Z6833,(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R u113 Z2551 113),Z7572,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4246,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1036,(R (R Z5404 u56 56) u120 120),Z1036,Z1036⟩,⟨Z1975,Z7164,Z1975,Z1975⟩,(R u60 Z2959 60)⟩,⟨⟨Z334,Z4600,Z334,Z334⟩,⟨Z1235,(R Z5630 u103 103),Z1235,Z1235⟩,⟨(R Z2214 u44 44),(R (R Z7398 u16 16) u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3328⟩,⟨⟨(R u12 Z516 12),Z4854,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u12 Z1427 12),(R Z6627 u64 64),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2421 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3616⟩,⟨⟨Z923,(R (R Z5188 u56 56) u120 120),Z923,Z923⟩,⟨(R u100 Z1749 100),(R (R Z6937 u16 16) u80 80),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2590 49),Z7634,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z932,(R Z5200 u103 103),Z932,Z932⟩,⟨(R u100 Z1754 100),(R (R Z6943 u16 16) u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2605 113),Z7641,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z152 12),Z4270,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1041,(R (R Z5427 u56 56) u120 120),Z1041,Z1041⟩,⟨Z1987,(R (R Z7188 u16 16) u80 80),Z1987,Z1987⟩,Z2978⟩,⟨⟨(R Z349 u103 103),(R (R Z4608 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1249 u120 120),(R (R Z5648 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2224 108),(R (R Z7403 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3341⟩,⟨⟨(R u12 Z522 12),(R (R (R Z4879 u56 56) u103 103) u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z6747 u64 64),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7480 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4006,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z985,Z5240,Z985,Z985⟩,⟨(R u100 Z1850 100),(R Z7033 u64 64),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2719 113),Z7708,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z4353 u56 56) u120 120),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1134,(R Z5482 u103 103),Z1134,Z1134⟩,⟨(R (R Z2056 u36 36) u56 56),Z7224,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z375 u16 16),Z4667,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1329 u30 30),(R Z5727 u103 103),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u45 Z2304 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3434⟩,⟨⟨(R u12 Z573 12),Z5079,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u94 (R u93 Z1527 93) 94),(R (R Z6789 u16 16) u80 80),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,⟨(R u113 Z2507 113),Z7502,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4146,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1002,Z1002⟩,⟨(R u45 Z1873 45),(R (R Z7079 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2781 u120 120),(R Z7811 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z284,Z4434,Z284,Z284⟩,⟨Z1169,(R Z5551 u103 103),Z1169,Z1169⟩,⟨Z2136,(R Z7286 u64 64),Z2136,Z2136⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z406,Z4759,Z406,Z406⟩,⟨Z1369,Z5805,Z1369,Z1369⟩,⟨(R u45 Z2335 45),(R (R Z7439 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3491⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5113,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),(R Z6817 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),Z7522,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4198,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1024,(R Z5355 u103 103),Z1024,Z1024⟩,⟨Z1957,Z7107,Z1957,Z1957⟩,(R u49 Z2902 49)⟩,⟨⟨Z308,Z4520,Z308,Z308⟩,⟨Z1206,Z5599,Z1206,Z1206⟩,⟨(R u108 Z2176 108),Z7309,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u127 Z3294 127)⟩,⟨⟨Z495,(R Z4805 u103 103),Z495,Z495⟩,⟨Z1414,Z6115,Z1414,Z1414⟩,⟨Z2382,(R (R Z7457 u16 16) u80 80),Z2382,Z2382⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5161 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6886 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),Z7580,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,Z5209,Z941,Z941⟩,⟨Z1782,Z6963,Z1782,Z1782⟩,⟨(R u113 Z2615 113),Z7657,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u100 Z177 100),Z4314,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1101,Z5437,Z1101,Z1101⟩,⟨Z1998,(R (R Z7192 u16 16) u80 80),Z1998,Z1998⟩,(R Z2994 u124 124)⟩,⟨⟨Z353,(R Z4624 u103 103),Z353,Z353⟩,⟨(R Z1253 u120 120),(R (R Z5676 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2241,(R (R Z7408 u16 16) u80 80),Z2241,Z2241⟩,Z3359⟩,⟨⟨Z554,(R (R Z4894 u56 56) u120 120),Z554,Z554⟩,⟨Z1444,(R (R Z6764 u16 16) u80 80),Z1444,Z1444⟩,⟨(R u108 Z2467 108),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4035 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z990,(R (R Z5254 u56 56) u120 120),Z990,Z990⟩,⟨(R u100 Z1854 100),(R (R Z7053 u16 16) u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2743,Z7719,Z2743,Z2743⟩⟩,⟨⟨Z257,Z4362,Z257,Z257⟩,⟨(R u94 Z1138 94),(R (R Z5490 u56 56) u120 120),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u100 Z2074 100),Z7232,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u60 Z3056 60)⟩,⟨⟨Z383,(R (R Z4680 u56 56) u120 120),Z383,Z383⟩,⟨(R u94 Z1345 94),Z5736,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u109 Z2314 109),(R (R Z7425 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3454⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z5089,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z6793,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,⟨(R u113 Z2511 113),Z7508,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4156,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1006,Z5301,Z1006,Z1006⟩,⟨(R u109 Z1906 109),Z7083,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2785⟩,⟨⟨Z288,Z4446,Z288,Z288⟩,⟨Z1180,(R Z5560 u103 103),Z1180,Z1180⟩,⟨Z2156,(R (R Z7295 u16 16) u80 80),Z2156,Z2156⟩,(R u94 Z3199 94)⟩,⟨⟨(R u65 Z447 65),Z4766,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1384,(R Z5821 u103 103),Z1384,Z1384⟩,⟨(R u45 Z2339 45),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3498⟩,⟨⟨(R Z747 u16 16),Z5125,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z6821,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2528 49),Z7552,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4210,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1028,Z5366,Z1028,Z1028⟩,⟨Z1966,Z7114,Z1966,Z1966⟩,Z2946⟩,⟨⟨Z320,(R (R Z4539 u56 56) u120 120),Z320,Z320⟩,⟨Z1213,Z5606,Z1213,Z1213⟩,⟨Z2187,Z7318,Z2187,Z2187⟩,Z3317⟩,⟨⟨(R Z507 u76 76),(R Z4830 u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u60 Z1420 60),(R (R Z6319 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2393 45),(R (R Z7462 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3589⟩,⟨⟨Z900,(R (R (R Z5168 u56 56) u103 103) u120 120),Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6907,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,Z7606,Z2575,Z2575⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,Z5216,Z960,Z960⟩,⟨(R Z1788 u36 36),Z6984,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2651 u36 36) u56 56),(R Z7686 u64 64),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨(R u100 Z186 100),Z4326,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1108,Z5445,Z1108,Z1108⟩,⟨Z2032,(R (R Z7197 u16 16) u80 80),Z2032,Z2032⟩,Z2999⟩,⟨⟨Z359,(R (R (R Z4636 u56 56) u103 103) u120 120),Z359,Z359⟩,⟨Z1307,(R (R Z5694 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z7412 u16 16) u80 80),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3375⟩,⟨⟨Z558,Z5060,Z558,Z558⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z6780 u16 16) u80 80),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2475,Z7489,Z2475,Z2475⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4122,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z994,Z5263,Z994,Z994⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z7070 u16 16) u80 80),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2754,(R Z7747 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z264,Z4378,Z264,Z264⟩,⟨(R Z1144 u85 85),(R (R Z5504 u56 56) u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2107,Z7245,Z2107,Z2107⟩,(R u60 (R Z3076 u44 44) 60)⟩,⟨⟨Z391,(R (R Z4696 u56 56) u120 120),Z391,Z391⟩,⟨Z1349,(R (R Z5748 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u109 Z2322 109),(R (R Z7430 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3460⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5094 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z6801,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,⟨(R u113 Z2515 113),Z7512,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4164,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1016,(R Z5332 u103 103),Z1016,Z1016⟩,⟨Z1936,Z7089,Z1936,Z1936⟩,Z2806⟩,⟨⟨Z293,Z4462,Z293,Z293⟩,⟨(R (R Z1195 u85 85) u95 95),Z5570,(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨(R Z2160 u44 44),(R (R Z7299 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u12 Z470 12),Z4773,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1396,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1396,Z1396⟩,⟨(R u109 Z2359 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3506⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5140 u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u94 Z1645 94),Z6829,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2532 49),Z7567,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4238 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1033,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1033,Z1033⟩,⟨Z1972,(R Z7136 u64 64),Z1972,Z1972⟩,Z2953⟩,⟨⟨Z329,Z4548,Z329,Z329⟩,⟨Z1230,Z5623,Z1230,Z1230⟩,⟨Z2209,Z7345,Z2209,Z2209⟩,Z3323⟩,⟨⟨(R Z511 u76 76),(R (R Z4845 u56 56) u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1424,Z6449,Z1424,Z1424⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7466 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3613⟩,⟨⟨Z920,(R (R Z5179 u56 56) u120 120),Z920,Z920⟩,⟨(R Z1735 u36 36),(R (R Z6934 u16 16) u80 80),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2587 49),Z7618,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z5229,Z979,Z979⟩,⟨(R u108 (R u100 Z1846 100) 108),Z7012,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2682 49),Z7699,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z218,Z4342,Z218,Z218⟩,⟨(R Z1117 u30 30),Z5455,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R (R Z2051 u36 36) u56 56),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,(R u127 Z3037 127)⟩,⟨⟨Z366,(R (R Z4658 u56 56) u120 120),Z366,Z366⟩,⟨Z1321,(R (R Z5721 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u45 Z2300 45),(R (R Z7417 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3399⟩,⟨⟨(R Z562 u76 76),(R (R Z5069 u56 56) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z6784 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2491 49),Z7495,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4134,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z998,Z5283,Z998,Z998⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z7074 u16 16) u80 80),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2770,Z7788,Z2770,Z2770⟩⟩,⟨⟨Z275,Z4422,Z275,Z275⟩,⟨Z1158,(R (R Z5528 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u109 Z2121 109),Z7262,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3158⟩,⟨⟨Z402,(R (R Z4716 u56 56) u120 120),Z402,Z402⟩,⟨(R Z1357 u89 89),(R Z5794 u103 103),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u45 Z2331 45),(R (R Z7434 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3465⟩,⟨⟨(R Z693 u16 16),Z5102,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1555 29),Z6809,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z7518,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4175 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1020,Z5345,Z1020,Z1020⟩,⟨Z1946,Z7098,Z1946,Z1946⟩,(R (R Z2812 u56 56) u63 63)⟩,⟨⟨Z297,Z4492,Z297,Z297⟩,⟨Z1201,(R (R Z5582 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u108 Z2166 108),(R (R Z7305 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩,⟨⟨(R u12 Z475 12),Z4788,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R Z1409 u89 89) u95 95),(R (R Z5853 u56 56) u120 120),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨(R u109 Z2363 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5146,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,Z6834,Z1659,Z1659⟩,⟨(R u113 Z2552 113),Z7575,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4247,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1037,(R (R Z5408 u56 56) u120 120),Z1037,Z1037⟩,⟨Z1976,(R Z7166 u64 64),Z1976,Z1976⟩,(R u60 Z2961 60)⟩,⟨⟨Z340,Z4604,Z340,Z340⟩,⟨Z1239,(R (R Z5634 u56 56) u120 120),Z1239,Z1239⟩,⟨(R u108 Z2218 108),(R (R Z7399 u16 16) u80 80),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3333⟩,⟨⟨(R u12 Z517 12),(R (R Z4855 u56 56) u120 120),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u60 Z1428 60),(R (R Z6716 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7476 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3617⟩,⟨⟨Z924,Z5193,Z924,Z924⟩,⟨(R u100 Z1750 100),(R (R Z6938 u16 16) u80 80),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2591 49),Z7635,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z933,Z5201,Z933,Z933⟩,⟨Z1755,(R (R Z6944 u16 16) u80 80),Z1755,Z1755⟩,⟨(R u113 Z2612 113),Z7646,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z4298 u56 56) u120 120),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u29 Z1044 29),Z5431,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1989,(R (R Z7189 u16 16) u80 80),Z1989,Z1989⟩,Z2989⟩,⟨⟨(R Z350 u103 103),Z4615,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1250 u120 120),Z5654,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2225 108),(R (R Z7405 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3351⟩,⟨⟨Z531,(R Z4881 u103 103),Z531,Z531⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z6749 u16 16) u80 80),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7481 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4015,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,(R (R Z5243 u56 56) u120 120),Z986,Z986⟩,⟨(R u100 Z1851 100),(R (R Z7038 u16 16) u80 80),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2731 u85 85) u125 125),Z7709,(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩⟩,⟨⟨Z247,(R (R Z4354 u56 56) u120 120),Z247,Z247⟩,⟨(R u94 Z1135 94),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u100 Z2067 100),Z7227,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z377 u16 16),Z4668,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1330 u30 30),(R (R (R Z5728 u56 56) u103 103) u120 120),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2306 45),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3437⟩,⟨⟨(R u12 Z579 12),Z5081,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u94 (R u93 Z1528 93) 94),(R (R Z6790 u16 16) u80 80),(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,⟨(R u113 Z2508 113),Z7503,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4147,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,(R Z5290 u103 103),Z1003,Z1003⟩,⟨(R u45 Z1880 45),(R (R Z7080 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2782 u120 120),Z7834,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z285,Z4436,Z285,Z285⟩,⟨Z1170,Z5552,Z1170,Z1170⟩,⟨Z2144,Z7290,Z2144,Z2144⟩,Z3195⟩,⟨⟨(R u1 Z408 1),(R Z4760 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R (R Z5807 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u45 Z2336 45),(R (R Z7440 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3493⟩,⟨⟨Z724,Z5118,Z724,Z724⟩,⟨Z1606,Z6818,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z7525,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4202,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1025,(R (R Z5359 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1960,Z7108,Z1960,Z1960⟩,(R u113 Z2921 113)⟩,⟨⟨Z309,(R Z4522 u103 103),Z309,Z309⟩,⟨Z1207,Z5601,Z1207,Z1207⟩,⟨(R u108 Z2177 108),Z7311,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u127 Z3300 127)⟩,⟨⟨Z503,(R (R Z4809 u56 56) u120 120),Z503,Z503⟩,⟨(R u12 Z1416 12),(R (R Z6301 u16 16) u80 80),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2383 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5163,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6893,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z7582,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z957,Z5211,Z957,Z957⟩,⟨Z1783,Z6979,Z1783,Z1783⟩,⟨(R u113 Z2616 113),Z7661,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z179,Z4318,Z179,Z179⟩,⟨Z1102,Z5438,Z1102,Z1102⟩,⟨Z1999,(R (R Z7193 u16 16) u80 80),Z1999,Z1999⟩,(R Z2995 u124 124)⟩,⟨⟨Z354,(R Z4628 u103 103),Z354,Z354⟩,⟨(R u29 Z1255 29),Z5678,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2269 108),(R (R Z7409 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3366⟩,⟨⟨Z555,(R (R Z4899 u56 56) u120 120),Z555,Z555⟩,⟨(R Z1460 u76 76),Z6766,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2469,(R (R Z7486 u16 16) u80 80),Z2469,Z2469⟩,Z3642⟩⟩,⟨⟨⟨Z35,(R (R Z4036 u56 56) u120 120),Z35,Z35⟩,⟨Z991,Z5259,Z991,Z991⟩,⟨(R u108 (R u100 Z1855 100) 108),Z7054,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2744,(R Z7731 u64 64),Z2744,Z2744⟩⟩,⟨⟨Z261,Z4364,Z261,Z261⟩,⟨(R u94 Z1139 94),(R (R Z5495 u56 56) u120 120),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R (R Z2080 u103 103) u120 120),Z7235,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u60 Z3061 60)⟩,⟨⟨Z385,(R (R Z4693 u56 56) u120 120),Z385,Z385⟩,⟨(R u94 Z1346 94),(R (R Z5739 u56 56) u120 120),(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u109 Z2315 109),(R (R Z7426 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3455⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z5090,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u94 (R u93 Z1532 93) 94),Z6794,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,⟨(R u113 Z2512 113),Z7509,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4158 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1007,(R (R Z5303 u56 56) u120 120),Z1007,Z1007⟩,⟨(R Z1920 u103 103),Z7084,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2786 u120 120)⟩,⟨⟨Z289,Z4450,Z289,Z289⟩,⟨Z1181,(R Z5561 u103 103),Z1181,Z1181⟩,⟨(R Z2157 u44 44),(R (R Z7296 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u94 Z3202 94)⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4768,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1385,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1385,Z1385⟩,⟨(R u109 Z2356 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3500⟩,⟨⟨(R Z748 u16 16),Z5129,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6823,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7556 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4222 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1029,Z5367,Z1029,Z1029⟩,⟨Z1968,Z7120,Z1968,Z1968⟩,(R u60 Z2947 60)⟩,⟨⟨Z323,(R (R Z4540 u56 56) u120 120),Z323,Z323⟩,⟨Z1215,(R Z5617 u103 103),Z1215,Z1215⟩,⟨Z2189,(R Z7319 u64 64),Z2189,Z2189⟩,Z3318⟩,⟨⟨(R Z508 u76 76),(R (R Z4834 u56 56) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u12 Z1421 12),(R (R Z6337 u16 16) u80 80),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2395 45),(R (R Z7463 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3591⟩,⟨⟨Z901,(R Z5170 u103 103),Z901,Z901⟩,⟨Z1712,(R Z6916 u64 64),Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z7607,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3938,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,(R (R Z5218 u56 56) u120 120),Z962,Z962⟩,⟨(R Z1789 u36 36),Z6987,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2664 100),Z7689,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R Z188 u76 76),Z4328,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1111,(R Z5446 u103 103),Z1111,Z1111⟩,⟨Z2034,(R (R Z7198 u16 16) u80 80),Z2034,Z2034⟩,(R u60 Z3002 60)⟩,⟨⟨Z360,(R Z4642 u103 103),Z360,Z360⟩,⟨Z1309,(R (R Z5698 u56 56) u120 120),Z1309,Z1309⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R Z7413 u16 16) u80 80),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,Z3385⟩,⟨⟨(R Z559 u76 76),Z5062,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z6781 u16 16) u80 80),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u108 Z2478 108),Z7490,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z995,(R (R Z5264 u56 56) u120 120),Z995,Z995⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z7071 u16 16) u80 80),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R Z2755 u56 56),Z7760,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z265,(R Z4390 u103 103),Z265,Z265⟩,⟨Z1148,Z5512,Z1148,Z1148⟩,⟨(R u109 Z2110 109),Z7246,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z398,Z4702,Z398,Z398⟩,⟨(R u94 Z1350 94),(R Z5789 u103 103),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7431 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3462⟩,⟨⟨Z671,Z5097,Z671,Z671⟩,⟨(R u94 (R u93 Z1536 93) 94),(R Z6805 u64 64),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,⟨(R u113 Z2516 113),Z7513,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3718⟩⟩,⟨⟨⟨Z87,Z4166,Z87,Z87⟩,⟨Z1017,(R (R Z5336 u56 56) u120 120),Z1017,Z1017⟩,⟨Z1937,Z7091,Z1937,Z1937⟩,(R (R Z2808 u56 56) u63 63)⟩,⟨⟨Z294,Z4470,Z294,Z294⟩,⟨(R (R Z1196 u85 85) u95 95),(R (R Z5573 u56 56) u120 120),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨(R Z2162 u44 44),(R (R Z7301 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u127 Z3243 127)⟩,⟨⟨(R u12 Z471 12),Z4775,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1406,(R (R Z5839 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u109 Z2360 109),(R (R Z7449 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3528⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u95 95),Z5141,(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,⟨(R u94 Z1647 94),Z6830,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u113 Z2549 113),Z7568,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4239 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1034,(R (R Z5399 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1973,Z7147,Z1973,Z1973⟩,(R u60 Z2957 60)⟩,⟨⟨Z331,(R Z4592 u103 103),Z331,Z331⟩,⟨Z1232,(R Z5625 u103 103),Z1232,Z1232⟩,⟨(R Z2211 u44 44),Z7347,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3325⟩,⟨⟨Z512,Z4850,Z512,Z512⟩,⟨(R u12 Z1425 12),Z6451,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2412 109),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3614⟩,⟨⟨Z921,Z5181,Z921,Z921⟩,⟨(R Z1736 u36 36),(R (R Z6935 u16 16) u80 80),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2588 49),(R Z7622 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,Z5230,Z980,Z980⟩,⟨(R u100 Z1847 100),(R Z7015 u64 64),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2688 49),Z7700,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4344,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1119 u30 30),Z5458,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R Z2052 u36 36),Z7204,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u127 Z3038 127)⟩,⟨⟨Z369,(R (R Z4659 u56 56) u120 120),Z369,Z369⟩,⟨Z1322,Z5723,Z1322,Z1322⟩,⟨(R u45 Z2301 45),(R (R Z7418 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3417⟩,⟨⟨(R Z563 u76 76),Z5071,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1476 29),(R (R Z6785 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2494 49),Z7496,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4138,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,(R Z5285 u103 103),Z999,Z999⟩,⟨(R u100 Z1863 100),(R (R Z7076 u16 16) u80 80),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2777,Z7805,Z2777,Z2777⟩⟩,⟨⟨Z276,Z4426,Z276,Z276⟩,⟨Z1160,Z5530,Z1160,Z1160⟩,⟨(R u109 Z2122 109),Z7269,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z403 u80 80),Z4753,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1360,(R (R Z5798 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u45 Z2332 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3467⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5103,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u29 Z1556 29),Z6810,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),Z7519,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4176 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1021,(R (R Z5348 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1948,Z7099,Z1948,Z1948⟩,(R u127 Z2828 127)⟩,⟨⟨Z298,(R (R Z4498 u56 56) u120 120),Z298,Z298⟩,⟨Z1202,Z5587,Z1202,Z1202⟩,⟨Z2171,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2171,Z2171⟩,(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨Z478,(R Z4791 u103 103),Z478,Z478⟩,⟨(R Z1410 u89 89),(R (R Z5858 u56 56) u120 120),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u109 Z2364 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5157 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6835,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),Z7576,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4254,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1038,(R (R Z5413 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1978,(R Z7171 u64 64),Z1978,Z1978⟩,(R u60 Z2962 60)⟩,⟨⟨Z343,(R (R Z4605 u56 56) u120 120),Z343,Z343⟩,⟨Z1241,Z5636,Z1241,Z1241⟩,⟨(R u108 Z2219 108),(R (R Z7400 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3335⟩,⟨⟨(R u12 Z518 12),(R Z4868 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z6733 u16 16) u80 80),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2435,(R (R Z7477 u16 16) u80 80),Z2435,Z2435⟩,Z3618⟩,⟨⟨Z929,Z5194,Z929,Z929⟩,⟨(R u100 Z1751 100),(R (R Z6940 u16 16) u80 80),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2602 113),Z7637,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z934,Z5202,Z934,Z934⟩,⟨Z1756,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z7649,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z4300 u56 56) u120 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u29 Z1056 29),Z5432,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1994,(R (R Z7190 u16 16) u80 80),Z1994,Z1994⟩,Z2992⟩,⟨⟨(R Z351 u103 103),Z4616,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1251 u120 120),(R (R Z5659 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2231,(R (R Z7406 u16 16) u80 80),Z2231,Z2231⟩,Z3352⟩,⟨⟨Z550,(R (R Z4885 u56 56) u120 120),Z550,Z550⟩,⟨Z1440,Z6753,Z1440,Z1440⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4023,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,Z5247,Z988,Z988⟩,⟨(R u108 (R u100 Z1852 100) 108),Z7039,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2734,(R Z7711 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z255,(R (R Z4355 u56 56) u120 120),Z255,Z255⟩,⟨(R u94 Z1136 94),(R Z5486 u103 103),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u100 Z2069 100),Z7228,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R Z3049 u124 124)⟩,⟨⟨Z380,(R (R Z4678 u56 56) u120 120),Z380,Z380⟩,⟨(R Z1333 u30 30),Z5732,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2312 45),(R (R Z7423 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3451⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z5082,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u94 (R u93 Z1529 93) 94),(R (R Z6791 u16 16) u80 80),(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,⟨(R u113 Z2509 113),Z7506,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4148,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,(R (R Z5294 u56 56) u120 120),Z1004,Z1004⟩,⟨(R u45 Z1886 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2783 u120 120),(R Z7845 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z286,Z4442,Z286,Z286⟩,⟨Z1172,(R (R Z5555 u56 56) u120 120),Z1172,Z1172⟩,⟨Z2145,(R Z7291 u64 64),Z2145,Z2145⟩,Z3196⟩,⟨⟨(R u65 Z434 65),Z4761,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R (R Z5812 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u45 Z2337 45),(R (R Z7441 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3495⟩,⟨⟨(R Z745 u16 16),(R Z5119 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1627 u16 16) u30 30),Z6819,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u49 Z2526 49),Z7533,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4206,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1026,Z5364,Z1026,Z1026⟩,⟨Z1963,Z7109,Z1963,Z1963⟩,(R u113 Z2933 113)⟩,⟨⟨Z310,(R Z4524 u103 103),Z310,Z310⟩,⟨Z1209,Z5602,Z1209,Z1209⟩,⟨(R u108 Z2178 108),Z7314,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3306⟩,⟨⟨Z505,(R (R Z4822 u56 56) u120 120),Z505,Z505⟩,⟨(R u60 Z1417 60),(R (R Z6303 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2384 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3572⟩,⟨⟨Z883,(R Z5165 u103 103),Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6900 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z7584,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,Z5213,Z958,Z958⟩,⟨(R Z1786 u36 36),(R Z6981 u64 64),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2617 113),(R Z7677 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u100 Z180 100),Z4320,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1105,(R (R Z5439 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2001,(R (R Z7194 u16 16) u80 80),Z2001,Z2001⟩,(R Z2996 u124 124)⟩,⟨⟨Z356,(R (R (R Z4634 u56 56) u103 103) u120 120),Z356,Z356⟩,⟨(R u29 Z1266 29),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3370⟩,⟨⟨Z556,Z5057,Z556,Z556⟩,⟨(R (R Z1462 u76 76) u124 124),Z6770,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u108 Z2472 108),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4042,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,(R Z5260 u103 103),Z992,Z992⟩,⟨(R u100 Z1856 100),Z7057,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2751,(R Z7732 u64 64),Z2751,Z2751⟩⟩,⟨⟨Z262,Z4370,Z262,Z262⟩,⟨Z1140,Z5497,Z1140,Z1140⟩,⟨Z2083,Z7239,Z2083,Z2083⟩,(R u60 Z3067 60)⟩,⟨⟨Z386,(R (R Z4694 u56 56) u120 120),Z386,Z386⟩,⟨Z1347,Z5741,Z1347,Z1347⟩,⟨(R u109 Z2318 109),(R (R Z7428 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3456⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5091,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u94 (R u93 Z1533 93) 94),Z6795,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,⟨(R u113 Z2513 113),Z7510,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4160 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1008,(R (R Z5308 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1924,Z7085,Z1924,Z1924⟩,Z2787⟩,⟨⟨Z290,(R (R Z4453 u56 56) u120 120),Z290,Z290⟩,⟨Z1184,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1184,Z1184⟩,⟨(R Z2158 u44 44),(R (R Z7297 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u94 Z3204 94)⟩,⟨⟨Z459,Z4769,Z459,Z459⟩,⟨Z1394,(R Z5826 u103 103),Z1394,Z1394⟩,⟨(R u109 Z2357 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3501⟩,⟨⟨Z750,(R (R Z5134 u56 56) u120 120),Z750,Z750⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z6824,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2530 49),(R Z7563 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4224 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1030,(R (R Z5369 u56 56) u120 120),Z1030,Z1030⟩,⟨Z1969,Z7123,Z1969,Z1969⟩,(R u60 Z2950 60)⟩,⟨⟨Z325,Z4546,Z325,Z325⟩,⟨Z1218,Z5619,Z1218,Z1218⟩,⟨Z2204,Z7323,Z2204,Z2204⟩,Z3319⟩,⟨⟨(R Z509 u76 76),Z4836,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u60 Z1422 60),(R (R Z6341 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2397 45),(R (R Z7464 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3594⟩,⟨⟨Z906,(R (R Z5174 u56 56) u120 120),Z906,Z906⟩,⟨(R Z1733 u36 36),(R (R Z6932 u16 16) u80 80),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2578 49),Z7608,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3986,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,Z5220,Z967,Z967⟩,⟨(R Z1817 u103 103),Z6989,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u100 Z2670 100),Z7692,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R u1 Z195 1),Z4336,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1114,(R (R Z5450 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2039,(R (R Z7199 u16 16) u80 80),Z2039,Z2039⟩,(R u60 Z3007 60)⟩,⟨⟨Z363,(R Z4643 u103 103),Z363,Z363⟩,⟨Z1315,(R (R Z5703 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u45 Z2297 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3393⟩,⟨⟨(R Z560 u76 76),(R Z5065 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2485 u80 80),Z7491,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4130,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z996,(R Z5277 u103 103),Z996,Z996⟩,⟨(R u100 Z1860 100),(R (R Z7072 u16 16) u80 80),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2757 u56 56),(R Z7762 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z267,(R (R Z4406 u56 56) u120 120),Z267,Z267⟩,⟨Z1154,Z5515,Z1154,Z1154⟩,⟨(R u109 Z2115 109),(R Z7247 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R Z400 u80 80),(R (R Z4714 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u94 Z1351 94),(R Z5790 u103 103),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2329,(R (R Z7432 u16 16) u80 80),Z2329,Z2329⟩,Z3463⟩,⟨⟨Z689,(R (R Z5098 u56 56) u120 120),Z689,Z689⟩,⟨(R u94 Z1552 94),Z6806,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u113 Z2517 113),Z7516,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3719⟩⟩,⟨⟨⟨Z88,Z4170,Z88,Z88⟩,⟨Z1018,Z5340,Z1018,Z1018⟩,⟨Z1940,Z7093,Z1940,Z1940⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z295,Z4472,Z295,Z295⟩,⟨(R (R Z1198 u85 85) u95 95),Z5575,(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨(R u108 Z2164 108),(R (R Z7302 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u12 Z472 12),(R (R Z4780 u56 56) u120 120),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R Z1407 u89 89) u95 95),(R (R Z5843 u56 56) u120 120),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨(R u109 Z2361 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3531⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u95 95),Z5142,(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,⟨Z1650,Z6831,Z1650,Z1650⟩,⟨(R u113 Z2550 113),Z7570,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4240 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1035,Z5401,Z1035,Z1035⟩,⟨Z1974,(R Z7162 u64 64),Z1974,Z1974⟩,(R u60 Z2958 60)⟩,⟨⟨Z332,Z4596,Z332,Z332⟩,⟨Z1233,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1233,Z1233⟩,⟨(R Z2212 u44 44),(R Z7391 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3327⟩,⟨⟨(R u12 Z513 12),(R Z4851 u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u60 Z1426 60),(R Z6625 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7474 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3615⟩,⟨⟨Z922,(R (R Z5183 u56 56) u120 120),Z922,Z922⟩,⟨Z1737,(R (R Z6936 u16 16) u80 80),Z1737,Z1737⟩,⟨(R u49 Z2589 49),Z7633,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,(R (R Z5231 u56 56) u120 120),Z983,Z983⟩,⟨(R u100 Z1848 100),Z7028,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2708 113),Z7706,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4346,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1132 94),(R (R Z5460 u56 56) u120 120),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R (R Z2053 u36 36) u56 56),Z7212,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,Z3041⟩,⟨⟨Z372,(R (R Z4660 u56 56) u120 120),Z372,Z372⟩,⟨Z1327,(R Z5725 u103 103),Z1327,Z1327⟩,⟨(R u45 Z2302 45),(R (R Z7419 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3432⟩,⟨⟨(R u12 Z567 12),Z5075,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1477 29),(R (R Z6787 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),(R Z7500 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4140,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1000,(R Z5286 u103 103),Z1000,Z1000⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z7077 u16 16) u80 80),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2779,Z7808,Z2779,Z2779⟩⟩,⟨⟨Z277,Z4427,Z277,Z277⟩,⟨Z1161,(R Z5534 u103 103),Z1161,Z1161⟩,⟨(R u109 Z2128 109),Z7280,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z404 u80 80),Z4756,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1365,Z5800,Z1365,Z1365⟩,⟨(R u45 Z2333 45),(R (R Z7436 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3488⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5109,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u29 Z1564 29),Z6812,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,Z7520,Z2522,Z2522⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4182,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1022,Z5350,Z1022,Z1022⟩,⟨Z1949,Z7103,Z1949,Z1949⟩,(R u127 Z2831 127)⟩,⟨⟨Z299,Z4506,Z299,Z299⟩,⟨Z1203,Z5589,Z1203,Z1203⟩,⟨(R u108 Z2174 108),Z7307,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨Z484,(R (R Z4795 u56 56) u120 120),Z484,Z484⟩,⟨(R (R Z1412 u89 89) u95 95),(R (R Z5864 u56 56) u120 120),(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R u109 Z2365 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3542⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5158,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6869,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7577 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3800⟩⟩,⟨⟨⟨Z141,Z4258,Z141,Z141⟩,⟨Z1039,Z5419,Z1039,Z1039⟩,⟨Z1983,(R Z7172 u64 64),Z1983,Z1983⟩,Z2965⟩,⟨⟨Z347,(R (R Z4606 u56 56) u120 120),Z347,Z347⟩,⟨Z1244,(R (R Z5639 u56 56) u120 120),Z1244,Z1244⟩,⟨(R u108 Z2222 108),(R (R Z7401 u16 16) u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3337⟩,⟨⟨(R u12 Z519 12),(R (R Z4872 u56 56) u120 120),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1430 12),Z6736,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3619⟩,⟨⟨Z930,Z5196,Z930,Z930⟩,⟨(R u100 Z1752 100),(R (R Z6941 u16 16) u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2603 113),Z7638,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3864⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28198 ok28198)
