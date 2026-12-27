import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s14389 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 8707529812508821061644) (lf 548871) (lf 548871)) (lf 7969930299079227113608) (lf 69827109511255) (lf 100060658950198)) (node (lf 122889) (lf 135804116066455) (lf 3359007) (lf 1135024766928781398)) (node (lf 15637717129) (lf 17114587351) (lf 3187075) (lf 105565196386356)) (node (lf 1581213) (lf 7449976939) (lf 17046986878) (lf 138555109113976))) (node (node (node (lf 4630683653) (lf 7969885229540465754124) (lf 4630683653) (lf 4630683653)) (lf 100949364644900102929465358) (lf 9150697582724241866934) (lf 1116998268757762112)) (node (lf 10256632915856606773254) (lf 123709622509769) (lf 3440961) (lf 10469605404)) (node (lf 3154436111) (lf 15101272273) (lf 13087506460) (lf 136351656640566)) (node (lf 8523341855) (lf 9298240007368016167084) (lf 1144021518205829148) (lf 8264952088618760306734))) (node (node (node (lf 11208351879) (lf 127552879132686) (lf 11208351879) (lf 11208351879)) (lf 7584096337) (lf 2072701) (lf 136352529055820)) (node (lf 10671546511) (lf 122060556353738) (lf 3424597) (lf 117658348077086)) (node (lf 64325255864357) (lf 8929278100447367282850) (lf 12885426211) (lf 138551887888456)) (node (lf 1026930679425286276) (lf 140203907735727) (lf 810742501865848876) (lf 1144019866924728384))) (node (node (node (lf 94568470126730) (lf 134153572876356) (lf 94568470126730) (lf 94568470126730)) (lf 121510330671253) (lf 3416479) (lf 138551552344142)) (node (lf 1351843) (lf 16980353181) (lf 3514795) (lf 138550008840236)) (node (lf 35737953558581) (lf 7986864231) (lf 14228676692) (lf 117661971955796)) (node (lf 48933703852103) (lf 68727597867061) (lf 1008901980485607470) (lf 7305577260705321746440)))) (node (node (node (node (lf 1335429) (lf 7231871351402665394188) (lf 1335429) (lf 1335429)) (lf 59928820162629) (lf 69826975162455) (lf 963870381587324982)) (node (lf 663561) (lf 9076798002144061472918) (lf 3522847) (lf 1135043456478969976)) (node (lf 127554490237064) (lf 12986944728738600517712) (lf 3416479) (lf 123157382692916)) (node (lf 2072757) (lf 68726792478797) (lf 774708756574732316) (lf 8264925057125391384604))) (node (node (node (lf 13221568645) (lf 7969930265536739541004) (lf 13221568645) (lf 13221568645)) (lf 53331750412365) (lf 66528440164409) (lf 1135017065582231619)) (node (lf 963870385950048390) (lf 136904298930389) (lf 3195205) (lf 131951865233436)) (node (lf 15973343374) (lf 106994141370981130044981282) (lf 11544059948) (lf 12885524544)) (node (lf 565315) (lf 1957999) (lf 900827138461597726) (lf 8855446057362144362542))) (node (node (node (lf 13356032135) (lf 7674737328758622568468) (lf 13356032135) (lf 13356032135)) (lf 1728595) (lf 139104597410012) (lf 139651063988300)) (node (lf 15100797085) (lf 6510321693) (lf 3359067) (lf 138549069316126)) (node (lf 1098979476296204436) (lf 7852630117) (lf 13423108168) (lf 15033172044)) (node (lf 47834058006599) (lf 132507192107217) (lf 954857689941966892) (lf 1144030862041055310))) (node (node (node (lf 5301854223) (lf 118761215164496) (lf 5301854223) (lf 5301854223)) (lf 9002984002601856041108) (lf 3547567) (lf 1080980471888609364)) (node (lf 15369347237) (lf 6510338127) (lf 3228003) (lf 105564793733166)) (node (lf 12416639157) (lf 16040911047) (lf 15033172035) (lf 123159664394326)) (node (lf 57729259986953) (lf 136905641320661) (lf 864790088998453300) (lf 118756383326216)))) (node (node (node (node (lf 1597575) (lf 91268860657676) (lf 1597575) (lf 1597575)) (lf 100344827939109294114947140) (lf 140204444672243) (lf 1144014371850010678)) (node (lf 117108525670547) (lf 66526426882133) (lf 3326251) (lf 1144052856904466556)) (node (lf 90068884478223274941366282) (lf 1585320401457315920) (lf 3359103) (lf 139650057355316)) (node (lf 4362592311) (lf 62129722466349) (lf 85767007789084) (lf 774706002561171486))) (node (node (node (lf 2617368583) (lf 8707836057283482812428) (lf 2617368583) (lf 2617368583)) (lf 62128917192783) (lf 1121531563521933496) (lf 5235114051)) (node (lf 10478164980977407000588) (lf 778333) (lf 3391821) (lf 94568603549726)) (node (lf 532527) (lf 1876163) (lf 11677491246) (lf 123158187999296)) (node (lf 1614019) (lf 69826438324303) (lf 963857187447791646) (lf 8264961099116549947444))) (node (node (node (lf 2885804043) (lf 101166076067876) (lf 2885804043) (lf 2885804043)) (lf 64327135158293) (lf 115457101795695841518534718) (lf 117653516173379)) (node (lf 15033680028) (lf 8389369933) (lf 3490139) (lf 100067101294636)) (node (lf 93696104730989123407855654) (lf 15906676933) (lf 1335372) (lf 17046683724)) (node (lf 1035937878814244998) (lf 132507124990160) (lf 1116987276527599660) (lf 14496522328))) (node (node (lf 96217938911367) (lf 48934106488855) (lf 3293449) (lf 1135023662652096579)) (node (lf 12282355879) (lf 8523604055) (lf 3309929) (lf 116559910174766)) (node (lf 16711622837) (lf 15503777959) (lf 16107724912) (lf 139652339056726)) (node (lf 48933166948361) (lf 136905641205973) (lf 954862087988478004) (lf 7231763265011608305676)))) (node (node (node (node (lf 1597587) (lf 7969876222341210996748) (lf 1597587) (lf 1597587)) (lf 44535523106831) (lf 136905775308983) (lf 954870336271843392)) (node (lf 954848892909928580) (lf 66526963769429) (lf 3391803) (lf 98966515908636)) (node (lf 7315234829) (lf 15101321425) (lf 3506559) (lf 116560447045686)) (node (lf 4228309023) (lf 139104396091621) (lf 1080971123422527516) (lf 7379562415175108132908))) (node (node (node (lf 9597689991) (lf 134149814779916) (lf 9597689991) (lf 9597689991)) (lf 62128917192781) (lf 1024123) (lf 123156241842252)) (node (lf 14832345229) (lf 104576584825608356753915930) (lf 3359055) (lf 105563719991326)) (node (lf 3691421747) (lf 1925315) (lf 13087703092) (lf 139650862661696)) (node (lf 46734412161093) (lf 140203907735787) (lf 1134993975838007326) (lf 9371954894725486215220))) (node (node (node (lf 5167751181) (lf 134152767569976) (lf 5167751181) (lf 5167751181)) (lf 64327135043605) (lf 17114710238) (lf 131954482479182)) (node (lf 303139) (lf 16980386013) (lf 3408225) (lf 117659287601196)) (node (lf 135252279746726) (lf 15369543845) (lf 639043) (lf 16107044942)) (node (lf 44535120453701) (lf 135256306770130) (lf 107214061273134) (lf 76974940848136))) (node (node (lf 95668115988614) (lf 103367511432038939215151126) (lf 3391773) (lf 1117010366271782998)) (node (lf 11208532105) (lf 8523603999) (lf 3252619) (lf 136351119769646)) (node (lf 1007679) (lf 136905372803273) (lf 16644595832) (lf 139653010145376)) (node (lf 119311039013001) (lf 9298276040563618513108) (lf 1008913530995081268) (lf 8707502790911056789516))))) (node (node (node (node (node (lf 548883) (lf 6125057699778824273932) (lf 548883) (lf 548883)) (lf 5302231115) (lf 69827109511223) (lf 100060793167926)) (node (lf 663567) (lf 9076798002144061571270) (lf 3408159) (lf 1135030259721961539)) (node (lf 15637880969) (lf 14967038111) (lf 3219847) (lf 12080218164)) (node (lf 2072769) (lf 16040960235) (lf 17046683715) (lf 139654620758136))) (node (node (node (lf 4630814725) (lf 8560181039900245147660) (lf 4630814725) (lf 4630814725)) (lf 100949364644899552838074382) (lf 2039929) (lf 109956397858883)) (node (lf 100615985488019) (lf 136904298930391) (lf 3506497) (lf 10469621788)) (node (lf 131403384938639) (lf 1013431976714764496) (lf 10940039198) (lf 138550679928886)) (node (lf 1581121) (lf 1080994218402152620) (lf 783713201077731358) (lf 7379562416274619760686))) (node (node (node (lf 13355835527) (lf 134149948997646) (lf 13355835527) (lf 13355835527)) (lf 132506252353737) (lf 14020088513050675347548) (lf 138546787221571)) (node (lf 14966579343) (lf 6510321749) (lf 3359063) (lf 123155906297886)) (node (lf 64325255864341) (lf 7315726437) (lf 12886237248) (lf 639052)) (node (lf 8412670170696942895236) (lf 140203773452463) (lf 864785697394393132) (lf 954873077803106376))) (node (node (node (lf 94568470126724) (lf 114362497499206) (lf 94568470126724) (lf 94568470126724)) (lf 9003002018649834406084) (lf 3449251) (lf 139646433083459)) (node (lf 1368227) (lf 1135030266232471708) (lf 3539297) (lf 139649520484396)) (node (lf 66524279136309) (lf 7986798663) (lf 14362001475) (lf 123159530176596)) (node (lf 44535120453641) (lf 66528305913909) (lf 1116999921649516590) (lf 7674512142180183867400)))) (node (node (node (node (lf 1597573) (lf 7305658327697637818380) (lf 1597573) (lf 1597573)) (lf 44535388872717) (lf 69826975162423) (lf 1116992774085738550)) (node (lf 1225023080049508360) (lf 9076798001593970114710) (lf 3195173) (lf 1135043458626453624)) (node (lf 127555698213000) (lf 12986944728738600517712) (lf 3441021) (lf 131953475846196)) (node (lf 1417373) (lf 68726792478765) (lf 819740898585133084) (lf 8264952078723155656732))) (node (node (node (lf 13221798021) (lf 8707800028486463782924) (lf 13221798021) (lf 13221798021)) (lf 62127843434573) (lf 66528305946681) (lf 1135017070347386952)) (node (lf 237595) (lf 136903762026697) (lf 3342661) (lf 136349911810076)) (node (lf 130853629116558) (lf 1892581) (lf 11543273516) (lf 12885540928)) (node (lf 581699) (lf 69826572574799) (lf 107212987531294) (lf 9150593962542034059310))) (node (node (node (lf 1122313) (lf 114359142055956) (lf 1122313) (lf 1122313)) (lf 5839167571) (lf 14093884496544902529118) (lf 116553870327875)) (node (lf 15101075615) (lf 6241820749) (lf 3391835) (lf 139648580960286)) (node (lf 1499191) (lf 6778560549) (lf 13422362691) (lf 16107044940)) (node (lf 98531217785703672605851654) (lf 132507192074449) (lf 963864889196724268) (lf 1144031961552699470))) (node (node (node (lf 5301985295) (lf 129756331606096) (lf 5301985295) (lf 5301985295)) (lf 9003002017000365523092) (lf 3383707) (lf 1117009266760155220)) (node (lf 8412526040113556504708) (lf 8523620447) (lf 3342691) (lf 109962840309806)) (node (lf 12953526455) (lf 16040911015) (lf 15033983072) (lf 131955757547606)) (node (lf 48933703852101) (lf 139104664576213) (lf 900827139937992756) (lf 5460875833932270125068)))) (node (node (node (node (lf 1335435) (lf 8707691942095406694412) (lf 1335435) (lf 1335435)) (lf 100344237589254090412032012) (lf 140204444672231) (lf 105558217089088)) (node (lf 117108525670533) (lf 53332287348809) (lf 3457325) (lf 86871887822876)) (node (lf 1417261) (lf 1585320401323098192) (lf 3383707) (lf 105565330604086)) (node (lf 4362592303) (lf 68726792233005) (lf 107212853313564) (lf 8264925065921484406828))) (node (node (node (lf 4764852231) (lf 118756651761676) (lf 4764852231) (lf 4764852231)) (lf 6510223439) (lf 9187586568371679461560) (lf 13086867532)) (node (lf 1279072873654468628) (lf 761939) (lf 3457357) (lf 95668115193886)) (node (lf 532525) (lf 1876131) (lf 13087653934) (lf 131954281152576)) (node (lf 1630403) (lf 69826438291535) (lf 1080971123556745246) (lf 954862082686828596))) (node (node (node (lf 1155085) (lf 114360215797796) (lf 1155085) (lf 1155085)) (lf 64327403610181) (lf 140204243271902) (lf 117660831105102)) (node (lf 123158188507292) (lf 6241755165) (lf 3539291) (lf 105564659515436)) (node (lf 135802102669463) (lf 15906676901) (lf 622659) (lf 14227767374)) (node (lf 8486466154191170060422) (lf 132507124957392) (lf 1135001675037114412) (lf 5239505895649074839560))) (node (node (lf 86871016292486) (lf 65426915254295) (lf 3457297) (lf 1135023667417153620)) (node (lf 15503581351) (lf 6376054815) (lf 3211631) (lf 117659421818926)) (node (lf 16711688377) (lf 13282160193960349040712) (lf 16643981347) (lf 131956428636256)) (node (lf 57729259970569) (lf 136905641074869) (lf 954862082686738484) (lf 7305550241306580729868)))) (node (node (node (node (lf 7158066364012550996100) (lf 8560172032700990390284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 100949364644900102929465414) (lf 140204310192311) (lf 963875879145463872)) (node (lf 954862087049461892) (lf 123709622509781) (lf 3350935) (lf 100066027552796)) (node (lf 11068532857727317475340) (lf 123709890961617) (lf 3539327) (lf 117659958689846)) (node (lf 8523341879) (lf 132507057823917) (lf 1134992876326379548) (lf 900814488574951468))) (node (node (node (lf 10134560903) (lf 8781587005880947834894) (lf 10134560903) (lf 10134560903)) (lf 6510223437) (lf 1040507) (lf 123158389325900)) (node (lf 1302559) (lf 1827037) (lf 3408207) (lf 10603823134)) (node (lf 1482805) (lf 1925283) (lf 12215148598) (lf 13422395464)) (node (lf 97926681115941660810297348) (lf 132507192090799) (lf 1135014319085289502) (lf 954863182198456374))) (node (node (node (lf 42334217805837) (lf 108864805060676) (lf 42334217805837) (lf 42334217805837)) (lf 102762974726248130400632900) (lf 140204243271902) (lf 136347495546947)) (node (lf 319523) (lf 15101304989) (lf 3440993) (lf 123156845821996)) (node (lf 135252279746710) (lf 9003074085041038983332) (lf 1597518) (lf 16643981390)) (node (lf 48933166964805) (lf 2007157) (lf 107214061289518) (lf 7674485120582419595272))) (node (node (lf 783713206178758790) (lf 119311441748167) (lf 3473693) (lf 1117010368419266646)) (node (lf 15637733541) (lf 15101321431) (lf 3309943) (lf 138550143057966)) (node (lf 11585104751532353863706) (lf 16712081641) (lf 16912769148) (lf 136355548954736)) (node (lf 128107132035209) (lf 9298276040563618513076) (lf 1116991674574110772) (lf 78074720927756))))) (node (node (node (node (node (lf 1106053) (lf 8707601870102859120652) (lf 1106053) (lf 1106053)) (lf 128656485138570) (lf 66528440148023) (lf 954863182198366262)) (node (lf 106505) (lf 9076798002144061571222) (lf 3473695) (lf 1135039055815114819)) (node (lf 101166211170440) (lf 17114587295) (lf 3375485) (lf 12080234548)) (node (lf 1482925) (lf 16040943819) (lf 17047249022) (lf 139654889193596))) (node (node (node (lf 9463472261) (lf 8707754992490189996044) (lf 9463472261) (lf 9463472261)) (lf 1712209) (lf 66528440393817) (lf 109964249645128)) (node (lf 100615985488007) (lf 136903762043081) (lf 3522881) (lf 117658213859356)) (node (lf 11745411214) (lf 843843) (lf 10603749406) (lf 139650191573046)) (node (lf 175926223028280) (lf 1135039063399415980) (lf 878300893987373086) (lf 9298113871936450363438))) (node (node (node (lf 11208417415) (lf 7305793440084505690132) (lf 11208417415) (lf 11208417415)) (lf 15034097864) (lf 1711436586065756252) (lf 138551552344140)) (node (lf 122056462221454) (lf 6510321741) (lf 3408215) (lf 131951999451166)) (node (lf 64324987297813) (lf 7047258181) (lf 12885450816) (lf 14227767372)) (node (lf 1026937276495052932) (lf 1144046262788374758) (lf 900814488306286627) (lf 139646433083468))) (node (node (node (lf 1171471) (lf 118760544075846) (lf 1171471) (lf 1171471)) (lf 8117540287063797563540) (lf 3482023) (lf 139651063988302)) (node (lf 10773348923200854310916) (lf 1826911) (lf 3162467) (lf 98967723868206)) (node (lf 66524816023607) (lf 6912794663) (lf 14362894422) (lf 136353669906516)) (node (lf 57730333745223) (lf 68727329300533) (lf 1135002771931029550) (lf 107761266884616)))) (node (node (node (node (lf 1138823) (lf 7969741114352389636108) (lf 1138823) (lf 1138823)) (lf 59928820162573) (lf 69826975031351) (lf 1135007172595253302)) (node (lf 1220629) (lf 1777753) (lf 3326245) (lf 1144050655733727352)) (node (lf 127555698196616) (lf 1585320401457348696) (lf 3506557) (lf 136351522422836)) (node (lf 2072749) (lf 68727060930637) (lf 864776894858919964) (lf 1134992876326453276))) (node (node (node (lf 2617319431) (lf 114358605185036) (lf 2617319431) (lf 2617319431)) (lf 5436465229) (lf 13872496543863466033208) (lf 1144024264971190339)) (node (lf 253979) (lf 136904298930377) (lf 3162439) (lf 138548935098396)) (node (lf 4362461229) (lf 1925349) (lf 13087637548) (lf 116561118134336)) (node (lf 614467) (lf 69826572574767) (lf 107212987547678) (lf 9298167915131978907694))) (node (node (node (lf 1188989884648439812) (lf 134150351650836) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 14430150867) (lf 14093884496544902398014) (lf 116561319460942)) (node (lf 15101075613) (lf 8389369941) (lf 3440987) (lf 95669054717996)) (node (lf 65424767508503) (lf 15906709733) (lf 13423370312) (lf 16643981388)) (node (lf 98531217821732469624815622) (lf 132507124990184) (lf 1008900885470511148) (lf 9372081013107238862932))) (node (node (node (lf 43433863667727) (lf 130855843250256) (lf 43433863667727) (lf 43433863667727)) (lf 9003002018649834291348) (lf 3178761) (lf 1117009268907638868)) (node (lf 1368103) (lf 6510338079) (lf 3178857) (lf 11677564974)) (node (lf 136902151184567) (lf 16577781959) (lf 16107462768) (lf 136353804124246)) (node (lf 44535120437257) (lf 139104933028053) (lf 98961147322420) (lf 5534662810227242549260)))) (node (node (node (node (lf 1597579) (lf 7305793435686459179020) (lf 1597579) (lf 1597579)) (lf 100344827939109294114947084) (lf 140204444672215) (lf 105558351306816)) (node (lf 117110136348821) (lf 66526963769431) (lf 3424567) (lf 94568469331996)) (node (lf 3020201997) (lf 123710025179345) (lf 3408255) (lf 12214435894)) (node (lf 4362592287) (lf 139104396091627) (lf 85767142006812) (lf 810742496161595436))) (node (node (node (lf 4764917767) (lf 127552744914956) (lf 4764917767) (lf 4764917767)) (lf 7583965263) (lf 1121531562716496056) (lf 116559171977292)) (node (lf 1279072873654468620) (lf 761931) (lf 3490125) (lf 98966650126366)) (node (lf 925741) (lf 1892547) (lf 12080930868) (lf 136352327729216)) (node (lf 1663171) (lf 69826438094895) (lf 1116979577060089886) (lf 1008905279020580916))) (node (node (node (lf 3020136461) (lf 134151425392676) (lf 3020136461) (lf 3020136461)) (lf 48933972254741) (lf 17114775790) (lf 123158389325902)) (node (lf 15033958558) (lf 8389369885) (lf 3318163) (lf 11543347244)) (node (lf 135801968320663) (lf 16443547845) (lf 1597516) (lf 14362001486)) (node (lf 1035945575395639430) (lf 132506990739664) (lf 1144008874291871788) (lf 7674476113383164837896))) (node (node (lf 95667109314694) (lf 103367511432038939215151174) (lf 3293463) (lf 1008923970718318659)) (node (lf 8486322024707295297670) (lf 8523604047) (lf 3244399) (lf 123156980039726)) (node (lf 1116998273120780468) (lf 13282196222757368004680) (lf 16644333688) (lf 136354475212896)) (node (lf 57730333745161) (lf 139104664461525) (lf 963869287243235380) (lf 7674485122781442850828)))) (node (node (node (node (lf 4630585349) (lf 8707745985290935238668) (lf 4630585349) (lf 4630585349)) (lf 100948774286038799349235726) (lf 9372063017957968363734) (lf 1080969474624847936)) (node (lf 1237015) (lf 119311441764553) (lf 3375425) (lf 105563585773596)) (node (lf 129753983254668) (lf 15101305049) (lf 10940022812) (lf 123157516910646)) (node (lf 4228243487) (lf 139104396091565) (lf 1135014318951071772) (lf 900814488709169196))) (node (node (node (lf 11208302727) (lf 114358739402766) (lf 11208302727) (lf 11208302727)) (lf 7583965261) (lf 1007731) (lf 131948912148547)) (node (lf 10551960982613777399830) (lf 1810643) (lf 3457359) (lf 10603839518)) (node (lf 64324987412517) (lf 1990851) (lf 12214362166) (lf 116561655005256)) (node (lf 125908377215173) (lf 140203907735783) (lf 1144001175226966046) (lf 105558351380544))) (node (node (node (lf 774704907278172292) (lf 114362363281476) (lf 774704907278172292) (lf 774704907278172292)) (lf 119311307530437) (lf 3187075) (lf 136352529055822)) (node (lf 352291) (lf 16980353237) (lf 3473761) (lf 131952938975276)) (node (lf 1107986675685179542) (lf 7047274567) (lf 14228414548) (lf 16912449614)) (node (lf 57729259987013) (lf 68727329415221) (lf 954870335063883822) (lf 7969633025762309292040))) (node (node (lf 122893) (lf 122610110881991) (lf 3490077) (lf 1135024764781297750)) (node (lf 15637880999) (lf 17114603743) (lf 3424633) (lf 139649654702126)) (node (lf 1581237) (lf 16175145161) (lf 16912449603) (lf 138554572243056)) (node (lf 128107668906121) (lf 9298262528114529304756) (lf 1135006073083625524) (lf 7231790286609372577804))))) (node (node (node (node (node (lf 1138821) (lf 90169349013516) (lf 1138821) (lf 1138821)) (lf 59928551710733) (lf 69826975260759) (lf 963870386754863158)) (node (lf 663565) (lf 9076770979996205891734) (lf 3490079) (lf 1135039060579942512)) (node (lf 127555698213028) (lf 1843297) (lf 3391869) (lf 117659824472116)) (node (lf 1482909) (lf 1941613) (lf 711654507528044572) (lf 7379472334386467536924))) (node (node (node (lf 11074084997) (lf 108861046964236) (lf 11074084997) (lf 11074084997)) (lf 44535523156041) (lf 66528440393785) (lf 954873085252239432)) (node (lf 118209782210711) (lf 123709622493385) (lf 3547567) (lf 123155772080156)) (node (lf 15973343398) (lf 942147) (lf 13087522846) (lf 109964048269376)) (node (lf 1581241) (lf 1135039063399366828) (lf 900806791725080606) (lf 8265105211006091182126))) (node (node (node (lf 13355901063) (lf 7674728321559367811092) (lf 13355901063) (lf 13355901063)) (lf 16107962577) (lf 1711436586065690716) (lf 139648916504652)) (node (lf 12953313437) (lf 8389402717) (lf 3424599) (lf 136350046027806)) (node (lf 16443187381) (lf 7047258149) (lf 13087801408) (lf 14362001484)) (node (lf 1630279) (lf 1974385) (lf 94568939372588) (lf 1135023662652096590))) (node (node (node (lf 3154370575) (lf 130855172161606) (lf 3154370575) (lf 3154370575)) (lf 9003002018649834406036) (lf 3514795) (lf 1008922877850550356)) (node (lf 10773348927598900822020) (lf 6510338135) (lf 3195235) (lf 100067235512366)) (node (lf 66524816023605) (lf 16577847527) (lf 15033172003) (lf 138552693194836)) (node (lf 48933166964745) (lf 68727329169461) (lf 1135014320159031342) (lf 108860778528776)))) (node (node (node (node (lf 1335431) (lf 8707610877302113878028) (lf 1335431) (lf 1335431)) (lf 59928551661581) (lf 113039213253971786519593014) (lf 1135014320695902262)) (node (lf 46732801187861) (lf 53332287348821) (lf 3162407) (lf 1144052854756982908)) (node (lf 3154485291) (lf 1585320401457348688) (lf 3539325) (lf 138550545711156)) (node (lf 2072733) (lf 68727060930605) (lf 900827138327379996) (lf 1144000075715411996))) (node (node (node (lf 4764803079) (lf 8560262104693537964044) (lf 4764803079) (lf 4764803079)) (lf 5436465225) (lf 1121531563521933528) (lf 1144024269602144328)) (node (lf 1286173) (lf 1117015867454570696) (lf 3375437) (lf 139648446742556)) (node (lf 385069) (lf 1990885) (lf 11678277678) (lf 117660629778496)) (node (lf 680003) (lf 62129856700463) (lf 954870333990141982) (lf 9371954891426951331886))) (node (node (node (lf 109960357789828) (lf 9076626836764408348708) (lf 109960357789828) (lf 109960357789828)) (lf 1744981) (lf 14093884496544365527102) (lf 117658683621454)) (node (lf 12886196380) (lf 6241820701) (lf 3473755) (lf 98967589650476)) (node (lf 65424633258007) (lf 15638241477) (lf 622627) (lf 16912449612)) (node (lf 1035945575462789314) (lf 1085498367919587536) (lf 1080958479508570156) (lf 13288562758))) (node (node (lf 96217938911371) (lf 1761367) (lf 3211529) (lf 1135023665269669972)) (node (lf 10847144907794593103878) (lf 6376054863) (lf 3211625) (lf 11677581358)) (node (lf 16711622839) (lf 16577781927) (lf 16107044931) (lf 138552827412566)) (node (lf 57730333745221) (lf 139104933028021) (lf 107214463942708) (lf 6051171644292049518604)))) (node (node (node (node (lf 1335443) (lf 7674728317161321299980) (lf 1335443) (lf 1335443)) (lf 61028331806791) (lf 140204444672183) (lf 954868679756505152)) (node (lf 810733704834072708) (lf 66526426882121) (lf 3359035) (lf 95667980976156)) (node (lf 7315234853) (lf 15101321433) (lf 3473791) (lf 12214452278)) (node (lf 8523358271) (lf 132507057873069) (lf 107212853329948) (lf 8264952087519248678956))) (node (node (node (lf 4765048839) (lf 129751768203276) (lf 4765048839) (lf 4765048839)) (lf 5436448841) (lf 1121530463204868280) (lf 116561319460940)) (node (lf 14832345237) (lf 680011) (lf 3539277) (lf 100066161770526)) (node (lf 925761) (lf 1892515) (lf 12080144436) (lf 138551351017536)) (node (lf 1728707) (lf 110620845065368920025317422) (lf 1116999920575774750) (lf 9150593965840568942644))) (node (node (node (lf 5167620109) (lf 114361557975096) (lf 5167620109) (lf 5167620109)) (lf 64327403610133) (lf 17114775774) (lf 131948912164931)) (node (lf 15033958556) (lf 15101305045) (lf 3375457) (lf 11543363628)) (node (lf 101167352037526) (lf 16443547813) (lf 1335374) (lf 15033172046)) (node (lf 1646665) (lf 7986913395) (lf 810743601377476654) (lf 7969624018563054534664))) (node (node (lf 95668115988618) (lf 103366625961301253300994070) (lf 3375389) (lf 1080981565829988419)) (node (lf 12416508069) (lf 6375989279) (lf 3482023) (lf 131953073193006)) (node (lf 516123) (lf 136905372803301) (lf 16643981379) (lf 138553498501216)) (node (lf 128106595131529) (lf 139104664330421) (lf 963869282075697204) (lf 7969633027961332547596)))) (node (node (node (node (lf 2483200005) (lf 107761535320076) (lf 2483200005) (lf 2483200005)) (lf 100949364581849158054887438) (lf 9372063017957968363702) (lf 1080969471201927232)) (node (lf 47832447049751) (lf 136903762043093) (lf 3408193) (lf 109961632350236)) (node (lf 1433647) (lf 15101305041) (lf 10469531676) (lf 131953610063926)) (node (lf 8523341871) (lf 1135039063399416036) (lf 1144000075715338268) (lf 954857684640317484))) (node (node (node (lf 13355786375) (lf 118756785979406) (lf 13355786375) (lf 13355786375)) (lf 6510223433) (lf 1007723) (lf 131954482479180)) (node (lf 10551960982613777399822) (lf 1827027) (lf 3391829) (lf 116558836432926)) (node (lf 31339638464533) (lf 1990819) (lf 13087719478) (lf 123158724870216)) (node (lf 954873085387358340) (lf 132507192058031) (lf 783720904101576748) (lf 954868679756595264))) (node (node (node (lf 85771370446980) (lf 118760409858116) (lf 85771370446980) (lf 85771370446980)) (lf 117112149942421) (lf 3350935) (lf 138546787237955)) (node (lf 417827) (lf 14832803997) (lf 3490145) (lf 136350985551916)) (node (lf 1515577) (lf 7047274535) (lf 14227767363) (lf 17046683726)) (node (lf 40136939708425) (lf 68727597867093) (lf 963865983540813870) (lf 7231790284410349322248))) (node (node (lf 5435940877) (lf 135804250415303) (lf 3522845) (lf 1135024762163740739)) (node (lf 15637733513) (lf 15101321375) (lf 3449251) (lf 100067638165556)) (node (lf 1581229) (lf 16712016073) (lf 16913031292) (lf 139654083887216)) (node (lf 8560262142083443769540) (lf 2023543) (lf 1144013272338382900) (lf 7674512144379207122956))))))
set_option maxRecDepth 524288 in
private def p14389 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x37408844f785f213da237c19b08dd0f0e16688b8869f07dc1a740f3878603cc09348d5858a08e418744a185a6128227bc1a1089912a6078815688df0bc427b446d85fa115a22ec2f910ee144405e814d08990d2e169834a85670bac186427985da0a5404f827906220acc46a443f85ce0b24186443d8782018a140c30d050211321bac2d501690dc618380d48697015c05a429188260dc20aac30500c6115c1de8370809b00741a2835d009a0dd4237846d095222d40aa829101dd09c621e843f08b9036e13880da8047008c1a580e4912f225c22348eb85f202fa474c34306e5239e16a844691cb11fc287844691c7105414140ef805e03ba46bc2ed11ad23860ca81a48943016c05a4495892a12821ccc2eb087602ac1648490872b0e641ca834091bf0b24469413d833604f2449c2c911a6224c18648dd84660ba446dc2c911a62366449830e91af02fc46ac0930619234e02a80b491a303c409548cf882a0c0422b48cd81e20572465c3c108b123260788126918f0b1c25348c583420be422742cb85960f9c23f850f117d230e1688446914f019445348c1882e115a09ec2eb027922fe1c982d10885134e16884d2842b080c10a48bd8752113a1cbc39b072e0d02458c2f1116122ee0cb844c91730f9c22248b78a22113a458c401089922b610182208613143425a83089153145c11048a38342113444cc873017d221e17a82030a2521fe1da844e907721e42534513889e12f4110450b859a0f7c222450985ea13d2281c3df094913f6015881c89f3222c222446388c6096a27bc40d089913d60cd813d8806113208dc13d0235126e24d821285970b2c02d808f016112b624d80b08957085424dc4b308f5123e24d850c824b03c40924471809a12b4077425f8082097a22fc30508ad09f602181d084f709f413d82c086d71204277837281b3008c1a5836b027e12ac22f80d886d709540aa403786ca00dc247847101b5097e091836b114100d601a825e89d70c3424884d889d30c1c068434f80520d3c0e044e189120ae226fc3050189008626f8345004213bc254815483970d740e544df868a0dca1bac1e906e9135607188a289a710e445441cd845222c2073c899113d02ce05580b2817f02b405f40d981b2039a05ac0ab016902c605580b0817b02b405e40ef8356073206dc0db01dd114621d8450889b10ec226444b8876112a268c43910fd129e21c8886888b10e422244478872111a227c43b089d1226253848888ff129c23f449989c2126225ac4e109bd126e27084b48223126c088447589aa11d2259c4f7096511ce27b847289231424248417b8a1205ea258c5090961132628984c8865313ac19444cf89d20ca215cc4d30571133626682b88997133c15c44c989920ae224cc4d10571124626582b882f712640bd4111892204420eac1b503a913ce17b88ac840b06d410240eb81c203aa0dfc1b1037d07160d881c483a706cc0e941c183620702015c1b1005513c61268282807f00fc0e8c36903a112fe05d80d484e313f41b942618a1212fa12fc1ab04e106ee130825e82ab06a40dd40f5808a038c0aa80f484e309c40e644e7876e0ca4279850309cd0db6175836c892f13e427a42bd8052013a136c513092e05ea134c269057a09b20e1c1b1038511c608f80748187030c039437188220d02144c47909050a1e14382bf051101260248370874f0934142437586ea00bc278804d09aa11c20e7c1b3039d0e961d3832d0749124e27b84928a0f141c3ac822d0e95141e11e82350e850dd61ae837482a705540a9810684bf097c16043af846a01ac1d7883a81eb0dbc07a44ff871a21aa24ac4ff0929072e0d581ca8a0306ac01b81cc89fb123c27644ad895a140423644c184b6142c231c4ff09811186283846109b20c32216c50b085a118c27e48b58a0212b2072c0d901c922ce01d804e9163080c162821280c70c1422c406180c2001c03148af8602106c22b48ad815a067403680be9157104422b48a98726111a246c4df09c2128a245c2fd08b10e161d5886c83ab0e141024047808e07521ecc41108ae0afc1ec436d861e113c140c51109ad07560d9828106da07521acc18101a100ae1ac802b03811206281848a88bf117c24641d1836607421b8c1b306e1024e0498480914f0ea409448a5843a145e232848488d711ac24044438872110a25ec5170979228e07a836b06de116a1b8c37103a1228607180f4913f1ae4064869c913b02bc06b40938a26135a048c0930122006a44dc1b303a9226606580cd0d25225e448830e8973144c25c44a98a0612a244ac4d70987144c261489388f21362232c465097911ae23584d7061d224643c84d8898f118c263488f8d961ce406386ae911b119c286488b8a221412252c4390949222621c82d5110f0f84222488590ea0692441c49f08f3142423c4881836a06dc160487f85aa0e3c223487d81560b54059487590f2127a252c2d50889123e280848e80f301a443a407780ee003403c446988d21292272c43b05ea113a22ec45d09ca0ca228bc4f70a2d21ee126826690f314242834875887621d243bc513090121d617b80ad0756068422780bf10e71464243c4e1090d1446289851088fb1444289849c88cf119c23e4871846221be174830e862702ac16480b2862302b4176819501790ac618982b10621) (ReplayFast.packedGroup 6 0x3dc12f402185de0dcc27685c50f361e1c138820305a61e2405584bb08f212c424880b10426092c010425f8266045c09787ef04be048c0b587a283cf079c190882e8fd308e41c6889681b70d7c06d4281832e0b1c1404501871e225a0f5c069046624920f0c1651289076e0ed85010fcd05060f0886310b607ac432413f827e0504426450190b607c443241db83b61fa40ef885e83b7076c0f387e483c3078442f81d910d107860e381e112cd0d961b2850092cf21740ed886292970bac4a588ba92cb0b5c131496385ae098c15f832292c320c4190882a90f70b5c14d887a88670bac0cb830f09ae1364271851110f211a445d8445034a0ffc1ed815f08650a06159828109b2138c43c8469088a109c0d2442d885a1112495c1a312992436158848d0e7d235e0d088b0916f01b4454487f85ce0a5418640b185a602c2026c02f009910160cf887e84f3101413c4897858e225a446c2eb116e0c323eec92b01691f5603388d68fa72234269408380ce243203ec08100fa020c3ea40898112021c3e947d78fae1f7404287f68faf01f404087d69297252c28c48b7916e135a4afc30d112a09da4aec2eb1175256e0cb836c92b30b1c161867292af1cb4147872e92ab0b14161863685030bac140495181c225424a9c1c100120d022dfc133026216fa3c6c2c705920b143c6495181c604123b2c47909411d863b2829505321d824a7c2e706191d963b6828f0ec9253618380d6929712d4187493b910a142a492c2ed032a24861878093017d235e0ce88d6923712d415847b5826204cc366442185ce09d21f8c33d066a10821f4c3e907e10ade16e82b682f711e443c837511ce014e02987b4827304e40bd490f85be0992480c923119e02a23dcc2f500d61ee247bc2dd04c51dce0cd8772914f145c3c443a786060e9a428c90710a110be1ff842e90a30294398417b821e05ea3dcc3b50f110d4e195835300791ede0b784a8892b03c40d082f90952246c0ac40a5830202920a8c1390322251424a8150808b011447f47b5870e04723d8c37b12491ebe0cb89008c7718ec08247a790ee1444453477385e21dca3cbc949111a0f0a3c9c14311ed1e2e07080e3020d029605280d68f13080c1168220814b05fc05240c580ea031239fc19702ce069237ac49d0a2222c236dc37d07a9029606b818301490ade1f68448853f03c414f84870a3223141d48126853f23ac0e4c065024903061d483cc814b034406b8777014a1a9c36d893710a21c22052c0a50f12030435380a50db6248c3c481c906f6248409787af0f4e0bc447784770a222394484838707b61e5c1e641c98db604bc3c940c18952030409240a58dea1b6c3d080a50d4e1e2c3c4893b11de11dc1bd87790e3a1d5c0cd890905ea130c25c851107b60f9c21884370ec60ffc14682ab053e114439f876907520724094827500ca0adc487479788620ea41ff844a8f1324dc3d887970f6205cc36d812f0f111ec60b9816b0db61e2e3c580a5887a02923c5c93712961e2c3dc87b70f6223bc3da847692971a9c428c8ef0eea1eae23f850f11111e263d583e10f11051643e8851028a12924a4c2cf011e02ca4a3c49f128b06440d248a78342229a461c34b111a230a478c19911e1250e28284a68f6b144428487b4828711e443c887d028612923d0c9370e111e5e3d0812f0f2d0fc61f8834092230b5448883749283004c004805e927f06dc0d88262927b144445d40bd85f2068405e48eb834223aa49dc0a50db524e61d48065025524de0be8185126b1b6c09987309203146c2274899918a068417c88988ee7103422840a58d4e13443b940a38a2224040cc887711d60194094401b814a028c00d47ad833223fa0a7c19b05f213dc0a780bc807700ec02746f58f5a1bd231dc37f009d18e631c863b003500f6083810d007a22823d6c12f0db5055e05381568f530a7c43d47938f5a1e4c3d4493390ea1292498c303014e03121b7c36f083d24be233851892132424477491986f60f52488c47f12311e263d6878912122442496c305110124ae44181a4925308b4443451385ea144a493c33506720f1248dc3ff013a246a492c39d079902c602b80b092030ea4462403b8076240248ac2d512292466287844292070bcc0d0846f013e24621d6c19d075a240c43988c49247105c22f49218832029c0ad491f82621bd2144c2d1041a111a020c3050081055603183b902a90116144834a8083010402288fc90ff0bd443f491d832a23fa28dc8f70a35246e27b891990e602f248bc37b079911760cb845c914f231445388ea922b111c446837492070be4481491387520f3a22ec5050a1e117447b47938f2613443c449118f2623bc3c4490f845e072410e490d833a02fa485c2d5121202ca247c4d3091e03d2484c88d0949135609986da82930fe40a440f585a20e4c47d404181ea135402084de808b097c26a80450189241e09b877291cb0b5447288ee920b06c40d981fe9207019c05f49018072137a47fc06905ee02fa47ec30508b523ee02c8215845a085247cc191110923de23481a486b7129404683db04d106f60de835a91eb11e41a548f387820f32478c09f05e602f2461c38d118523be16a88d291db23a41e644d189a20b5444688d291d30eec1df834086db10ec1b6404d83ba013245cc35f11d1228e17c88a28223)) (q (ReplayFast.packedGroup 6 0x1914330869104560e1207fc02900560ce4198839f066a0f1407f812b019207442d0412b80220054039812b037e19942d683ad0bb506fe00a801100e60ebc11a85d9037e21aa0eac0db0052004400a86590c7e1a1c0158599019201cc2d98069045a20f20e8c597046a0e120e7c1b10366072c01481fe8397036c2a640378c5600dc2c740398366220417f886d0072219a0dfc38d0cc21a442dd82030756068403485128187004400a80c281b7002c0eb8011009e036a0dac91b0a1905061f681b1036e23da06dc1b10366076a040c3c10b7613cc2f340398c5e18942d48219042e226201bc037007200d40d981b5036206dc0a0831f06320b0201cc037036606c406d8039051a050201cc037036606fc04081ed03b21f9c0eb8038810306fc2b582b109b202042aa41bf81b606c442e81b30362216c01b81d70362078c01c87e481cb1f4c25040db806e075c12240398022002c0274037807215ac015c02b006b0c5c019c31d110100ae2a68031006600dc057800b002a017c01a80e50056036a072c31f10d100d600580af002a017c01980e5006a00ac241883300ae220401682ff0c9218cc2d580f780d223aa072c00b015e00542a6805f006200dc06dc63701b6015c121882c81b7230c33440b1836606c4121837d03fd00c62a680b1054e00c2058c56b00731554019803909b2020623c887906ea083c4734039806e0b54040403381ca00dc06d854d05aa0064008800b0362005405880330072136407b86550c72080c0ddc34b021b015c24d4033806602c4072803701b6153416a86670c6e0434091c30f024323d426c40f7821a0c3a019c24f0162039401b80db0a9a0b5405780ab088210e41718033021a0c3c26b84d908f221e443e8375094a03dc47340b1806e0b54055843905760b94019830f09ae136423c887910fa0dd425288e7016203de12884c9040e1552058c1b105ca00dc16a82bb00660c3c26c847906ea1534072803900ae18da019c0e5006e036c2a681b1036e03dc05887970cce00cc49f410d836606dc17382e905d6194c086866480730aac01c410d854a238a072c0370362039442e408181020c3a072c1b1006e036c2b5854d01ca0a340fc82b10fca136423c808506e9039607280af001606c400a805f0c82015c40f40e5836200dc06d856b05aa02bc005801501ca00e426c805f061e207c17480570c6503960d8885f0532158206dc0db00530c7c01440db8362217201bc54d006e036c02480e501ef0ab42b540e581ca158406d8049054e15aa072c44106620cf412783f90af206c41ef8860806f00dc2aa40db81ca08940d981b103fe036c1bc80f681f3065c0d240f7806203e400580af002a017c07b86410a161434233808706e903de0d880f681f3002c057801500be06c431b80f780ae00dc40f40e5809215aa06dc5710aaa08ac2ad40b1926e17e2040c2e90ab501362bc82950ac9012e2b082990af101262aa82290ab500fe01f86330472196201fc229046218fa01cc47910f20d6c43e40378416082448a403588f221e443e8259094900c60d881b705ae00c4019c26507b602344854031836206dc4b2402d85fa2202015c25304aa242a014c3191101008e31586270b1e1e5c2f54021871e0b1c223401f910a239a006c3791209001e1638432800b0f2c0308835000a01843ec80610792090c1e3803f0046003401c82bd003e0084412880f103a0d741a280068043018400f8343104e20441ae800786e613b401c8037000e013a00fc039057a0082006c023048600fc03083c9001a007a010c02103ba07940144021902a07bc010400d807e209c0ee81e5001a00a61908818801b00a40e081bf065a0b5c4198315057a0974160800d0409007e0308243044a0f1c015834700620d7c01683730ff213bc08b8481003d00c61a3880f1016045c1ae836b003d00ae12183c70062203c3fc8805005a00ac1a2881c80630f1c1a1803310161fcc016c031005900ce1a18243078e0d7401987ef004e0dcc27688b5064222cc3fb80350fd900ce1a183c700662044016c12101b5008e121803f00c20f241e380f9005a209c403835d00c208941a3837309de120400f8117106d007e3cd87870f3a0394011820305a6007c2568212805b00b40f28826805b0c84419402186422082002c04900c20f2c1e48243044a0ea41e38005005a012c1908061009a02041ae802f0356258440683431172036c276812f116a1e740108364809b00bc02680b10f361e1c3ce820305a6084c077c4b708fe0d2a058c12f0162203c40481170056200a058c0db068620da025c3cb00c220d2016c1e903cd001603083cb048600b4025836903a2073c006800505f6075407780f7105e07c4058881a81df07cc0fa80ef01ef0c6c13d40ef85f62064058c1bf038206ec1aa887a8097208c19081f5104100b6024806107960f2412183c7010200b4412827d0ff100b6040802d04fa1fea016c0811016208c3f9802d0686036c08f812f026201dc0658798809301841218049104e090c1e483cb00c20f1c41a81e906ba00bc0d5804b044a0ea404080b101ee0d0c1b984ed116a072c07780210266045c097810d06421f5c3f7804d00561fc2086c243024601dc06587a281ef012c4b0804d09fa0432058c837010207a41ae802f03560ea41a1837309da22d40e580ef0042) (q (ReplayFast.packedGroup 6 0x1faa102c51d002e002404b853512820b64199800900be0714291855d0aa20bfc047805706461ff406581b90a86152412181c1826e15b202fc2d9066600241f6826700be09a415f81c10403090c191405f86760ccc02f82b683ff0fb43d441f58ba207ce2e083e10ba5022617e88ca80ab147402a8528809b104c208804d056d02161e0845a80fb01f404487db010a1fd20f8c2d300ae1f720f5c439059a124207fc0ff0695076e149823f0561024e07b80930031054e173815283ab22c423e80f8839f0bb404141bf837e03e20dbc93d08ed005600a8210836722dc27941b1882e11b20aac2b707b211541de804c82a70b0c186414186f60f4a09ec2fb09e1002e00589528203002c1f4401b8016006a06dc00b02a902de00582908163002c1cb4091801623a203dc00b11d9013600583948097002c048404980160d0201ac301082a114a019c2c705d600d2014c16112890066119886e8023093414d8262801b101443984f2801700a40f8852100160a34006807b031e07ac005804b00221614080828d0afe25641bf81b3036207fc1128432801b002c146800d0032012c04a81da80330f6c00883ef07e615fc2c2895905d6111428684b502a500361ed8331067a00cc00c81cf001a0ff200cc03307b6002c1838019001a158414781f30ac900ce0058331067a01341fd81b7039e0b94181830103d6002c14681b30b0a149c47080b1093900360f5800b051a036c00881410b0a15fc2a682eb058e11142868137096a15c418782250019002e00c854703e21484019800b026e15c2019c033009202dc4aa82b2816f0bac26b88770a2222ec09e80b70a4e03dc2ad404980660a042bf8033084607540db81f5056208cc2f78049121907ce18180d4806700642a3803300221612019c033026614b2019c579026e04c410081f30a6600cc464819709c611a429f81a502c2061429c420183e200cc0c787b10b3107ce0f982b283eb123407c41f1860e006444e41ef84820ac20eac09503a902c643b8511062202c445d41eb8032151a0e5c2fd08a506de00c85470af2059c29c40b780660ffc47e8585080202da0a9c049061d04ae175802a82030a340e540c586f210d2061c4a7052a0c2205cc19f076a01ac289403588c2111a019c033005315ac01a802880670064019403f914e23fa019c547009200cc1d4803f0aa900ce019800b8016161205bc1b3036e14fc2b28303014e0a2a040c117100d00fe162895a8067249c019803e80ff0ba41854033806600442b5403385fa00ca01fc029048e00a42b580db036606c449381cb040207fc0808103007e214c040818100fe24b405b884b10d2217406c8856810300a406b8019830605fc00c407f8052035203dc2df127d004600580110ae204d40bf852c8023151c09b8010803315fc2aa855b091e14b2008c5710017004400581a30031005625984dc802303140c7855503e6002c062812b00220b7c44082e506020054114830f00f6135c0f888770782030a03dc22911020b94005807b061d005603f80c48023031400888810602005403fc6610cba194c102887e802b0314008888106020b94005822904060c3c00a807b89ae07ac0fa887701010056345866d0b6e19ec21c80ad04960a3c2754011857607bc0088015119601ec198833d07f2031405c81530cc2197432683df10720814421807f061d054e15d81ef119603141148153061e024c061412b83e6002c06281a3125a10f403182df0752081c174822904060c3c26b84d9097221e411085790256142c03585e6840f1974330864d0532142c28684b504760ac2102c4d910f2129c0c385ee83eb2204180892d04520ba4005830f09ae21dc26181eb0b761a0449284f304f201942f388d10c1d07ae1748229061e136443c81b1036e142c22284a707b607ac2d785a5012a09aa0f8c2290b6e2494032806d0252178a0a9c2df04520ba418784d910f215fc285856081d712340d240d184520c3a062c92b0015030e32e85b709e6178a018c87711e1008e41d84d88017002c2a34019860e035400c8011002a0c1421e89010189002e18383310022002c00a817f030205f407580c303e201d4018802312460342018c37d01a2117c0a984de804705f40c0818303ea036c011858f006218aa0fac307018622bc15741f187822322061c17d00160cc40bf80eb066a07c40b9837b007a232c1e080c3025107c6008833503e20f04450817d066205fc00580eb034e00440058107020a0df402741f3858e0b1432241f188b2115418083f083df0ba417685ac83d301ac3c441e7911623120eec87511c107460cb81d083b706c40db890e83ab06c40db83f705ba09aa0e8c6f50e7d073e1708880837f220c059412b8bba04c430c40ff8f1212e423b40b1813a0ffc143403989b221e41e1402b84760c3a014c1cb016200a4015818f0071017e0c683a2807300ac16c832305fe060c067403785b200b617e83228057002c01b802d002a036c0ea802905fa0c8c02f833906620e7c16b8019036200ac330859d0c8a19cc11a8057102e20a412a80990ffd00ae01c80ff0056164a07fc23509fd00e6005801500be165c319838d00ae08f4415402d85b600b201bc339066a0f1406d802903aa03fc312862f006e0eac16d803881ff075406d81cf005206cc0d8820100520ce419a83c501fe) (ReplayFast.packedGroup 6 0x6b41a582d3021904f60d581ad05ee229405f41218b0603ae0758552820f06bc0d682d3099211dc1a540eb81d60be4475848508ca1564080c1ab035a08b410e40eb80d2156204ac09510f500b6083857d087202b4016848301d6036a016c02d032a0402016c02d0a8a033428f8107059a10e405681af035a132423b88d302fe14aa016c55f05ae038c09e8107024200b209ec1a105f2151421c80ad035e06b409e41218486048209ec0cd0a3e156416a84e111fd0486090813d045a08d431e413d8c6208f432b41218aa610e405681a9035e06b416884c9095e08441c6861f019a0484095c2d505a21642090c439015a06bc0d682b9099611fc23281210c620d2c2ca4121835606b4034821c820f0bdc2ac4105835206bc1ef82cd0982142a080c8ff0ab100b6016858281d70b442a940e3815a0a3415682a1054e158c2bb855f05e6038c2be82cd01d5038e17980ad035e06ac0808275098a038c1678103831e147a080c3ff080211b42c140eb835206bc0d6843907be118c26640e3835a06bc0f5857d04c206a412d83e3031214da05cc0bb015e223a054c0a9056a02e2070c1210095036e0d681af092103660b281630e0102de38681610e6902c60cb8281058e0694214842b09f22572054c19f04660ed41b6404b858a04aa004c0090095006e004801a809b0024026409b8012040204cc00901b5025e00480b68123002405840878012024203dc00900f50126004804880270e1c48940098026044c0044081870e245202ec2d700b901d6163801880e713e446b404b85be012c3d4401b80de006c3db405f86f6009e0858027020d01761538200809b01341f6815480ab0b740ff4053853604f2027c16102a1007e1a68352802f03ac18640098a5205fc2a18529031a005c05781a30012035a00bc18b0a39004608288e0801f0bac46c400b87ca0f7419440098012005c007800b05360264008808705460a6c0818333067e0fe442640118a3a15ec16a800f00160a6c151801f02be061414680110aea24ec1ef8195032e10b41ff805c802304cc2e4400b80160044027401f8666002400b833f01c202640a440118af60044007851d0666002400b833f030a007a008c055030a14742bd852901ca1542005c00f0a3a15ec0088055028e233c005805480231474007857b00a6065c0ca801100bb148c22f858080a7057c0d28115093e0f6c23c887910fa023443d8073030a017c2818574802300440b8805480170b540af83330012017400581c5030a014c0cb81bf022a017c12c825710bd017e31a80e50b91014e32380e50ba9007e1fd809710f601ca008c337067e004420f815f02d2003c28e83330012005c19f83fb012e21ec03980870cde1a3c16781be8023003c0d1841b01c605d2005c33b066e0ccc19f82d70022026c121800a801f003c28e857b00be15d400f81670a6a0614294808109a215b200fc57b001e15d428e805f0382022400f852f07c2064c08a401f811216fc16a80e1030a175c0c987dd00a6007a039c0d9010e242a02ec18500e9003e0d180cf00be017417e88c1001e005c03980a909bd01760d18055030a017202fc05f00aa038e0c2801280bf147402f8575067e0cdc20e80e30386057c0a2815c838716040cb81c303aa19f20e1c581032e070c08a83e10bea061409985ca8387065c0ea405f8a3a017c34786110d1a074c0c881e1022a127c1f084790bfe061447785d480bf065c02f80f9093a14440e188b10c0e1424327405f8aea057c07081650c1a181c200805f009d074e30881650d19070e33c846f0c15041624e88770a2204120d3c16102f723e4222415982ce0774253413f912221fa08cc2c70889045649981a4820b23ac49c88c481370bec14d8322811f0b1c1864013802604cc29440138026150a043c08f0ab901fe119807e809f013c3c580130a920df402e404f809e2542040c089025a14ba027c009001e075c027405d80ea187409a85c28027060c0d380130102173c2e981810b120b540be85c101c201742e880550b9a026c26c88710b8d01762e9817d06660cfc21181f307f60172040c78b02fa174c199833f06f60fec0fa805d82fa17040c0858901c2242c42c8855011a04fa009c181010e004c07081190101004e004801300b9040e06c86890bfa0f8c33740d981b217c41ef85fa81b30f841f3866a810f021c07180e1034e0412043c087034e1e2a043c159030205f407080d9010e214c08a852881b3040c004801300ba0cec199800f002e0384027809703ae0df40fe81f70742207440288131062036440041598012003c0d3878b03f6013a047c535011e14720a2c0e3001e005c0ac80a880eb04cc09b85ce80ab01d40af81d300aa070c47081c3032a051202ac05503a601d40af80e1026614a40b7817b0a75015602a857a83a701d40b9854282f705ec4a3409b90f211e404d41c38a46032428e4145893a21dc47f85568137050c0a2407581c6002400780e10c761e2a039c00f002610f403a405f85e222ec0bd851480ab01541568009001e013c02f83370546074c15483330386005c04d83210a6a1524039808f031e1472039c07303b221240f6884483b3077c0f1884680e71f843ef81d90fc5017e02a82a90ab901560c785350012005c04b820500be14742ae8941011e02ec007801300e6155c034818d00aa)))) (q (q (ReplayFast.packedGroup 6 0xde06d8145021a00d6023802d0002051416480ab035e06ac0d684eb00c6117c3e783670142010a00ac047005a106c05380350c95000e02388cf0006036c0a2808d01660ffc02a80150c2e00dc30d4055828a181401b8608802b005405983ff000601540a2894502c2040c01b85f3031219c201bc28f006d040e00a867f031217da00ac003028a04f40008439002902ce22f802c811b248c0164015828a0b2405581af035a0054275404d827a0512001c8cf011a05142b1857d05ce0adc02680b3070e000c2b740b380aa00b406d89230312180430980290bd9023646780010872051416480ab035e06b42b182e7099211dc26b850506ea040c18740558002051416480ab035e06b424e8149093e11e40008145062602340a384a3096a02cc02a828d027d051e25184b5119e051a0a4c57d087204842644147828a000400a813f887e158a09ec2e7029500b6016852481b7060c2be8001028a0b2405584390ab20ba406d84d900e90486174855881a710e42be402d81a610e4016857c81a700040a282c905da06b40d780ab01b6136424c850d005a034c473864301a2197a069c001028a0b2417681ad035e02ac15c847f016a036c26c830f041a154a023c0470b0502ce1f682dd0002051416482b701660234134826706a20afc22b84590706025a016c0bb000202bc016818301a50406080814482070a242a940478002051416481af035a0bac1cc84d90ab203442a940439136011c02184de806b23f4126830509be00d414240858836021205fc425088900060a280010a3d005605f855e800706a40d682c50472005446a40018002000a080c2950ac5038e2af82990aed02fe14785628003000405f85830a4a031c2a28131026e14c421e856e817f0bb421c82c7015a06b40d784c909ae01d42ac40018002027417582c708720a340d781ad061e135c26c8511099221e40bb80ad088a11342928425018e15dc2a28137000e0dec2b740018a3e00040a280bf058e06bc0d6843b05d613ac0bb888d07520c3426b84b901c614940638545026214c409485590aa60194080409d8476154a01ac28b053a09f2000c0010a3e00d404e80bf820615f204fc1670a6d02762b18583028a02740a2809f017e14941638121094e143425a80c700ea1852090c0c7030e17a2086c2e90c2902fe31080c70b69027e2bb8145013e057c0b2853d0836056c0538524813f04f4174809f094612d4158823b0c61027e18081e108ae106c30140358a3e0004016818f0b0600d404f80bf119e19d205fc439058e233c30d80e30241027e467867e806b00b409f86830cfe105401a8685048207bc26b84b9013e16e447e83a9021a197a04fc02d0d0602ec04f4035882a0c040168683035606b4465803508be197c2f28149075216e4174806d0446145c05f4145805a15a209fc145013a051c2d88137027e19da0a5c2e90ca1051e20a845f034600b406a4145805a19d41808851119604c42f0413f887a04c42ef410d835606b4174821a81c706bc0d680ad05da13aa050c7cf04fe1f4204ec2ed0139027e0ca865f046605c204ec0ad035a06bc21c82c70922136404740018a3e00b42b48001058a154a000c02d0ad206ac0d7800107fe0272000c02d0ad206ac0d78001013b108426384db129d00060008003831e15f2000c0010a7a00b42b482e7035e06ac0718277013e053429280c7027a1512000c09d087200b42b482e7035e06b40a5810d027e00b42b483270006000419280bb0142031c23a830d0a8a13ec26c813d081e21e4213844481c700b40718568821b00b40868568813b103429e802d0ad20b9c0d781ab028a1514186813d09ae130c13b809d02be056a0a2c02d0ad210e417381af035a031c09fc525015a13aa09ec2c7002d04ae163813f094d005e0d781ad002e05dc0bc84ea821b06ac0d782e712bd038e26384db061900de0d781ab084222540a9402d81c6151408680cd0b06032c29281830afa00dc2b18439015a11b41ff82fd005a06bc0d581ad05e6152c28f82d50572036c24484c511e209d429e88c102b904360718545021a04aa090c0c70b6104360868183005a032c09e82d50c5216e40d08120827b02ac292843b035e06b417c8491027904ae066851e806f00dc086c0e30a8900de0668553028a032c095810d006e167a095c8af025505160a38552806f00dc0d08162825700b40a28183025606a40d681510376161a0a8c1750b2a05442c54175835206b40dd415183320542095c12b0b360b4c321415583c214f2071c0e30aa504f62418154824305c4117865e820f09cc27b40e3826e15bc071813d05fa232c0a481210a4a1564083853082c705442ca4107844e041a09ec0e3005a058c09e415582aa149209ec62d0b4e188c0cb8069045a04f20b1c0e3046e058c0cb852502a215620b8c5b902a2197a0b1c5bd0cc606540a8415d852e15da0aac0f70ab10546034813c8293064c0ca85a281c7051c08680e2828f00b40a2c2370a950486016854a820f01b409e40eb814e106c1d3402d805a154c086822d0ab100b601680e38192147a016c02d0a4900de06580cd0b0d00b6056802d024200dc11281830c26185417b8069027a05e4083818f0b1900de01680eb01c600dc2c14121805a038c0908037044a05140348631021a063c2ca4145832a04f42ac410d8352) (q (ReplayFast.packedGroup 6 0x1b7406486a902a207c201fc191091600fc3ac40b181921ac2053c7290e66029c058818b0da502c6009872880f302fc0b180b1015e05ac39880e700f21caa0b5c13702c702c4399813303161b72058c0b10ea21abc3bf88c30f0902c60b180b1026e029c394416382c61d2c39986a9032e0d2c09884770dee144446483a909ca1d620b1c1630e9604dc3944163817e058c0588137014d058e39986a90e3e065c09981f10dba05460b080d1830a1c2a05fc739026e1dfa059c77d016304dc39b40a791861a7202fc00f0205006e0b780f100be006c092403b85ce0ba43e5400f801e00ec3948171010b04cc36a4035832e0bac14080b1006a127c2888879017e257201dc03b001e1d2c0b886d503061d3c01b87428077003c0d58171007605440078085018e029c175802e814f003c3a8408582e200ec0a883c7001e047c274854f0d761d4436a82ed00aa063c3a7402f8daa236c350401d87520eec228809b085d003e11d801d02660074183800f048e05c40d682c5005e0ba406884d9096202140638733072223ea042c06100b220b2017c01d060e003c1238171035a1cac02c80c700c220b200ec307001e091c0b881ad0dba007406381370da50076030869500ae20b2009c72b091e1cda007c03b02a2003c099800f003a05c416283070da21b8c02581911296136420184790dbe0d2c34a837b031e1b84003828d054a0914009400f82e206b4017800f0e5606fc46e81a5031e1a72007c1ad02e200bc063800f05d2060c0b1402f8da61b5c06381ae803b06b401d8085003a04cc0538171058a1b8c025894b09c60ffc23480f902be233200ec1ad1262019401d808502e209bc0b587390e5606fc369804b00b2080c26b84d909ba144425c84b108e6087405981cd0116077c00e802f08e105ae0d680a702d600ea0d7c2e901a2136423c834b0d29003e162875f001e06ba0dfc2e905d61f020b5c16b095106d614f869a835b0dc40cfc30706b1066610a875e82db08ec0754163858a0c3c07584d90eca1ab208dc7a71285016e1c984390942016c23b847b122209b4249811a82930a940a440438dae010c358414f825e1b8209cc19f087604e201dc03b029e1bb2010c241036a00820a7c171007604bc36a41498832031201dc23b007503160b680c4809b08a4377403b835a01340b8803a809b052402680c702e2066417480d109ae21dc25c84f302c60c0422c806b029d066616280e3025e1e42026c171035a13a4181804d00d61b5c0b4c6a301ca1d72026c1bb009a0ba4068845909ae0ea40b4404d837601340cc41bb825e1b5a0b4c4b902d106be35184a10dad06b60c1814881b30364389404d833e0132068c2c501a105a6114816882a70a3c0a9403785d200da0d5c2330e8506a626986d2834b1ca439b80eb0da500ee36686ef00761bea0bbc69701ca1bea0a4c1490f6a05da0ccc12f0dc505de374817102ed05e638984030e6905de09786d280770ba40754025804a00ea0bac7b50da604bc374417182fe05220b4c2e91159058e365815d811a1af20adc6b300d21bba0aac06700d61af20a8c3011195053e1d48788810b0c04042414d873a0ada0a5c75106961aba0a4c18b1299051e1768920828b04c409b86f6816f036405b413f858e0b143a7413d846608ec3e2412185860b143a2410d8466043208cc75b05321d4a086c23b0e850416119823b0f79040e036818301a701b40c680d30e5d03ce07983c106f623cc22a84110121040616a834b03e211fc213850f088900ae0e7887709ae0bb4162802a81df12d400c402380460062075c2c7061e224426940e385da11ac0e740a982be10d201fc3a900d20bdc01f406d8ede01b406d874701c61b0416881330db204c437981370ed602243b882f9053e1c6c22e8015088e1db41c3818506f61c1c1e681610151038e0718771032e0324352834b118607c423b847f0ed6057c288850f094a1d541ed82f511760ffc213876d06f610c2071c1310de6032404486a511861daa005c3b7092e038a000c0010015038e00084ce81b7036c397806d0e8e03ac06686a501121dc406586c10342038a075c7470e5e01b43b5838d019a1a9402b82d10eaa03bc10a40db8e5e01b437980cd0d4a1d1c06d819d01c701143aa40db81961b02050c387042901b603680a10e5e062c069c1330db102ce1d9844b06c6086a054c3a90f5d028606b806d80da1da204fc7b9097a1012047c2e90ea901b6036808f0eaa23740bf86d8813b07e401d408f818e1a92046c233015101b61ac80d480ab00040d082c7061e0db426b84d910ee144443c80f709ee111422383d706c20d241c584e6809b0ed41148886808f104c0e54043840613cc03683b51151004e16380330026223201bc2310a0100d624e84d70a0a0694047842b023100b60d0843b015a21dc288814f04d9005e0b48494802b13d423e81e080070c1c25f4001802a005c0808015051a011c016800301d6051400b80db00020b242ac82e9006a0c3c271846902aa151201ac09d0289000e0a280150006038a00bc0030aed00560018015028a196c1748034802b005c0008145059202ac0d781ad002a034c2754015802e036c000814505920ba4026865f0c2a041400a860303c205940c8849f09461f7443c84b505620a243184017828a048401b8001028a0b2400b8189013d) (ReplayFast.packedGroup 6 0x5402386bb01921a8416a874305ea006c38a806b02c20092023c001002a02243a8837b053e1d0c38a8069123a240c45188770e8e0ffc24e82a30152238200ac0890ea2065c0c6874f0e9a005435d80c90d4202fc012c1850e0500563a682f9002a0a7c38a40018002011c0128197009e0b44029805905ea01740358161031601e448b818507521a64227892f069501e61688387088e0614286869908ce0d2a035c9450f5e01e424f405d832e1adc064869b00ae0d2c48a8477070e144445e891680b31af438b80c90d4607c40b081850e09014e00d88c9024a1af41d480651251013e0cb818d0eba1b24116820305ea032400d86ad0e460b4c02b834b08ee11ec28884b9096608541098387122e013c1d487410ee6086c22881b901a6071c1ff80530ecd011e05d818b019d00b61d488c8804b02243af80250d960324357834b08f2127c00d8725011206140148710804b02240ca804503161aba000c025008e00040cb8059005a1b1c39080c90d5607c40c280b6805b065c01680c900ba00540b282f503e21a8a02ec1970e2e1a6c17a834b020206da016c02d0d6d01660cb8185119204941d4806512521af438280c90d4602fc3ad4001832e0b44089829f00b215cc3ad8721045a01a4101845d0a2611141d88001030a1c3202cc29f05f2056400a81850dfd011e01282d101121e0c02c86cb01921abc1a5847f0a1e222402340598f060564023c1850e210096044818d0f0a1e040cb80250d92032435681f102ce0614387402d85a2065c00a816502f60bc449d81f107b60f84069807b0d2500963c28781004a0a7c391402585f2065420181650a3622ea00bc0170e5204c43764017802200fc00980170dd2009401686b90e56011c39c87b9097611e41a580e6808f1ba403580c900c6233c34e83a901a60bbc07f402d8e56080c11682f703660ea41da848b0e7100960c687370dd21cd401686b90e56009404f8738804b08b4374806b04060b4406480630d3a0ea402b834b08ee11ec23f84b908e612cc287821f0116084c01281df0e4d00b6374802d028a1ce2016c6e905fa1cac101822d05ee06cc1d48458804b0bf4027805d070e1cb41ef8442802f004401f801300b206341bd8017032e009409886fb0d661bbc17a80c90d2e015c1a5891508ee0e1c28888bd0799009600b805906f6063405d82f902621bec1688025044a090c37780770dd6080c48e8069090a21041908465107e079410e4025923205041c383a9008d005e02c818d005a04c437e86fb0d6603240128243002d00961bd81b1013201041cd80e9023a0094084401785a224641c3839b002e02640a5805702d500b602c837b02621bf417e802d0dde0bdc48e806908ae12142088465012203043c4407b8d6a025435f4059831a01ec09886fb0df21acc16880c90d2e0d2c23f850f094e016203dc18d02621bec37c82d102b201660c286e4808f079c22340178d5e02643494013802200fc0ba8013010a1ca2009c089002e1b4c39c80130e6e1cac07a84af096e21dc23f80f70696227a009c013002e1b4c02c872b040608b40c7869d008e0b4c25083870955004e00b86d30026005c39a86d300b2022439c82d9031e1a7416984a108f612cc3958203045a08541098387022e11240c4804f0e4e06e439683eb07ea021c03d812701e20dbc07e80fb02f20364427404f84861b6a00bc089002e013c09986e30dc2065c16886d7040608b405086b1019204d434a8081008d028647f80690906144c03cc8790752111c1c3891680a305443c2404f802e04cc0c781350d2a0b4c1a5847b0966011c05086d6808f24640028916802f022402381330dc61b7c370819705a2013c34a834b002e07c423b86b102be059428886d1116203c40ab80d2809f0b4400b80b0808f022402381330dc61b7c0cb80510d2a033c0f8815f02ca013c368405181121b8c06486b100a201a436b405191d6228c43b8403093a058c368404f81e2055a023c08901a604cc37186df03a20624367401785f2056400a80170d9d00b61de8046802302943a4803f0e6202cc03c80d50e3a24d40c680f30eee1de43ab82f50f42004436182d10322058401481a707ce1ebc24e83db0ec60ea4288812908de01bc038876903e20024353401185a2044c2b3845d088e11141c487a10003047c0b08029002212740768877005a013c47580510816044400040d580f202cc01f801b01a902ce03c87310eea00fc3a489370e12059c06a843d0ef2065c0f886a70316135203cc91f0e6100fe01f8183007e02cc03c873302df04cc36e4079826e1ca4369839100b2063c34e82d300f212820b5c47b0966066200bc0170da1058e39f80170d9d0516006872a822b13dc20187148167063401f40a7828a1ba201fc851007e029c0bf81150e961b541c788e50165045601f817f074a0454053415181ca1aba018c0cd019600c4359413580b2015c34a4115822a1b7407280cd0d5104561c680cd00c220dc02c88c30d29034606586ba8167033435040318d2e1be41a581b1119e11dc37380310de5029e3be817f026a1b8203cc47b09660854395403f8166029c48380a7007e01e205fc3e102ce045201fc03f026e1d2a01fc13702661b7401f871f03621dec05f86c501920614354870b0f560d2a05fc1330dba0b440ac80d0807f00fc36281910266))) (q (ReplayFast.packedGroup 6 0x1409880af0176005c447400d802e1aba002c0050d6600140ae8025000b009c0028059000a0072005c43b05da02b426b84d90a22022c0098879089e113401984450812101c1c083e50015001602f8027001a004401e8005039e019c43b84d703b600a445183ff039e120c43c802b002e017439d874f055604c40628082807b05fc1b84005809e009c01580170009003601e8049001a014c02b400d802200f402480ad039e02342418879009e003403081710206016c16381310faa038c08c823f0f7e024c3e187b3027205243dd406180ce228c1ff81cf090e1464137846f00b60b1c09887d50e5a0a343b08065018a1c6202dc01700b500360e7848310f2023400683c30e09003600b800c8093005c37e8017033a073c43b84d700921f3403a87c88093005c16180690ebd00f60c78029008a00ac01e80a0808b1bb40708696807b026c01580610fa900a600b875100561bf2012c0170d95007637e8017808a005c00e843d0029005e021801d0e1604dc00b8701003b00f400b8029008a018c46780d30092063c21e801d058e0b9c012406382e200dc0244025887a005c04f830f09c611a40988024809300a44678045060a005c031804911961cca024c029008a063c00b8049002e1ccc031c01701a60b9c0c780468093018c04c83a90091011e39487e90e6d010623c8046805300a401e4037826e05ba014c18f02e2010402280730dbe00a437c875b006e10f43bd4029802e00a2039c041058e04ac1f0810300e6069c45781330da101ce02088c70a1a12d400b80750e55011600b83708083005c040403d802e2532014c12d0e69005e0c1817f033e031c00b4027831e13a200bc78d002e141c007806d05ce0c3c26c847900f600bc3f4801700e500461838507048e01dc008883c803f1fa435d40178302005c00f84e8802f060c274843d002a005c011c78d0d5a1aac01186a2802f10f40b88017008a1be200bc2c9002a005c1f088c71212143407786d6803f10f4491804101320ddc18288ab00c60ee422f836702e6007c01e810b004e00a404e8435086e0d5c04b404980da1cdc374872b0e520b1c1738377065a0cac197812f03d21b4c232809109ba01fc149895701d20224393402980920f42002c0950e061d443a780050e99009637480250052248c373408789ae1364271851108d2029404387390d5e028c3c24087880a1a8c39580870eb90296271846909b21ba434b86fd010e1bea026c6f30dd21bf40e886f8804b003c01280a5009a1bb2052c00f0df61be406186f28147064c26c879309c502860078746813f0434000409b8242000204ac13f0001013e09d804e80ab0be402a40938f2a0f0c3cf40398072054a047c23b0245022e43b8511020e02f2044c09b0379021e0a180f8810b11bc23e802880d308cc0348146810706a439440818e6e01f609986e080f71d3c37084a10d590176007805d0e8d00c6007874700621a9201dc2eb007501e6371875101d61e12039c6dd0eb22374354406b8da211bc371403f807e1ce2032c28f05261cf2030c28f0e89013e0be804e80bb1c54481875080b7016c3e3400d8eba00343c2405b801a1f32024c3b900920ddc1ea40598df60b1c02bc0930ddd014e16382c30f49013e1b8801582e20054021804f0d9e1a64028c8dd0e09013e0638700808f13640a9404382fa010a022c12f0dbd010e183818701ad00fe23787128063128436c402585ce023a00ec1310df500560b887b48027037406f826c802305540ad400587c201ca000c00102fe0004008803f019a009400a8183000a1b54350874f11de11dc43b874301ee0342002c015019a001434a80310342011436b4005802603340c1801502fa068c02184a108f612cc00280cb0d9203d435e4005894211fc28784770a2221dc169813500c20be40d088eb00ca01143ae870507260b2c221875307b60aa409483bf000a007403e834f12c5010e35686a301ea12bc43b80f701cd005600980cd01121d4400a86e2804b0004008803f0026033404480250daa1d343a886a103061d3c47784770196144435d829f022900960008011019a009436f869505a6060c370834b08fe143c253817d0d9d00960008011034600940c1804301ce032c07286c88087004c06681830342010c022816880871ab42698505014606d2012c001002200fc00980cd011200560c180508027004c36a812f0dd9004e00980cd002a0094018c0cb0d61009600a812f01961aca00ac2f9017600540c1812f02ed005636686d7045a010a009c013004a03340c18135002a005c1ba847710ee00c427981ba80631bbc3d686e68027004c012c0cb0d6204bc3594013819a04d40d1818302fa005416980b508ee11fc43b850f002e004c45780db05e6020c36688bf00620f843724017829e1bea00ac695025e1a5a009c0ad0dc61bf4388810f033a016a000c011007e004c0c680170112000439487370e7210e41688015004a1ae417f80c90d3a1cac05580570696080c17a822d08ee11ec2648511097212cc1248215070e006c38980470752245a023c19b05ea086c3b98451038e034c1ff82a305050096000872901121ce40d0818b0d3a01143954015831a1cdc39a80250d72032434e834b08fe143c4448014804b063439b80890e721cd4168811b002b0614380400181120634000874f0ea2) (q (ReplayFast.packedGroup 5 0x1a8434f816d04761fa434a86a906f2001c0bf869c80170074002800d0012003c005806c801b000c011400b852a03843a64005800a0034175801105920c3426b84d90a2211e40b8800b002e237c0354011801a0bac00e801f058e0c3426c847900160074002800d003e0b1c175830d09ae14440018012801b0074008800c800b000c00282c9002a0bac18684d908f202d40b8813511261b5200cc0e10e9d005600e8005002305c400c8014800b0044012802702fe000c00283070d2a0084354801b06b1009e01282c7001a0bac18684d910f2129c00186aa804b007400fc0030d5900760c180108033005c17388930dc5004e237869a8023000c4a6400d80060032005c00302e200c2004c013000700440c7804300061c3c16380090e0200140078703020608ec4ad894b0752103446486fe8013063c02180030e1e0b1c00880c70d6a0684034870480070044004800b058e00d4001801d00860c1c0078103010a00e400c87190e2a08ec019804a801700240088003031e1c8c04280148013009c00482c7031e0044175830f00160056007806c8017135c2888009058e000c00e83c70022001408f801708de00fc06386b7034201a40054009831e060439b4003803a0044002818b0012007c1638035002a08cc3ad800300361af2001c1a3000500560cb80150009007e0c7807c80130604082818b0da615040c7802500da007c163801d078e00441758005023e0c3c02a84d90d7221e449888c7088a0f0c038806f0e6a0f6c004872c804b0094013c23b03021ca2012c1810316007c0958011003a0f1c002811f0a821b4c39a805500361ae200fc18f0022001439b80c7053e1b2200ec01d02e200da00ec005031e025400882eb0a0e0c3c26b801d0f4e031c362801f0d910076023873280331c3404287208023005c00886cb0172005c0c581330dc500461768017000a003c3a88103058a08ec18784d710ee23c4392801900f200440bf8738803302ec0134015805a0db2008c017027a072449240058022001400786f2800b00140088017008a1bf2002c005018e00141378011002a005c014801d00561a5c377804d05920064012814d010d007600e8029800a09bc0088015002e0c1c01486fd0dde1ba40268233026e1bdc0c786fb058e01d4019c95b09b20ea443c837b088e001c1c382ab048a0f3a014c01100521bc2015c011014d00a60028015002200e40c786fa803b004400280150d2e007437840258d9a04cc37440118022009404686a301c21d0a012c005018e004404681310e5500460088012803b01044a440138026005c00786af0ea200ec0474013802e0b24162878e8023) (ReplayFast.packedGroup 2 0x4021800302e2001402886ce800700140018698800b0024175800b003a00141468003001e01b4149800d0032038439d801106f2001c04f802e800f001c0bf8728800f027c003401181c20bac00185070e9600bc09b817f008d003617580030d5a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14389 : (runProg 6 (evenMask 217) (s14389,get4 s14389 0) p14389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h84 h88 h94 h102 h103 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14389 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z6912,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1866,Z3005,(R Z4479 u102 102)⟩,⟨(R u24 (R u8 Z359 8) 24),Z2235,Z3460,Z4688⟩,⟨(R u84 Z1031 84),(R u109 Z2420 109),Z3866,(R (R Z4980 u12 12) u76 76)⟩,⟨(R u94 (R u93 Z1529 93) 94),(R u49 Z2682 49),(R (R Z4118 u12 12) u76 76),(R (R Z5054 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7002,(R u1 Z44 1),(R u1 Z44 1)⟩,Z2001,Z3049,Z4543⟩,⟨(R Z533 u12 12),Z2273,Z3616,(R (R (R Z4912 u12 12) u76 76) u102 102)⟩,⟨(R u24 Z1154 24),(R u80 Z2479 80),(R (R Z4052 u12 12) u76 76),(R (R Z4999 u12 12) u76 76)⟩,⟨(R u29 Z1569 29),Z2782,Z4188,Z5516⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7162 u64 64) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u8 Z2050 8),Z3158,(R Z4612 u102 102)⟩,⟨(R u80 Z755 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3710,(R (R Z4931 u12 12) u76 76)⟩,⟨Z1322,(R u113 Z2521 113),(R (R Z4077 u12 12) u76 76),(R (R Z5019 u12 12) u76 76)⟩,⟨(R Z1761 u102 102),Z2822,Z4318,(R Z5731 u103 103)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z7767 u64 64) u128 128),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,Z2180,Z3331,(R Z4644 u103 103)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2365 109),Z3763,(R (R Z4964 u12 12) u76 76)⟩,⟨Z1414,(R u49 Z2586 49),(R (R Z4096 u12 12) u76 76),(R (R Z5036 u12 12) u76 76)⟩,⟨Z1823,Z2959,Z4403,Z6755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6961,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1936,Z3016,Z4491⟩,⟨(R u24 (R u8 Z372 8) 24),Z2240,Z3467,Z4722⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z2456 u64 64),Z3875,(R (R Z4986 u12 12) u76 76)⟩,⟨(R u94 (R u93 Z1533 93) 94),Z2742,Z4130,Z5110⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7009,(R u65 Z65 65),(R u65 Z65 65)⟩,Z2032,Z3062,Z4583⟩,⟨(R Z562 u76 76),Z2280,Z3633,(R (R Z4917 u12 12) u76 76)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R u49 Z2505 49),(R (R Z4062 u12 12) u76 76),(R (R (R Z5003 u12 12) u76 76) u102 102)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z2787,Z4216,Z5577⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7257,(R u65 Z130 65),(R u65 Z130 65)⟩,Z2083,(R (R Z3205 u125 125) u128 128),(R Z4620 u102 102)⟩,⟨(R u80 Z807 80),(R u45 Z2333 45),Z3733,(R (R Z4935 u12 12) u76 76)⟩,⟨(R Z1357 u89 89),(R u49 Z2527 49),(R (R Z4082 u12 12) u76 76),(R (R (R Z5024 u12 12) u76 76) u102 102)⟩,⟨Z1770,Z2869,Z4342,(R Z5822 u103 103)⟩⟩,⟨⟨⟨(R u8 Z309 8),(R (R Z7802 u64 64) u128 128),(R u8 Z309 8),(R u8 Z309 8)⟩,Z2186,Z3339,Z4660⟩,⟨(R u84 Z922 84),(R u45 Z2384 45),Z3769,(R (R Z4968 u12 12) u76 76)⟩,⟨(R u84 Z1441 84),(R u113 Z2613 113),(R (R Z4103 u12 12) u76 76),(R (R Z5042 u12 12) u76 76)⟩,⟨Z1828,Z2975,Z4427,(R (R Z6868 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6970 u64 64) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1945,Z3026,Z4510⟩,⟨Z492,Z2245,Z3525,Z4732⟩,⟨Z1065,(R (R Z2460 u16 16) u64 64),Z3880,(R (R Z4990 u12 12) u76 76)⟩,⟨(R u29 Z1554 29),Z2750,(R Z4155 u102 102),(R Z5214 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7017,(R u1 Z100 1),(R u1 Z100 1)⟩,Z2038,(R Z3100 u128 128),(R (R Z4591 u102 102) u103 103)⟩,⟨(R Z693 u16 16),(R u45 Z2297 45),Z3672,(R (R Z4922 u12 12) u76 76)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R u113 Z2509 113),(R (R Z4067 u12 12) u76 76),(R (R Z5007 u12 12) u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z2801,Z4231,Z5593⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z7521 u64 64) u128 128),(R u1 Z206 1),(R u1 Z206 1)⟩,Z2146,Z3237,(R Z4627 u103 103)⟩,⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R u45 Z2337 45),Z3739,(R (R Z4954 u12 12) u76 76)⟩,⟨Z1382,(R u113 Z2554 113),(R (R (R Z4086 u12 12) u76 76) u102 102),(R (R (R Z5028 u12 12) u76 76) u102 102)⟩,⟨(R Z1814 u103 103),(R (R Z2890 u88 88) u128 128),Z4358,(R (R Z6651 u64 64) u128 128)⟩⟩,⟨⟨Z343,Z2198,Z3357,Z4667⟩,⟨(R u84 Z967 84),(R u45 Z2394 45),Z3799,(R (R Z4972 u12 12) u76 76)⟩,⟨(R u84 Z1454 84),(R u113 Z2617 113),(R (R Z4108 u12 12) u76 76),(R (R Z5046 u12 12) u76 76)⟩,⟨Z1833,Z2986,Z4442,Z6891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6994,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1984,Z3035,Z4528⟩,⟨(R Z507 u76 76),Z2254,Z3591,(R (R Z4908 u12 12) u76 76)⟩,⟨(R u24 Z1111 24),(R u80 Z2470 80),Z3885,(R (R Z4995 u12 12) u76 76)⟩,⟨(R u29 Z1565 29),Z2771,Z4176,Z5454⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7035 u64 64) u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,Z2044,(R u45 (R u29 Z3115 29) 45),(R Z4602 u102 102)⟩,⟨(R u80 Z712 80),(R u45 Z2312 45),Z3680,(R (R Z4926 u12 12) u76 76)⟩,⟨(R u29 Z1255 29),(R u113 Z2516 113),(R (R Z4072 u12 12) u76 76),(R (R Z5011 u12 12) u76 76)⟩,⟨Z1723,Z2815,Z4247,Z5646⟩⟩,⟨⟨⟨(R u8 Z263 8),(R (R Z7731 u64 64) u128 128),(R u8 Z263 8),(R u8 Z263 8)⟩,Z2156,(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z4636 u103 103)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2358 109),Z3759,(R (R Z4960 u12 12) u76 76)⟩,⟨(R (R Z1408 u89 89) u95 95),(R u113 Z2558 113),(R (R (R Z4091 u12 12) u76 76) u103 103),(R (R (R Z5032 u12 12) u76 76) u103 103)⟩,⟨Z1819,(R (R Z2942 u89 89) u125 125),(R Z4388 u102 102),(R (R Z6730 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z2212,Z3452,Z4682⟩,⟨(R u84 Z1018 84),(R u45 Z2398 45),Z3854,(R (R Z4976 u12 12) u76 76)⟩,⟨(R u29 Z1476 29),Z2671,(R (R Z4112 u12 12) u76 76),(R (R Z5050 u12 12) u76 76)⟩,⟨Z1862,Z2993,Z4452,Z6896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6946,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u45 Z1873 45),Z3006,(R Z4483 u103 103)⟩,⟨(R u24 (R u8 Z363 8) 24),Z2236,Z3462,Z4703⟩,⟨(R u84 Z1035 84),(R u109 Z2421 109),Z3868,(R (R (R Z4982 u12 12) u76 76) u102 102)⟩,⟨(R u94 (R u93 Z1530 93) 94),(R u113 Z2708 113),(R (R Z4119 u12 12) u76 76),(R (R Z5055 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7003,(R u1 Z45 1),(R u1 Z45 1)⟩,Z2003,Z3052,(R Z4559 u103 103)⟩,⟨Z550,Z2274,Z3618,(R (R (R Z4913 u12 12) u76 76) u103 103)⟩,⟨Z1193,(R Z2482 u128 128),(R (R Z4054 u12 12) u76 76),(R (R Z5000 u12 12) u76 76)⟩,⟨Z1606,(R Z2783 u102 102),Z4199,Z5532⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7171 u64 64) u128 128),(R u65 Z127 65),(R u65 Z127 65)⟩,Z2073,(R Z3179 u64 64),(R Z4615 u102 102)⟩,⟨(R u80 Z759 80),(R u45 Z2330 45),Z3716,(R (R Z4932 u12 12) u76 76)⟩,⟨Z1323,(R u49 Z2523 49),(R (R Z4078 u12 12) u76 76),(R (R (R (R Z5021 u12 12) u76 76) u102 102) u103 103)⟩,⟨Z1762,Z2831,Z4326,(R Z5761 u103 103)⟩⟩,⟨⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z7775 u64 64) u128 128),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,Z2183,Z3333,(R Z4647 u103 103)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2381 u102 102),Z3764,(R (R Z4965 u12 12) u76 76)⟩,⟨Z1417,(R u49 Z2589 49),(R (R Z4099 u12 12) u76 76),(R (R Z5037 u12 12) u76 76)⟩,⟨Z1825,Z2962,Z4412,Z6756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6962,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1937,Z3017,Z4502⟩,⟨(R (R u8 Z375 8) u16 16),Z2241,Z3489,Z4724⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z2457 u16 16),Z3876,(R (R Z4987 u12 12) u76 76)⟩,⟨(R u94 (R u93 Z1534 93) 94),Z2743,Z4143,Z5122⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7011,(R u65 Z71 65),(R u65 Z71 65)⟩,Z2033,Z3068,Z4584⟩,⟨(R u45 (R u29 Z628 29) 45),Z2282,Z3641,(R (R Z4918 u12 12) u76 76)⟩,⟨(R (R Z1199 u88 88) u95 95),(R u113 Z2506 113),(R (R Z4063 u12 12) u76 76),(R (R (R Z5004 u12 12) u76 76) u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z2795,(R Z4220 u102 102),Z5578⟩⟩,⟨⟨⟨Z141,(R (R Z7271 u64 64) u128 128),Z141,Z141⟩,(R u45 Z2084 45),(R Z3232 u64 64),(R Z4623 u103 103)⟩,⟨(R u80 Z813 80),(R u45 Z2334 45),Z3735,(R (R Z4936 u12 12) u76 76)⟩,⟨Z1360,(R u49 Z2532 49),(R (R Z4083 u12 12) u76 76),(R (R (R Z5025 u12 12) u76 76) u102 102)⟩,⟨Z1788,Z2872,Z4346,(R Z5827 u103 103)⟩⟩,⟨⟨⟨(R u8 Z310 8),(R (R Z7811 u64 64) u128 128),(R u8 Z310 8),(R u8 Z310 8)⟩,Z2187,Z3341,Z4662⟩,⟨Z934,(R u45 Z2385 45),Z3774,(R (R Z4969 u12 12) u76 76)⟩,⟨(R u84 Z1444 84),(R u113 Z2614 113),(R (R Z4104 u12 12) u76 76),(R (R Z5043 u12 12) u76 76)⟩,⟨Z1829,Z2978,Z4432,Z6884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6987,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1946,Z3030,(R Z4519 u102 102)⟩,⟨Z503,Z2247,Z3531,(R (R Z4904 u12 12) u76 76)⟩,⟨Z1095,(R (R Z2461 u16 16) u64 64),Z3881,(R (R Z4991 u12 12) u76 76)⟩,⟨(R u29 Z1555 29),Z2754,(R Z4156 u102 102),Z5426⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7021 u64 64) u128 128),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u8 Z2039 8),Z3102,(R (R Z4592 u102 102) u103 103)⟩,⟨(R (R Z694 u16 16) u30 30),(R u45 Z2298 45),Z3675,(R (R Z4923 u12 12) u76 76)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R u113 Z2510 113),(R (R Z4068 u12 12) u76 76),(R (R Z5008 u12 12) u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z2804,Z4240,(R Z5625 u103 103)⟩⟩,⟨⟨⟨Z247,(R (R Z7545 u64 64) u128 128),Z247,Z247⟩,Z2150,(R (R Z3258 u125 125) u128 128),(R Z4628 u103 103)⟩,⟨(R u80 (R Z826 u76 76) 80),(R u45 Z2338 45),Z3741,(R (R Z4955 u12 12) u76 76)⟩,⟨Z1396,(R u113 Z2555 113),(R (R (R Z4087 u12 12) u76 76) u102 102),(R (R (R Z5029 u12 12) u76 76) u103 103)⟩,⟨Z1815,(R (R Z2891 u88 88) u128 128),Z4362,Z6713⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z2199,Z3395,Z4668⟩,⟨(R u84 Z969 84),(R u45 Z2395 45),Z3820,(R (R Z4973 u12 12) u76 76)⟩,⟨(R u84 Z1457 84),(R Z2651 u20 20),(R (R Z4109 u12 12) u76 76),(R (R Z5047 u12 12) u76 76)⟩,⟨Z1834,Z2988,Z4443,Z6892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6995,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1998,Z3044,Z4531⟩,⟨(R Z509 u76 76),Z2269,Z3613,(R (R Z4909 u12 12) u76 76)⟩,⟨(R Z1120 u30 30),Z2472,Z3886,(R (R Z4996 u12 12) u76 76)⟩,⟨(R u29 Z1566 29),Z2773,Z4183,(R Z5464 u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7148,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u8 Z2045 8),(R u45 (R u29 Z3121 29) 45),(R Z4604 u102 102)⟩,⟨Z724,(R u109 Z2313 109),Z3682,(R (R (R Z4928 u12 12) u76 76) u102 102)⟩,⟨Z1307,(R u113 Z2517 113),(R (R Z4074 u12 12) u76 76),(R (R (R Z5012 u12 12) u76 76) u102 102)⟩,⟨Z1736,Z2817,Z4248,(R Z5680 u103 103)⟩⟩,⟨⟨⟨Z267,(R (R Z7740 u64 64) u128 128),Z267,Z267⟩,Z2157,(R (R Z3263 u95 95) u125 125),(R Z4639 u103 103)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z2359 109),Z3760,(R (R Z4961 u12 12) u76 76)⟩,⟨(R (R Z1409 u89 89) u95 95),Z2574,(R (R (R Z4092 u12 12) u76 76) u103 103),(R (R (R Z5033 u12 12) u76 76) u103 103)⟩,⟨Z1820,Z2946,(R Z4392 u103 103),Z6740⟩⟩,⟨⟨(R Z352 u103 103),Z2217,Z3455,Z4684⟩,⟨(R u84 Z1019 84),(R u109 Z2409 109),Z3856,(R (R Z4977 u12 12) u76 76)⟩,⟨(R (R u29 Z1483 29) u30 30),(R u84 Z2672 84),(R (R Z4114 u12 12) u76 76),(R (R Z5051 u12 12) u76 76)⟩,⟨Z1863,Z2994,Z4458,(R (R Z6900 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6954,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1920 u102 102) u103 103),Z3009,Z4487⟩,⟨(R u24 (R u8 Z365 8) 24),Z2238,Z3464,Z4715⟩,⟨(R (R u84 Z1036 84) u88 88),(R u109 Z2424 109),Z3873,(R (R (R Z4983 u12 12) u76 76) u103 103)⟩,⟨(R u94 (R u93 Z1531 93) 94),(R u113 Z2719 113),(R (R Z4120 u12 12) u76 76),(R (R Z5056 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7004,(R u65 Z62 65),(R u65 Z62 65)⟩,Z2030,Z3055,(R Z4560 u103 103)⟩,⟨Z555,Z2276,Z3619,(R (R Z4915 u12 12) u76 76)⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R u49 Z2497 49),(R (R Z4055 u12 12) u76 76),(R (R Z5001 u12 12) u76 76)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R Z2784 u102 102),Z4204,Z5570⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7248,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R Z3181 u30 30) u64 64),(R Z4616 u102 102)⟩,⟨(R (R Z776 u77 77) u95 95),(R u45 Z2331 45),Z3718,(R (R Z4933 u12 12) u76 76)⟩,⟨Z1327,(R u49 Z2525 49),(R (R Z4079 u12 12) u76 76),(R (R (R Z5022 u12 12) u76 76) u102 102)⟩,⟨(R Z1763 u102 102),(R Z2834 u103 103),Z4329,(R (R Z5795 u102 102) u103 103)⟩⟩,⟨⟨⟨Z300,(R (R Z7781 u64 64) u128 128),Z300,Z300⟩,Z2184,Z3335,(R Z4648 u103 103)⟩,⟨(R Z906 u20 20),Z2382,Z3765,(R (R Z4966 u12 12) u76 76)⟩,⟨Z1420,(R u49 Z2591 49),(R (R Z4100 u12 12) u76 76),(R (R Z5039 u12 12) u76 76)⟩,⟨Z1826,Z2964,Z4415,(R (R Z6847 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6964,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1940,Z3018,Z4506⟩,⟨Z459,Z2242,Z3496,Z4726⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z2458 u16 16) u64 64),Z3878,(R (R Z4988 u12 12) u76 76)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z2748,Z4147,(R Z5163 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7015 u64 64) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u8 Z2034 8),(R Z3075 u64 64),Z4587⟩,⟨(R u45 (R u29 Z634 29) 45),Z2285,Z3642,(R (R Z4919 u12 12) u76 76)⟩,⟨(R u24 Z1203 24),(R u113 Z2507 113),(R (R Z4064 u12 12) u76 76),(R (R Z5005 u12 12) u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z2796,(R Z4224 u103 103),Z5579⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z7291 u64 64) u128 128),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u109 Z2110 109),(R Z3234 u64 64),(R Z4624 u103 103)⟩,⟨(R u80 Z819 80),(R u45 Z2335 45),Z3737,(R (R Z4952 u12 12) u76 76)⟩,⟨Z1370,(R u113 Z2549 113),(R (R Z4084 u12 12) u76 76),(R (R (R Z5026 u12 12) u76 76) u102 102)⟩,⟨Z1789,(R (R Z2888 u88 88) u128 128),Z4350,Z5852⟩⟩,⟨⟨⟨Z320,(R (R Z7814 u64 64) u128 128),Z320,Z320⟩,Z2188,Z3351,Z4664⟩,⟨Z936,(R u45 Z2386 45),Z3793,(R (R (R Z4970 u12 12) u76 76) u102 102)⟩,⟨Z1446,(R u113 Z2615 113),(R (R Z4106 u12 12) u76 76),(R (R Z5044 u12 12) u76 76)⟩,⟨Z1831,Z2984,(R Z4435 u102 102),Z6885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6992,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1948,Z3031,(R Z4523 u103 103)⟩,⟨Z504,Z2248,Z3575,(R (R Z4906 u12 12) u76 76)⟩,⟨(R u24 Z1107 24),Z2466,Z3882,(R (R (R Z4993 u12 12) u76 76) u102 102)⟩,⟨(R u29 Z1556 29),Z2762,(R Z4159 u103 103),(R Z5435 u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7026 u64 64) u128 128),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u8 Z2040 8),(R Z3103 u128 128),(R Z4594 u102 102)⟩,⟨(R (R Z695 u16 16) u30 30),(R u45 Z2299 45),Z3677,(R (R Z4924 u12 12) u76 76)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R u113 Z2513 113),(R (R Z4070 u12 12) u76 76),(R (R Z5009 u12 12) u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z2807,Z4243,(R Z5627 u103 103)⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R Z7565 u64 64) u128 128),(R u8 Z261 8),(R u8 Z261 8)⟩,Z2151,(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z4632 u103 103)⟩,⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R u45 Z2339 45),Z3756,(R (R (R Z4957 u12 12) u76 76) u102 102)⟩,⟨Z1406,(R u113 Z2556 113),(R (R (R Z4088 u12 12) u76 76) u102 102),(R (R (R Z5030 u12 12) u76 76) u103 103)⟩,⟨(R Z1817 u103 103),(R (R Z2892 u88 88) u128 128),Z4366,Z6723⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z2210,Z3428,Z4675⟩,⟨Z988,(R u45 Z2396 45),Z3821,(R (R Z4974 u12 12) u76 76)⟩,⟨(R Z1462 u76 76),(R Z2652 u20 20),(R (R Z4110 u12 12) u76 76),(R (R Z5048 u12 12) u76 76)⟩,⟨Z1838,Z2989,Z4446,Z6893⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6996,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1999,Z3046,Z4538⟩,⟨Z512,Z2270,Z3614,(R (R Z4910 u12 12) u76 76)⟩,⟨(R (R Z1144 u85 85) u88 88),(R u80 Z2474 80),(R (R Z4050 u12 12) u76 76),(R (R Z4997 u12 12) u76 76)⟩,⟨(R u29 Z1567 29),Z2775,Z4184,(R Z5465 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7151 u64 64) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u8 Z2046 8),(R u45 (R u29 Z3124 29) 45),(R Z4607 u102 102)⟩,⟨(R Z747 u16 16),(R u109 Z2314 109),Z3684,(R (R (R Z4929 u12 12) u76 76) u103 103)⟩,⟨Z1316,(R u113 Z2518 113),(R (R Z4075 u12 12) u76 76),(R (R Z5014 u12 12) u76 76)⟩,⟨Z1752,Z2818,Z4251,(R (R Z5717 u102 102) u103 103)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z7747 u64 64) u128 128),(R Z294 u72 72),(R Z294 u72 72)⟩,Z2164,Z3318,(R Z4640 u103 103)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u109 Z2361 109),Z3761,(R (R Z4962 u12 12) u76 76)⟩,⟨(R Z1410 u89 89),(R u49 Z2578 49),(R (R Z4094 u12 12) u76 76),(R (R (R Z5034 u12 12) u76 76) u103 103)⟩,⟨Z1821,Z2953,Z4396,Z6741⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z2220,Z3456,Z4686⟩,⟨(R u84 Z1024 84),(R u109 Z2411 109),Z3860,(R (R Z4978 u12 12) u76 76)⟩,⟨(R u94 (R u93 Z1527 93) 94),(R u84 Z2673 84),(R (R Z4115 u12 12) u76 76),(R (R Z5052 u12 12) u76 76)⟩,⟨Z1864,Z2997,Z4462,Z6907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6958 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1934,Z3011,Z4490⟩,⟨(R u24 (R u8 Z369 8) 24),Z2239,Z3465,Z4716⟩,⟨(R (R u84 Z1037 84) u88 88),Z2435,Z3874,(R (R Z4985 u12 12) u76 76)⟩,⟨(R u94 (R u93 Z1532 93) 94),Z2734,Z4123,Z5092⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7008 u64 64) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,Z2031,Z3056,Z4564⟩,⟨Z557,Z2279,Z3620,(R (R Z4916 u12 12) u76 76)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R u49 Z2502 49),(R (R Z4056 u12 12) u76 76),(R (R Z5002 u12 12) u76 76)⟩,⟨(R u94 (R u80 Z1644 80) 94),(R Z2786 u102 102),Z4215,Z5572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7249,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R Z3182 u30 30) u64 64),(R Z4618 u102 102)⟩,⟨(R u80 Z806 80),(R u45 Z2332 45),Z3719,(R (R Z4934 u12 12) u76 76)⟩,⟨(R u94 Z1346 94),(R u49 Z2526 49),(R (R Z4080 u12 12) u76 76),(R (R (R Z5023 u12 12) u76 76) u102 102)⟩,⟨Z1765,Z2840,(R Z4338 u103 103),(R Z5821 u103 103)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R Z7793 u64 64) u128 128),(R u8 Z308 8),(R u8 Z308 8)⟩,Z2185,Z3337,Z4656⟩,⟨(R Z907 u20 20),(R u45 Z2383 45),Z3767,(R (R Z4967 u12 12) u76 76)⟩,⟨Z1426,(R u113 Z2612 113),(R (R Z4101 u12 12) u76 76),(R (R Z5040 u12 12) u76 76)⟩,⟨Z1827,Z2965,Z4416,(R (R Z6855 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6966,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1943,Z3021,Z4508⟩,⟨Z478,Z2243,Z3498,Z4730⟩,⟨(R u29 Z1044 29),(R (R Z2459 u16 16) u64 64),Z3879,(R (R Z4989 u12 12) u76 76)⟩,⟨(R u94 (R u93 Z1536 93) 94),Z2749,Z4152,(R Z5164 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7016,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u8 Z2037 8),(R Z3099 u128 128),Z4588⟩,⟨Z671,(R Z2293 u76 76),Z3671,(R (R Z4920 u12 12) u76 76)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R u113 Z2508 113),(R (R Z4066 u12 12) u76 76),(R (R Z5006 u12 12) u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z2797,Z4228,Z5580⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z7520,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z2136,(R Z3235 u64 64),(R Z4626 u103 103)⟩,⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R u45 Z2336 45),Z3738,(R (R Z4953 u12 12) u76 76)⟩,⟨Z1376,(R u113 Z2551 113),(R (R (R Z4085 u12 12) u76 76) u102 102),(R (R (R Z5027 u12 12) u76 76) u102 102)⟩,⟨(R Z1812 u103 103),(R Z2889 u88 88),Z4354,(R (R Z6599 u64 64) u128 128)⟩⟩,⟨⟨Z340,Z2189,Z3352,Z4666⟩,⟨(R Z959 u20 20),(R u45 Z2393 45),Z3794,(R (R (R Z4971 u12 12) u76 76) u103 103)⟩,⟨(R u84 Z1448 84),(R u113 Z2616 113),(R (R Z4107 u12 12) u76 76),(R (R Z5045 u12 12) u76 76)⟩,⟨Z1832,Z2985,(R Z4440 u103 103),Z6887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6993,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1983,Z3032,Z4527⟩,⟨(R Z506 u76 76),Z2250,Z3589,(R (R Z4907 u12 12) u76 76)⟩,⟨(R u24 Z1108 24),(R u80 Z2468 80),Z3884,(R (R (R Z4994 u12 12) u76 76) u103 103)⟩,⟨(R u29 Z1557 29),Z2764,(R Z4160 u103 103),Z5438⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7030 u64 64) u128 128),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u8 Z2043 8),(R Z3104 u128 128),(R Z4596 u102 102)⟩,⟨(R u80 Z710 80),(R u45 Z2306 45),Z3679,(R (R Z4925 u12 12) u76 76)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R u113 Z2514 113),(R (R Z4071 u12 12) u76 76),(R (R Z5010 u12 12) u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z2810,Z4244,Z5644⟩⟩,⟨⟨⟨(R u8 Z262 8),(R (R Z7711 u64 64) u128 128),(R u8 Z262 8),(R u8 Z262 8)⟩,Z2152,(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z4635 u103 103)⟩,⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R u109 Z2356 109),Z3758,(R (R (R Z4958 u12 12) u76 76) u103 103)⟩,⟨(R (R Z1407 u89 89) u95 95),(R u113 Z2557 113),(R (R (R Z4090 u12 12) u76 76) u103 103),(R (R (R Z5031 u12 12) u76 76) u103 103)⟩,⟨Z1818,(R u49 Z2895 49),Z4370,Z6724⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z2211,Z3451,Z4679⟩,⟨(R u84 Z1017 84),(R u45 Z2397 45),Z3830,(R (R Z4975 u12 12) u76 76)⟩,⟨(R u29 Z1475 29),Z2665,(R (R Z4111 u12 12) u76 76),(R (R Z5049 u12 12) u76 76)⟩,⟨Z1860,Z2991,Z4447,Z6894⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z7000 u64 64) u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,Z2000,Z3047,Z4539⟩,⟨Z531,Z2271,Z3615,(R (R Z4911 u12 12) u76 76)⟩,⟨Z1148,(R u80 Z2476 80),(R (R Z4051 u12 12) u76 76),(R (R Z4998 u12 12) u76 76)⟩,⟨(R u29 Z1568 29),(R Z2781 u102 102),Z4187,(R Z5481 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7157 u64 64) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u8 Z2048 8),(R u45 (R u29 Z3125 29) 45),(R Z4608 u102 102)⟩,⟨(R Z748 u16 16),(R u109 Z2318 109),Z3708,(R (R Z4930 u12 12) u76 76)⟩,⟨Z1321,(R u113 Z2519 113),(R (R Z4076 u12 12) u76 76),(R (R Z5016 u12 12) u76 76)⟩,⟨(R Z1760 u102 102),Z2820,Z4314,(R Z5725 u103 103)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z7753 u64 64) u128 128),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,Z2171,Z3328,(R Z4643 u103 103)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u109 Z2362 109),Z3762,(R (R Z4963 u12 12) u76 76)⟩,⟨Z1413,(R u49 Z2579 49),(R (R Z4095 u12 12) u76 76),(R (R (R Z5035 u12 12) u76 76) u103 103)⟩,⟨Z1822,Z2958,Z4399,Z6754⟩⟩,⟨⟨(R u8 Z357 8),Z2223,Z3458,Z4687⟩,⟨(R u84 Z1025 84),(R u109 Z2412 109),Z3861,(R (R Z4979 u12 12) u76 76)⟩,⟨(R u94 (R u93 Z1528 93) 94),(R u84 Z2674 84),(R (R Z4116 u12 12) u76 76),(R (R Z5053 u12 12) u76 76)⟩,⟨Z1865,Z2999,Z4466,Z6909⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14389 ok14389)
