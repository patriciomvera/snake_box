import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s41643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 891803996086911014) (lf 57349)) (node (lf 1368227) (lf 963880277192015907) (lf 1368227) (lf 1368227)) (node (lf 14295867593) (lf 7822239229252087496734) (lf 14295867593) (lf 14295867593)) (node (lf 16443547813) (lf 117659958689846) (lf 16443547813) (lf 16443547813))) (node (node (lf 1188989884648439812) (lf 3506491) (lf 1071984265065775208) (lf 1188989884648439812)) (node (lf 3020251173) (lf 105564391735360) (lf 3020251173) (lf 3020251173)) (node (lf 14832771277) (lf 963870387090407478) (lf 14832771277) (lf 14832771277)) (node (lf 130307900154029) (lf 123158724870216) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961593105863866925062) (lf 3195253) (lf 9076536752677232869390) (lf 9961593105863866925062)) (node (lf 64325255864371) (lf 13422952520) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003799) (lf 7822284272944942678060) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298276040563618382004) (lf 1130494775062216712) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10256777044239291965446) (lf 98967321337908) (lf 140751447654456) (lf 10256777044239291965446)) (node (lf 2056381) (lf 7379562406379015110684) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 116559910174766) (lf 6510338135) (lf 6510338135)) (node (lf 1040507) (lf 1130534357884059662) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1204359) (lf 3211543) (lf 138001997414456) (lf 1204359)) (node (lf 125905424130181) (lf 14362001443) (lf 125905424130181) (lf 125905424130181)) (node (lf 98530627489893313900199942) (lf 954849988058923038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257831) (lf 918839882334961728) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490266249) (lf 3293515) (lf 1130538762238869612) (lf 13490266249)) (node (lf 1062944631225090188) (lf 954857688666898476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197523471) (lf 1135019267558703180) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503516619794991923246) (lf 138552156323916) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 114908697059465) (lf 3539325) (lf 7674584207470803320854) (lf 114908697059465)) (node (lf 846776247694688404) (lf 139647641436238) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120967255) (lf 11543363628) (lf 8120967255) (lf 8120967255)) (node (lf 113039213253971786519461942) (lf 1130537656016338952) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 7896026205551422750854) (lf 954857684640227372) (lf 1153051260938453072) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 1144000075715428380) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 9371765743541136310324) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 1062934734143586324) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3178789) (lf 936857584546742342) (lf 10000375941)) (node (lf 100616656707719) (lf 17046683715) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047028807) (lf 136350046027806) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 117660629778496) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42333143932933) (lf 3539291) (lf 7674584199774221926408) (lf 42333143932933)) (node (lf 96218744414351) (lf 864790094165835828) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159329734800) (lf 1117015864165466208) (lf 123159329734800) (lf 123159329734800)) (node (lf 16309182643) (lf 123159530176596) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 100065222352950) (lf 140748494667812) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 756691609286066204) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 7084369475098456277038) (lf 1810587) (lf 1810587)) (node (lf 140204310323383) (lf 137998104985612) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 51129237020685) (lf 819754092724666420) (lf 51129237020685) (lf 51129237020685)) (node (lf 9298023808193998979228) (lf 963862689837924382) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 876611) (lf 9371846808334429126708) (lf 876611) (lf 876611)) (node (lf 9408965512754617893054) (lf 1062934734277804054) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4765048839) (lf 3211569) (lf 1044949473161969744) (lf 4765048839)) (node (lf 127554691580068) (lf 1134992877669023772) (lf 127554691580068) (lf 127554691580068)) (node (lf 1044949476249747592) (lf 819750800967778350) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 9298077857433082495048) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 3178857) (lf 1153012773467504652) (lf 112710479093893)) (node (lf 1466419) (lf 12214992950) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 7527082324569524437036) (lf 5704933397) (lf 5704933397)) (node (lf 136905641320629) (lf 138555109113976) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14295408773) (lf 139647641436227) (lf 9076861023945032040484) (lf 14295408773)) (node (lf 35737953558581) (lf 7895981168451274506268) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820749) (lf 9371810776238875213870) (lf 6241820749) (lf 6241820749)) (node (lf 8121131113) (lf 698140415144149006) (lf 8121131113) (lf 8121131113))) (node (node (lf 1302685) (lf 1135007169977434147) (lf 1302685) (lf 1302685)) (node (lf 12819292335) (lf 7895990176750040891422) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 7896071254737473241142) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 936838892849070116) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 90119) (lf 3195149) (lf 1044926383417786406) (lf 90119)) (node (lf 29140078338053) (lf 1135017065582231619) (lf 29140078338053) (lf 29140078338053)) (node (lf 14295834757) (lf 9297978755151535980574) (lf 14295834757) (lf 14295834757)) (node (lf 7986815079) (lf 9371954895824997842998) (lf 7986815079) (lf 7986815079))) (node (node (lf 92918464454791) (lf 3408193) (lf 1108013062084804712) (lf 92918464454791)) (node (lf 3020201997) (lf 117659019640918) (lf 3020201997) (lf 3020201997)) (node (lf 15906611405) (lf 1135007172930797622) (lf 15906611405) (lf 15906611405)) (node (lf 139104127393965) (lf 9372062992111659581512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911371) (lf 3162487) (lf 9076861011850404134926) (lf 96217938911371)) (node (lf 64325255864341) (lf 112159850348620) (lf 64325255864341) (lf 64325255864341)) (node (lf 122609976533143) (lf 9298023798844391161900) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 891787501265010696) (lf 2023543) (lf 2023543))) (node (node (lf 10671546503) (lf 109962437656611) (lf 140753461166136) (lf 10671546503)) (node (lf 2056383) (lf 105563585773596) (lf 2056383) (lf 2056383)) (node (lf 6376054863) (lf 123156980039726) (lf 6376054863) (lf 6376054863)) (node (lf 2056427) (lf 140754333843470) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335443) (lf 3375389) (lf 138004279394360) (lf 1335443)) (node (lf 8412490009117514285188) (lf 1144031961552699459) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 1134993975838097438) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 9298077853035035983936) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885804043) (lf 3457359) (lf 1108016360619688046) (lf 2885804043)) (node (lf 1433647) (lf 1144008873016803372) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1376334) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 14362001486) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14026940557) (lf 3441023) (lf 140747555143702) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 1135023663994601556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691900407449786155080) (lf 9298113870836938735660) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 136905775538391) (lf 140746615382024) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1220745) (lf 819750800632234030) (lf 9076861061328427384936) (lf 1220745)) (node (lf 4094009373) (lf 117658213859356) (lf 4094009373) (lf 4094009373)) (node (lf 141302345490641) (lf 7896071253637961613364) (lf 141302345490641) (lf 141302345490641)) (node (lf 115457101795695841518534718) (lf 140747891441684) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1220741) (lf 3309861) (lf 1062958374113345606) (lf 1220741)) (node (lf 127005875364007) (lf 711654512695427100) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416009) (lf 9372080983420424912926) (lf 5436416009) (lf 5436416009)) (node (lf 128108474212521) (lf 123158187999296) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81000834017453136196747268) (lf 3440993) (lf 1153030365385375752) (lf 81000834017453136196747268)) (node (lf 131403384938639) (lf 954862086713409588) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 16912810108) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415221) (lf 139652204838996) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004465157) (lf 10939924558) (lf 8781541981979301953572) (lf 29139004465157)) (node (lf 100617327796375) (lf 810740302372831260) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826971) (lf 8264961095818015064110) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968363702) (lf 1044920335097200652) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10537312397) (lf 963869282075697204) (lf 10537312397) (lf 10537312397)) (node (lf 4362592287) (lf 6715389548831227346974) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 12080234548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358969569) (lf 1130537656955863062) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13355786375) (lf 3277107) (lf 1130533262801600592) (lf 13355786375)) (node (lf 127554691563656) (lf 864777999537930270) (lf 127554691563656) (lf 127554691563656)) (node (lf 13758980235) (lf 1008901985317683246) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1008916274136858696) (lf 16040943787) (lf 16040943787))) (node (node (lf 7526974222789667537028) (lf 3309929) (lf 9076861010750892507148) (lf 7526974222789667537028)) (node (lf 3691405331) (lf 900825488254632000) (lf 3691405331) (lf 3691405331)) (node (lf 14295916693) (lf 9297969755648862617644) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028069) (lf 138004682096667) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117110136348821) (lf 864777994370547742) (lf 1153030367398641702) (lf 117110136348821)) (node (lf 1405189058262908980) (lf 9371720694350722990108) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6241755165) (lf 7896107279136445759534) (lf 6241755165) (lf 6241755165)) (node (lf 141303956300021) (lf 738668412469018638) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1286289) (lf 105558351306816) (lf 1286289) (lf 1286289)) (node (lf 17114325167) (lf 9371729702649489375262) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 9371810780636921724982) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 1130531060825522212) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548875) (lf 3211535) (lf 1071947981182058534) (lf 548875)) (node (lf 10773348927599370608674) (lf 1144026463994478659) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125358554317000) (lf 105563719991326) (lf 125358554317000) (lf 125358554317000)) (node (lf 7449927751) (lf 7527172407557188288576) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731907717) (lf 3547567) (lf 140754334580840) (lf 9731907717)) (node (lf 59926403915789) (lf 138549740568700) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523139655) (lf 1116998271979421760) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135037413930401964) (lf 13690847308) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 783705509597364358) (lf 3342711) (lf 140747420925972) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 1135019265948090444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999917328870719638) (lf 7896107278036934131756) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440148023) (lf 1044920334828765192) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14429642887) (lf 136350717468792) (lf 9076861042636729712710) (lf 14429642887)) (node (lf 1400987) (lf 109961632350236) (lf 1400987) (lf 1400987)) (node (lf 6375989279) (lf 139649654702126) (lf 6375989279) (lf 6375989279)) (node (lf 14020088513050138345532) (lf 747682760227078164) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 138004682096696) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 1135030262339436640) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126458200129735) (lf 9150539910550412492830) (lf 126458200129735) (lf 126458200129735)) (node (lf 1908841) (lf 12885540928) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3178841) (lf 140753863925876) (lf 13624254603)) (node (lf 3154436111) (lf 95667175931950) (lf 3154436111) (lf 3154436111)) (node (lf 53331750395977) (lf 963886879764824148) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983726) (lf 1144037459110920270) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675923) (lf 11275468835) (lf 1153055655092715542) (lf 1543675923)) (node (lf 31339772796951) (lf 15033565280) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549304248956272712) (lf 9371909854331165917228) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 140204444672183) (lf 698136016963354636) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 253979) (lf 1008901980485435427) (lf 9076897092324469669996) (lf 253979)) (node (lf 12953559213) (lf 138548935098396) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 9298023803242437673012) (lf 843877) (lf 843877)) (node (lf 141304358887647) (lf 747682760361295894) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1543577607) (lf 3260711) (lf 1098987171132375110) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 819740903752515612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 900814494748966956) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 138551351017536) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95118293049483) (lf 3539297) (lf 1153051256106614792) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 1135006071808557108) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309199059) (lf 1144052855092527228) (lf 16309199059) (lf 16309199059)) (node (lf 68727329300533) (lf 9371954913417183887446) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10537312403) (lf 123156242235488) (lf 8560226089090658467876) (lf 10537312403)) (node (lf 135802505322663) (lf 11275567132) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056395) (lf 7379562416274619760686) (lf 2056395) (lf 2056395)) (node (lf 9372058511608756486326) (lf 1071941932861472780) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551960965571011592206) (lf 1135006070465789987) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341879) (lf 7895981169550786134046) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 9150593965840568942644) (lf 1876131) (lf 1876131)) (node (lf 141304224751809) (lf 140754333909014) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 1107999865797787728) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 954849992085504030) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162635) (lf 819754099502661684) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792478765) (lf 1144024264971239496) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046286980976582788) (lf 3309933) (lf 6051207674188580175886) (lf 7527046286980976582788)) (node (lf 12148170899) (lf 12886081600) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 7822239236948668891180) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641205941) (lf 1130481580922486792) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 30238650327059) (lf 1134996726899245086) (lf 1153052357631524902) (lf 30238650327059)) (node (lf 499763) (lf 9297942725255005323292) (lf 499763) (lf 499763)) (node (lf 14832804045) (lf 918829986730311726) (lf 14832804045) (lf 14832804045)) (node (lf 1153058410315284712) (lf 137998239203342) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1843345) (lf 12886237248) (lf 1843345) (lf 1843345)) (node (lf 4362592313) (lf 7822230222052832739358) (lf 4362592313) (lf 4362592313)) (node (lf 15906709733) (lf 9150485880549023481910) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 1130534359360454692) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 140748629696550) (lf 1138821)) (node (lf 95119098552453) (lf 14227767331) (lf 95119098552453) (lf 95119098552453)) (node (lf 125358554316932) (lf 109961766567966) (lf 125358554316932) (lf 125358554316932)) (node (lf 6912794663) (lf 109964048269376) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490004101) (lf 3260743) (lf 1130537662727225452) (lf 13490004101)) (node (lf 130304812884133) (lf 864785696119324716) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 13423149128) (lf 44535523106831) (lf 44535523106831)) (node (lf 61030076637231) (lf 9298113888429124780108) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 79724190736521) (lf 3375485) (lf 1153055654958497812) (lf 79724190736521)) (node (lf 134702322573461) (lf 123154966773838) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798001593970114710) (lf 7822338316140471222316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162455) (lf 1130533257969762312) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118209782145171) (lf 810742495423397932) (lf 9003056057440805912656) (lf 118209782145171)) (node (lf 1548349) (lf 112160655638556) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 7896026217641687826484) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513900345131196) (lf 1130512368053829652) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 138005219033144) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 16912449571) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126458200121478) (lf 9150548917749667250206) (lf 126458200121478) (lf 126458200121478)) (node (lf 13282196222757368004680) (lf 116561118134336) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1155085) (lf 3342681) (lf 1152998479547695112) (lf 1155085)) (node (lf 61026049810471) (lf 1116988374764159022) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724066449) (lf 1117010366607327318) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662547) (lf 1135043453861691470) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 94567664214060) (lf 1153012775078117412) (lf 10134659219)) (node (lf 65424767508519) (lf 17046831230) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 139649520484396) (lf 1827037) (lf 1827037)) (node (lf 140204310421719) (lf 1130493675819008012) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269907) (lf 1116988376039227438) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 774711505488019486) (lf 16980091061) (lf 16980091061)) (node (lf 942183) (lf 7896107282434980642868) (lf 942183) (lf 942183)) (node (lf 9445881521099734106334) (lf 1130512368188047382) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617368583) (lf 3195179) (lf 1130538759688732742) (lf 2617368583)) (node (lf 128104447402149) (lf 85771571281948) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 11544100908) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 9372081002112122585152) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 3260771) (lf 7305649320498383061004) (lf 112709673787525)) (node (lf 167130062766124) (lf 918834389206007862) (lf 167130062766124) (lf 167130062766124)) (node (lf 16309182611) (lf 95669054717996) (lf 16309182611) (lf 16309182611)) (node (lf 112434528969722038816768052) (lf 9372062999808240975958) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10537312389) (lf 136350381768824) (lf 9076734923155465437220) (lf 10537312389)) (node (lf 1107989974220161174) (lf 6715389547731715719196) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321749) (lf 7896071250339426730030) (lf 6510321749) (lf 6510321749)) (node (lf 66528440393785) (lf 1107962482402443276) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10671546511) (lf 900819991971561526) (lf 10671546511) (lf 10671546511)) (node (lf 12953575607) (lf 7084333437505344225310) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 139650057355316) (lf 1990891) (lf 1990891)) (node (lf 9482770506747171569856) (lf 891802896575283236) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1122313) (lf 3309881) (lf 140751448006736) (lf 1122313)) (node (lf 11745452171) (lf 1144001176435408926) (lf 11745452171) (lf 11745452171)) (node (lf 14027432139) (lf 1116991674909655092) (lf 14027432139) (lf 14027432139)) (node (lf 13429788191944845590572) (lf 117661166649416) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 25840603750407) (lf 3309935) (lf 7674584203072756809742) (lf 25840603750407)) (node (lf 16308920467) (lf 918844284810657864) (lf 16308920467) (lf 16308920467)) (node (lf 7986667591) (lf 9371765739143089799212) (lf 7986667591) (lf 7986667591)) (node (lf 139104664330421) (lf 1130485978969063432) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256632915856606773254) (lf 95668786282531) (lf 1044949469739221048) (lf 10256632915856606773254)) (node (lf 1564861) (lf 100066027552796) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 963865983540903982) (lf 14832738461) (lf 14832738461)) (node (lf 140754200477928) (lf 1044920335231418382) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 319523) (lf 1144019866924638272) (lf 319523) (lf 319523)) (node (lf 140750441922748) (lf 9150395795362336374814) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443613413) (lf 1008906378532208694) (lf 16443613413) (lf 16443613413)) (node (lf 3383707) (lf 1130538757407031332) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 1130512369261789222) (lf 90117)) (node (lf 1400995) (lf 963880277192015939) (lf 1400995) (lf 1400995)) (node (lf 15369609417) (lf 8264961087021922041886) (lf 15369609417) (lf 15369609417)) (node (lf 1876133) (lf 9150548930943806783542) (lf 1876133) (lf 1876133))) (node (node (lf 145140366778374) (lf 3522875) (lf 1130534363923857512) (lf 145140366778374)) (node (lf 3020251149) (lf 109962438246472) (lf 3020251149) (lf 3020251149)) (node (lf 15906513101) (lf 1008906383364194358) (lf 15906513101) (lf 15906513101)) (node (lf 139104127590605) (lf 136352864600136) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96216999387275) (lf 3228021) (lf 1153012773601722382) (lf 96216999387275)) (node (lf 64324987412501) (lf 1117002668415320136) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 7896071249239915102252) (lf 65426780905495) (lf 65426780905495)) (node (lf 9150688575524852891828) (lf 85221278416904) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671546515) (lf 100066832859171) (lf 140753058463800) (lf 10671546515)) (node (lf 1564851) (lf 864776895597117468) (lf 1564851) (lf 1564851)) (node (lf 6510338127) (lf 8265105211006091182126) (lf 6510338127) (lf 6510338127)) (node (lf 2072827) (lf 1107970730014720014) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335431) (lf 3277079) (lf 114359611818040) (lf 1335431)) (node (lf 99517413499013) (lf 14362001475) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 963857187447881758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 7822338327135587500096) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379454313395251101828) (lf 3391821) (lf 140753327317100) (lf 7379454313395251101828)) (node (lf 1062952877763674252) (lf 11543904300) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100948774286038799349235726) (lf 1144026466813460556) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773485231) (lf 139651667968076) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026940559) (lf 3359103) (lf 8560027923010472411158) (lf 14026940559)) (node (lf 1098981675319574692) (lf 963886878154211412) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510256201) (lf 1116987273641574444) (lf 6510256201) (lf 6510256201)) (node (lf 113038991888536552793096246) (lf 1107970729612066824) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1237141) (lf 11543085091) (lf 1153052360450097232) (lf 1237141)) (node (lf 4094074925) (lf 116558702215196) (lf 4094074925) (lf 4094074925)) (node (lf 6510338129) (lf 7379562419573154644020) (lf 6510338129) (lf 6510338129)) (node (lf 14093884496544902529118) (lf 1071941933398343700) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074117765) (lf 3195173) (lf 1130517868967493702) (lf 11074117765)) (node (lf 127005875314855) (lf 1144050653250650179) (lf 127005875314855) (lf 127005875314855)) (node (lf 4899528713) (lf 138549069316126) (lf 4899528713) (lf 4899528713)) (node (lf 128108608430249) (lf 9150548936441364922432) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42334217805837) (lf 3318163) (lf 1153011673687425032) (lf 42334217805837)) (node (lf 131403384971431) (lf 900818891184865332) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159329702032) (lf 1135030262674980960) (lf 123159329702032) (lf 123159329702032)) (node (lf 9224480056519836713138) (lf 9371954912317672259668) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 109960827043875) (lf 7674737337554715590692) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 6420178592157042720796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 7379517380278345973806) (lf 1827027) (lf 1827027)) (node (lf 140204310192311) (lf 891797947766325260) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164980977407000588) (lf 864790088998453300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 11275583518) (lf 1564735) (lf 1564735)) (node (lf 876579) (lf 918833285265195060) (lf 876579) (lf 876579)) (node (lf 141304359002361) (lf 1130533258909286422) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 1130531063778312272) (lf 9597689991)) (node (lf 1044928033423917192) (lf 1144000076923781148) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302231115) (lf 900815594260594734) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 9371864833728054919240) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 3211625) (lf 140746884055052) (lf 112711552835717)) (node (lf 3691421747) (lf 1116992772810670134) (lf 3691421747) (lf 3691421747)) (node (lf 6241820693) (lf 7822230229749414133804) (lf 6241820693) (lf 6241820693)) (node (lf 139104664576213) (lf 139654620758136) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295670933) (lf 10940022812) (lf 1153051257985663012) (lf 14295670933)) (node (lf 66524279136309) (lf 94568469331996) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369941) (lf 7527172397661583638574) (lf 8389369941) (lf 8389369941)) (node (lf 66528306077753) (lf 1130485979371716622) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1302673) (lf 1135007169977540662) (lf 1302673) (lf 1302673)) (node (lf 12819292319) (lf 8264925058224903012382) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 8265006136212335362102) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 936838890701586468) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 1130531060959739942) (lf 155655)) (node (lf 55528894341157) (lf 1144024264971190339) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369674957) (lf 9371765731446508404766) (lf 15369674957) (lf 15369674957)) (node (lf 7047274567) (lf 136351656640566) (lf 7047274567) (lf 7047274567))) (node (node (lf 110510650499207) (lf 3440961) (lf 1108013059937321064) (lf 110510650499207)) (node (lf 7315234853) (lf 123156577779808) (lf 7315234853) (lf 7315234853)) (node (lf 14832738445) (lf 1144014372185554998) (lf 14832738445) (lf 14832738445)) (node (lf 1135037413930598604) (lf 9372081006510169096264) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 96217938911367) (lf 3252619) (lf 1153052356020912142) (lf 96217938911367)) (node (lf 64324987297813) (lf 954875280852942924) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068439) (lf 9371810775139363586092) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827109511283) (lf 1130512367248523272) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 12282224791) (lf 109962437656643) (lf 140753863868472) (lf 12282224791)) (node (lf 1466539) (lf 9150449837458353291292) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 9150593962542034059310) (lf 8523604055) (lf 8523604055)) (node (lf 2072701) (lf 1130485979774369812) (lf 2072701) (lf 2072701)))) (node (node (node (lf 729663413244969092) (lf 3391773) (lf 129752774836280) (lf 729663413244969092)) (node (lf 8412526037914533249156) (lf 15033172003) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497927) (lf 1144001175227056158) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 9371864829330008408128) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033287691) (lf 3178833) (lf 1130538762373087342) (lf 5033287691)) (node (lf 3154468903) (lf 819750799357165614) (lf 3154468903) (lf 3154468903)) (node (lf 44535523156041) (lf 136350717116494) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407344877742) (lf 1144031961552699470) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14026940553) (lf 3473791) (lf 1153030366324899862) (lf 14026940553)) (node (lf 1098981675319459988) (lf 1144030863249358932) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1549291054145634376) (lf 9371900847131911159852) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905775538359) (lf 140747891343368) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10067542152) (lf 864786790262095907) (lf 1153055660595642472) (lf 10067542152)) (node (lf 8389107757) (lf 123155772080156) (lf 8389107757) (lf 8389107757)) (node (lf 17248821471) (lf 8265006135112823734324) (lf 17248821471) (lf 17248821471)) (node (lf 141304358953199) (lf 140754333892628) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1351813) (lf 3162407) (lf 1130533262130511942) (lf 1351813)) (node (lf 127005338427527) (lf 774704907478728732) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874249) (lf 783720904437121068) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 9150593972437638709312) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9887797121271134789636) (lf 3473761) (lf 1153035862943596552) (lf 9887797121271134789636)) (node (lf 855780147877691534) (lf 1008905282241953844) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7718215763) (lf 17047027838) (lf 7718215763) (lf 7718215763)) (node (lf 68727597867093) (lf 9372062998708729348180) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190509573) (lf 116557896908867) (lf 9002902910864219226148) (lf 46731190509573)) (node (lf 135801968418983) (lf 819747501627588636) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728715) (lf 100067235512366) (lf 1728715) (lf 1728715)) (node (lf 9372063017957968232630) (lf 1130531059214909452) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14832345229) (lf 12080930868) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 7379472335485979164702) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 116560312827956) (lf 1892581) (lf 1892581)) (node (lf 141304358969537) (lf 1107970730551590934) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 1071971070926241872) (lf 10134610055)) (node (lf 3154485291) (lf 900806796556959774) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 11678318638) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 13422411848) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046280383705464964) (lf 3342697) (lf 1153051256375050252) (lf 7527046280383705464964)) (node (lf 7717969971) (lf 918839886764146752) (lf 7717969971) (lf 7717969971)) (node (lf 16443482325) (lf 9371756731943835041836) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028053) (lf 698134917183275016) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117110136283269) (lf 89620801503262) (lf 1153035864956862502) (lf 117110136283269)) (node (lf 1405189058732695606) (lf 7084333436405832597532) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8389369885) (lf 109962840309806) (lf 8389369885) (lf 8389369885)) (node (lf 136905775554793) (lf 747682759824424974) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1581213) (lf 954868679756505152) (lf 1581213) (lf 1581213)) (node (lf 17114325151) (lf 6715425577628246376478) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 900819986267308086) (lf 7315693605) (lf 7315693605)) (node (lf 3260675) (lf 1062939682415673380) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548883) (lf 3244303) (lf 1130534359494672422) (lf 548883)) (node (lf 10773348923200854310916) (lf 138546787237923) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 116561924391044) (lf 9150449838557864919070) (lf 116561924391044) (lf 116561924391044)) (node (lf 7449927719) (lf 900825483825446976) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454789) (lf 3162439) (lf 1071986464089030764) (lf 92918464454789)) (node (lf 95119232770189) (lf 139649252196478) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028331806795) (lf 109962437705800) (lf 61028331806795) (lf 61028331806795)) (node (lf 1135037413527748780) (lf 1117004865827618892) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 783713206245908618) (lf 3449251) (lf 1153030366190682132) (lf 783713206245908618)) (node (lf 93091568025196665124454420) (lf 1144026465202847820) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108007568553951382) (lf 109962706092076) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975260759) (lf 1044909888595886088) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429905047) (lf 138549740724348) (lf 1153051260267364422) (lf 14429905047)) (node (lf 2056363) (lf 9150485866255372320796) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 9298276001523035996206) (lf 8523603999) (lf 8523603999)) (node (lf 141304224719085) (lf 1130494775867523092) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 134150821412920) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 1144037461594194016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 117661167575174) (lf 9298113863140357341214) (lf 117661167575174) (lf 117661167575174)) (node (lf 13282196222757368004680) (lf 1135012667535769664) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11476787339) (lf 3211609) (lf 140754334679156) (lf 11476787339)) (node (lf 7449468967) (lf 954858788178526254) (lf 7449468967) (lf 7449468967)) (node (lf 1513254010252525640) (lf 14228455508) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1990771) (lf 16643981390) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 11275624592) (lf 747687701855387684) (lf 3422724115)) (node (lf 34638441930791) (lf 1117015862554853472) (lf 34638441930791) (lf 34638441930791)) (node (lf 1549304248956256328) (lf 123156845821996) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 136905775440087) (lf 698139315498287116) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 221195) (lf 1008901984982138926) (lf 1153055660864077932) (lf 221195)) (node (lf 16980123837) (lf 139648446742556) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 9371810779537410097204) (lf 942181) (lf 942181)) (node (lf 140204310388959) (lf 1130494776001740822) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 1130537660177088582) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 864776900026302492) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512009) (lf 918828893258481708) (lf 13490512009) (lf 13490512009)) (node (lf 9150634525732254580904) (lf 139650862661696) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112710479093899) (lf 3162467) (lf 1153055654153191432) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 1144013271063314484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 6641611587432091074604) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 136353804124246) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147925139) (lf 1179683) (lf 8707800041680603316260) (lf 12147925139)) (node (lf 135801968320663) (lf 1116985077034582044) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 7527136368864564609070) (lf 1663131) (lf 1663131)) (node (lf 2039929) (lf 1130534357749841932) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613777399830) (lf 1135006070465912884) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 94568603549726) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 9371954894725486215220) (lf 1925351) (lf 1925351)) (node (lf 141303956119745) (lf 747687708499165220) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13355901063) (lf 3178809) (lf 1130538760359821392) (lf 13355901063)) (node (lf 11745468587) (lf 10604380190) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 900818892795478068) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429645) (lf 116561655005256) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1171471) (lf 3211631) (lf 6125057700878335901710) (lf 1171471)) (node (lf 16308936883) (lf 1116998270368809024) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 100067101294636) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 698139315229851656) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47830836371475) (lf 1144003926154002462) (lf 1153055656166457382) (lf 47830836371475)) (node (lf 516147) (lf 98966515908636) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 112161863598126) (lf 16980353237) (lf 16980353237)) (node (lf 1153058410315284712) (lf 891797947900542990) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1843393) (lf 12885450816) (lf 1843393) (lf 1843393)) (node (lf 4362575929) (lf 7896017198347805163550) (lf 4362575929) (lf 4362575929)) (node (lf 16443580645) (lf 9371846809433940754486) (lf 16443580645) (lf 16443580645)) (node (lf 3482023) (lf 1098968479434702884) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 140748629434406) (lf 1204357)) (node (lf 125905692598437) (lf 14227767363) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 9150485867354883948574) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 9150485886046581620800) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342585993) (lf 3293511) (lf 1108015258624950299) (lf 11342585993)) (node (lf 130303739076749) (lf 900814493138354220) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 1117002670025932872) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438291535) (lf 117661435084876) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9731956877) (lf 3391869) (lf 6125057705276382412822) (lf 9731956877)) (node (lf 103915996881045) (lf 1179726) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510272597) (lf 112161729380396) (lf 6510272597) (lf 6510272597)) (node (lf 69826975162423) (lf 1071941932593037320) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 100615985488007) (lf 900814488306475052) (lf 9076843033735778336848) (lf 100615985488007)) (node (lf 4362575925) (lf 9150503880653881835548) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 8264961099116549947444) (lf 14967038111) (lf 14967038111)) (node (lf 9445872513900345000124) (lf 936833944576983060) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 17181139000) (lf 9463472261)) (node (lf 100617059377319) (lf 16912769148) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 9371909846634584522782) (lf 1646665) (lf 1646665)) (node (lf 1621361843598311496) (lf 9150539929242110165056) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 24740957888523) (lf 3359067) (lf 1152999579059339272) (lf 24740957888523)) (node (lf 61026049810447) (lf 1135002773273673774) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085556881) (lf 1135024765116842070) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662515) (lf 117661971955796) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 95668451541038) (lf 891802890870915108) (lf 12013707411)) (node (lf 65424767508503) (lf 1135043455203901560) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 9298276000423524368428) (lf 1810643) (lf 1810643)) (node (lf 140204310421687) (lf 747682759690207244) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269899) (lf 1135002771930857507) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 783718704742776862) (lf 12684992669) (lf 12684992669)) (node (lf 843843) (lf 109963242962996) (lf 843843) (lf 843843)) (node (lf 9445881521099734106302) (lf 936833944711200790) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764852231) (lf 3244331) (lf 140750777180230) (lf 4764852231)) (node (lf 128104447402121) (lf 954848892573876252) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638077641) (lf 1116987276863143980) (lf 15638077641) (lf 15638077641)) (node (lf 7315742795) (lf 918844280381472840) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293082253) (lf 3309923) (lf 7674584201973245181964) (lf 95118293082253)) (node (lf 167130062766124) (lf 100065222443062) (lf 167130062766124) (lf 167130062766124)) (node (lf 1089988771796639890) (lf 9297942734051098345516) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 112434676557187076642734132) (lf 136354475212896) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12147990677) (lf 136349106503747) (lf 1153035864822644772) (lf 12147990677)) (node (lf 1107986125593821334) (lf 7379472334386467536924) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321741) (lf 105564793733166) (lf 6510321741) (lf 6510321741)) (node (lf 8121147497) (lf 1130538755796418572) (lf 8121147497) (lf 8121147497))) (node (node (lf 12819095695) (lf 954863182198366262) (lf 12819095695) (lf 12819095695)) (node (lf 12953575599) (lf 7379481342685233922078) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 9372080995515052818484) (lf 1925283) (lf 1925283)) (node (lf 1157564759124213952) (lf 891802894427799588) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 145136138895364) (lf 3359035) (lf 140754334384208) (lf 145136138895364)) (node (lf 15772016811) (lf 94569275457580) (lf 15772016811) (lf 15772016811)) (node (lf 15906480331) (lf 1135006073419169844) (lf 15906480331) (lf 15906480331)) (node (lf 13429720636300764741676) (lf 9150548940839411433544) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 43432789794823) (lf 3342703) (lf 8560027918612425900046) (lf 43432789794823)) (node (lf 8929043885775664726162) (lf 109960827093064) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839052823) (lf 7379562415175108132908) (lf 5839052823) (lf 5839052823)) (node (lf 134705544077493) (lf 738675560167014408) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256777031044682629126) (lf 95668787241006) (lf 1071971067906097208) (lf 10256777031044682629126)) (node (lf 1548467) (lf 9150404801462079504412) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 1008901980485697582) (lf 16980353181) (lf 16980353181)) (node (lf 140754200461544) (lf 1130531059349127182) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 352291) (lf 109956397858851) (lf 352291) (lf 352291)) (node (lf 581699) (lf 9297969747952281223198) (lf 581699) (lf 581699)) (node (lf 1941733) (lf 12214452278) (lf 1941733) (lf 1941733)) (node (lf 3178761) (lf 140748495478820) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 936839992360697894) (lf 155653)) (node (lf 1466531) (lf 13422362659) (lf 1466531) (lf 1466531)) (node (lf 13758963845) (lf 100066161770526) (lf 13758963845) (lf 13758963845)) (node (lf 1892455) (lf 123157516910646) (lf 1892455) (lf 1892455))) (node (node (lf 145140366778372) (lf 3350935) (lf 1099005862830047336) (lf 145140366778372)) (node (lf 7315234859) (lf 11275468878) (lf 7315234859) (lf 7315234859)) (node (lf 14027432077) (lf 12215189558) (lf 14027432077) (lf 14027432077)) (node (lf 139104127590573) (lf 138551887888456) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96216999387271) (lf 3277173) (lf 140747018272782) (lf 96216999387271)) (node (lf 31339638464533) (lf 1135017066924834888) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 105564659515436) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 137997836550152) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282159251) (lf 100066833752118) (lf 1108015258624950328) (lf 12282159251)) (node (lf 1564843) (lf 7822284264148849655836) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 117659421818926) (lf 8523620447) (lf 8523620447)) (node (lf 2089211) (lf 1130538755930636302) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1204363) (lf 3293463) (lf 138002668585016) (lf 1204363)) (node (lf 125906229502117) (lf 1117010363385823299) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 10603839518) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 112163071557696) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 3457357) (lf 140754334613612) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 1116987275252531244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 117659019165774) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452463) (lf 14227767374) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731940489) (lf 3383707) (lf 9076536757075279380502) (lf 9731940489)) (node (lf 1098981675319574676) (lf 14228258900) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120967253) (lf 116559775957036) (lf 8120967253) (lf 8120967253)) (node (lf 113039213253971785714155574) (lf 1107960283379187720) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 10134659209) (lf 11544059948) (lf 1153055658985029712) (lf 10134659209)) (node (lf 4094074909) (lf 9298113862040845713436) (lf 4094074909) (lf 4094074909)) (node (lf 6510321745) (lf 7527136372163099492404) (lf 6510321745) (lf 6510321745)) (node (lf 14093884496544902398014) (lf 1130537656821645332) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1155205) (lf 3227941) (lf 1044943975603830854) (lf 1155205)) (node (lf 127004935774343) (lf 1144052852273938467) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259986953) (lf 139648580960286) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 9298122889031309770816) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797112474035109892) (lf 3375457) (lf 1153012773199069192) (lf 9887797112474035109892)) (node (lf 131403384971407) (lf 918833289694380084) (lf 131403384971407) (lf 131403384971407)) (node (lf 1008921229187940496) (lf 1144037461929738336) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007157) (lf 136353669906516) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 109960827043907) (lf 8560181053094384680996) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 86871887822876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 819750794927980590) (lf 1827019) (lf 1827019)) (node (lf 135805189939383) (lf 1130512367516958732) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020038606868) (lf 900818886352863267) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 1144006674933071902) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 112162266251316) (lf 942147) (lf 942147)) (node (lf 141304359002337) (lf 1071941933532561430) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 10134560903) (lf 3309873) (lf 1062963871671484496) (lf 10134560903)) (node (lf 1044928033423917192) (lf 810734804009386014) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99740291179273090748661770) (lf 95668786544686) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 954873077803106376) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552966797) (lf 3228009) (lf 1153030365653811212) (lf 112711552966797)) (node (lf 3557187603) (lf 1135007171320184886) (lf 3557187603) (lf 3557187603)) (node (lf 7852433429) (lf 8264952087519248678956) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576181) (lf 139654889193596) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626117) (lf 10469531676) (lf 9003083054849314373668) (lf 99516339626117)) (node (lf 66524816023607) (lf 9150359765465805717532) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241820701) (lf 900815588220796974) (lf 6241820701) (lf 6241820701)) (node (lf 8121131065) (lf 738668406630473742) (lf 8121131065) (lf 8121131065))) (node (node (lf 1581215) (lf 918839882200670272) (lf 1581215) (lf 1581215)) (node (lf 17114325175) (lf 95668115193886) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 105565330604086) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 1130517866685792292) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548871) (lf 3293453) (lf 1062940781927301158) (lf 548871)) (node (lf 55528357404677) (lf 1008918477656555596) (lf 55528357404677) (lf 55528357404677)) (node (lf 14295867525) (lf 7379562407478526738462) (lf 14295867525) (lf 14295867525)) (node (lf 7047274535) (lf 138550679928886) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342520455) (lf 3506497) (lf 1130538761970434152) (lf 11342520455)) (node (lf 4094009357) (lf 1376400) (lf 4094009357) (lf 4094009357)) (node (lf 15906480269) (lf 1008911880922333248) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413930598572) (lf 954875276826361932) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 6420178585566483398790) (lf 3277175) (lf 7305649324896429572116) (lf 6420178585566483398790)) (node (lf 93089501971846011145191444) (lf 13691387980) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 7527172396562072010796) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511255) (lf 936833943771676680) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14429708439) (lf 112161461657676) (lf 140753998102584) (lf 14429708439)) (node (lf 1466523) (lf 9298023790048298139676) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 136351119769646) (lf 6376054815) (lf 6376054815)) (node (lf 14020088513050675347548) (lf 738675560972320788) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1089541) (lf 3440925) (lf 138004547862584) (lf 1089541)) (node (lf 8412526040113556504708) (lf 15033720928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520135) (lf 7896161313535881281566) (lf 127007083520135) (lf 127007083520135)) (node (lf 15503777959) (lf 954868679756595264) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3211601) (lf 140753461534830) (lf 5033517067)) (node (lf 3154468879) (lf 864786795630952494) (lf 3154468879) (lf 3154468879)) (node (lf 53331750412365) (lf 138549740404814) (lf 53331750412365) (lf 53331750412365)) (node (lf 139654017663150) (lf 15033172046) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 936828446616682632) (lf 3506559) (lf 1153035863883120662) (lf 936828446616682632)) (node (lf 1499191) (lf 14362476630) (lf 1499191) (lf 1499191)) (node (lf 1549304248956272724) (lf 117659287601196) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 140204444672231) (lf 140746616168456) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1269787) (lf 900815587817930787) (lf 1153056760107286632) (lf 1269787)) (node (lf 8389107741) (lf 9371954881531346681884) (lf 8389107741) (lf 8389107741)) (node (lf 17248821457) (lf 105565196386356) (lf 17248821457) (lf 17248821457)) (node (lf 141304358953183) (lf 738675561106538518) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1105927) (lf 3211559) (lf 1071965573368102982) (lf 1105927)) (node (lf 6715398561535624495238) (lf 783712106733486108) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047028745) (lf 810742502201393196) (lf 7047028745) (lf 7047028745)) (node (lf 1117020816129425608) (lf 9371954901322555981888) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 95117487743115) (lf 3490145) (lf 1153049057083326472) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 12080775220) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933395) (lf 1135043456814514296) (lf 5704933395) (lf 5704933395)) (node (lf 68727597867061) (lf 9372081013107238862932) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 117658684096598) (lf 9076689887159191650340) (lf 46732801187861)) (node (lf 135801968418967) (lf 963862689703706652) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056403) (lf 9150404811357684154414) (lf 2056403) (lf 2056403)) (node (lf 9150697582724241866934) (lf 1062934733606715404) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117414155484147122316) (lf 12080144436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 7527046288075924013086) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 8265105214304626065460) (lf 1925349) (lf 1925349)) (node (lf 141304358772929) (lf 1130538756467507222) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 1130534362313244752) (lf 11208351879)) (node (lf 3020251147) (lf 918821195066474526) (lf 3020251147) (lf 3020251147)) (node (lf 128656552321162) (lf 1135002774884286510) (lf 128656552321162) (lf 128656552321162)) (node (lf 1941613) (lf 1117002666804363336) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582794) (lf 3195245) (lf 1153055654421626892) (lf 7527046286980976582794)) (node (lf 92487031301390908245950482) (lf 105562780581952) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832803989) (lf 7084369473998944649260) (lf 14832803989) (lf 14832803989)) (node (lf 139104933028021) (lf 1130480481410842632) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7822230220957683957892) (lf 10940039198) (lf 9076861025044543668262) (lf 7822230220957683957892)) (node (lf 1405189058732695604) (lf 783712102304301084) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 15101305045) (lf 9298059828740921819182) (lf 15101305045) (lf 15101305045)) (node (lf 141303956300009) (lf 1130494775464869902) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1843357) (lf 963875879145439267) (lf 1843357) (lf 1843357)) (node (lf 9371810785588483047582) (lf 7527082316872943042590) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564517) (lf 7896107283534492270646) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 1130533259848810532) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326223) (lf 1107976778201088038) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 138546787237955) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125358017413252) (lf 9371810767442782191646) (lf 125358017413252) (lf 125358017413252)) (node (lf 7986798663) (lf 7822320312737077985344) (lf 7986798663) (lf 7986798663))) (node (node (lf 110510650499205) (lf 3211591) (lf 1130534364192292972) (lf 110510650499205)) (node (lf 130303739125925) (lf 783720902826508332) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523139599) (lf 954873083440300104) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 1135019264605536332) (lf 1957999) (lf 1957999))) (node (node (lf 783713206245908614) (lf 3187075) (lf 1153035863748902932) (lf 783713206245908614)) (node (lf 99517816152213) (lf 116557896908878) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108003719927611542) (lf 9150485875051465343020) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69826975260727) (lf 1130531058946473992) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100615985488019) (lf 139649252352126) (lf 1153052359779008582) (lf 100615985488019)) (node (lf 2056347) (lf 9298059818845317169180) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 7084369478396991160372) (lf 15101321431) (lf 15101321431)) (node (lf 141304224719069) (lf 137998641856532) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 138005084799032) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 16643981347) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457260597382) (lf 9371900839435329765406) (lf 126457260597382) (lf 126457260597382)) (node (lf 1621361843598311524) (lf 1144019866924728384) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 13624270987) (lf 3277145) (lf 140753998143606) (lf 13624270987)) (node (lf 7449468943) (lf 963865987433283630) (lf 7449468943) (lf 7449468943)) (node (lf 1513262256791076936) (lf 1144030864859971668) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7986913395) (lf 16912449614) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422740499) (lf 11275468867) (lf 7305658340891777351716) (lf 3422740499)) (node (lf 34638441930775) (lf 16644178040) (lf 34638441930775) (lf 34638441930775)) (node (lf 778333) (lf 136350985551916) (lf 778333) (lf 778333)) (node (lf 136905775440055) (lf 698140415009931276) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1286299) (lf 11677319203) (lf 1153056760375722092) (lf 1286299)) (node (lf 12685058221) (lf 9298275991627431346204) (lf 12685058221) (lf 12685058221)) (node (lf 827459) (lf 7527172400960118521908) (lf 827459) (lf 827459)) (node (lf 140204310388927) (lf 137998776074262) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 1107994370387132486) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 900805697045331996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035271) (lf 963864889532268588) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129196200) (lf 9298276011418640646208) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 112711552835723) (lf 3195235) (lf 6051171644292049518604) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 864791193677463606) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 783720898397323308) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187077582389332) (lf 138552827412566) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14295408787) (lf 1335440) (lf 8781587017975575740452) (lf 14295408787)) (node (lf 855784546461073558) (lf 1134999475544096796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956932425629850) (lf 864786791201767470) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393833) (lf 1098963530625744908) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960982613777399822) (lf 1144013269854871604) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341871) (lf 9150359766565317345310) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 136351522422836) (lf 1990887) (lf 1990887)) (node (lf 1157564759124410592) (lf 90170355810340) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 13356032135) (lf 3211577) (lf 140751447654427) (lf 13356032135)) (node (lf 11611234443) (lf 1116979578671136798) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285802504266) (lf 1008905283852566580) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68726792429613) (lf 9150539933640156676168) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 25840603750411) (lf 3260783) (lf 738668407972724750) (lf 25840603750411)) (node (lf 12282388627) (lf 1135012668878323776) (lf 12282388627) (lf 12282388627)) (node (lf 5839151175) (lf 9150404810258172526636) (lf 5839151175) (lf 5839151175)) (node (lf 139104664461525) (lf 1130484879457419272) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 30238650327047) (lf 94569275613228) (lf 1153056755678101542) (lf 30238650327047)) (node (lf 1007679) (lf 7084369465202851627036) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 9298077843139431333934) (lf 14832803997) (lf 14832803997)) (node (lf 140754200477940) (lf 1130512367651176462) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1008911880251736208) (lf 1116998268757762112) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1441187619047702584) (lf 8264952079822667284510) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908965) (lf 112162400469046) (lf 1908965) (lf 1908965)) (node (lf 3514795) (lf 1130537657895387172) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 140754334040102) (lf 1335429)) (node (lf 99517145063557) (lf 1117009263874179139) (lf 99517145063557) (lf 99517145063557)) (node (lf 47834058006599) (lf 112160789856286) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 9298059838636526469184) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490069641) (lf 3342663) (lf 1108015261108060268) (lf 13490069641)) (node (lf 846771849111306380) (lf 918828891647868972) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 43435743043599) (lf 1135017068535447624) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438291503) (lf 123158993305676) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 114908697059469) (lf 3416479) (lf 738672806019235862) (lf 114908697059469)) (node (lf 134702859460773) (lf 136349106503758) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120885333) (lf 9150503889449974857772) (lf 8120885333) (lf 8120885333)) (node (lf 69826975031351) (lf 1130534357481406472) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782210711) (lf 918828892922937388) (lf 1153049061915164752) (lf 118209782210711)) (node (lf 4362575917) (lf 9298077833243826683932) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 100067638165556) (lf 17114587295) (lf 17114587295)) (node (lf 9445872513899808129212) (lf 1044920335634071572) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3490079) (lf 17180876856) (lf 11074084997)) (node (lf 96218610196615) (lf 16912449603) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436416071) (lf 123155906297886) (lf 5436416071) (lf 5436416071)) (node (lf 1621361843598295112) (lf 9298113881832055013440) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 42333143932939) (lf 3391835) (lf 1153002877594271752) (lf 42333143932939)) (node (lf 34637770711055) (lf 1144009972528431150) (lf 34637770711055) (lf 34637770711055)) (node (lf 123159329734856) (lf 1144031964371599446) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880275) (lf 9298122900026426048596) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 98966986424372) (lf 936838887815708708) (lf 12013723795)) (node (lf 65424633258007) (lf 1144050654458658936) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810635) (lf 8264952088618760306734) (lf 1810635) (lf 1810635)) (node (lf 135805995245751) (lf 1130494775330652172) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1286173) (lf 1135002774548742190) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 819747501761806366) (lf 16980091053) (lf 16980091053)) (node (lf 843811) (lf 9150485879449511854132) (lf 843811) (lf 843811)) (node (lf 9445881521099733975230) (lf 1044920335768289302) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617434119) (lf 3326251) (lf 140750776918086) (lf 2617434119)) (node (lf 128104447385737) (lf 10470162460) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027399305) (lf 1135001675372658732) (lf 14027399305) (lf 14027399305)) (node (lf 7315742763) (lf 7822338331533634011208) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552868493) (lf 3342691) (lf 8560027917512914272268) (lf 112711552868493)) (node (lf 20401471532) (lf 954863186225037366) (lf 20401471532) (lf 20401471532)) (node (lf 1744981) (lf 7084360466799689891884) (lf 1744981) (lf 1744981)) (node (lf 139104933028083) (lf 138553498501216) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295474325) (lf 138549405024380) (lf 8781695104366632828964) (lf 14295474325)) (node (lf 1107989974220062870) (lf 7527046286976412385308) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389402717) (lf 9150449847353957941294) (lf 8389402717) (lf 8389402717)) (node (lf 66528440295481) (lf 140747891376140) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 105014031999119) (lf 963870381587324982) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 783713201815928862) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 7379562420672666271798) (lf 1990819) (lf 1990819)) (node (lf 1157564758855778496) (lf 1130512369127571492) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1188989884648439812) (lf 3391803) (lf 1062977065811017832) (lf 1188989884648439812)) (node (lf 8633859947400709554314) (lf 95668787085358) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980237) (lf 1144013272673927220) (lf 13758980237) (lf 13758980237)) (node (lf 139104127639757) (lf 9298122893429356281928) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43433863667727) (lf 3482023) (lf 8781388847497343172622) (lf 43433863667727)) (node (lf 1482805) (lf 954873081829687368) (lf 1482805) (lf 1482805)) (node (lf 7986667543) (lf 7527136367765052981292) (lf 7986667543) (lf 7986667543)) (node (lf 9298276040563618513108) (lf 1130493675550572552) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10256777044239291965458) (lf 98967321215011) (lf 1098992666072973368) (lf 10256777044239291965458)) (node (lf 1548459) (lf 9297978754052024352796) (lf 1548459) (lf 1548459)) (node (lf 9298167940976408625308) (lf 11677581358) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2056315) (lf 1062934733740933134) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 109956397858883) (lf 417827) (lf 417827)) (node (lf 614467) (lf 9371756724247253647390) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 116560447045686) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 140754334023716) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 548869) (lf 3178765) (lf 1130517866820010022) (lf 548869)) (node (lf 1351717) (lf 1117002666804314179) (lf 1351717) (lf 1351717)) (node (lf 15369674953) (lf 9150404802561591132190) (lf 15369674953) (lf 15369674953)) (node (lf 7449944167) (lf 9150593966940080570422) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731907719) (lf 3375425) (lf 1130537662458789992) (lf 9731907719)) (node (lf 59926403964941) (lf 116559508013140) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323533) (lf 1116992774421282870) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 139651399532616) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938927759) (lf 3342709) (lf 1153035863346249742) (lf 96217938927759)) (node (lf 64325255864357) (lf 1144024266179592264) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804653068487) (lf 9150449846254446313516) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040562678857908) (lf 891797947497889800) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429642899) (lf 105564391891008) (lf 140753326932024) (lf 14429642899)) (node (lf 1564827) (lf 7896071240443822080028) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 9298122879135705120814) (lf 6510338079) (lf 6510338079)) (node (lf 2056435) (lf 140747891392526) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1335435) (lf 3326231) (lf 127553751547960) (lf 1335435)) (node (lf 6641602578041397330052) (lf 1135024762163740739) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768159698950) (lf 1116979577060179998) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 9150503900445091135552) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 3359055) (lf 1130537662861443182) (lf 5033271307)) (node (lf 1062952877763625100) (lf 1135001673762045996) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644899552838074382) (lf 123156577386574) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139654017663206) (lf 1008923970718318670) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 114908697043081) (lf 3408255) (lf 1153011674626949142) (lf 114908697043081)) (node (lf 1098977826827436180) (lf 1117009265485086804) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120967241) (lf 9150539918246993887276) (lf 8120967241) (lf 8120967241)) (node (lf 140204444672243) (lf 1130538755527983112) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1237129) (lf 1116987273641295907) (lf 1153056758496673872) (lf 1237129)) (node (lf 8389107765) (lf 9371900838335818137628) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 7822284277342989189172) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544365527102) (lf 1130538756333289492) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074183301) (lf 3260709) (lf 1130531063107223622) (lf 11074183301)) (node (lf 100617059360903) (lf 1144052852273938499) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047094345) (lf 9298275992726942973982) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899561) (lf 9371909865326282195008) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9887797121270128132100) (lf 3408225) (lf 140746615619592) (lf 9887797121270128132100)) (node (lf 105015105872015) (lf 98965710815284) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 16644374648) (lf 1728595) (lf 1728595)) (node (lf 68727329415253) (lf 138552693194836) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 29139004465171) (lf 112159850332227) (lf 8707755005684329529380) (lf 29139004465171)) (node (lf 93696104730988573316399126) (lf 774711505353801756) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056415) (lf 7896026214343152943150) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968363734) (lf 936833944040112140) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10478164998020038606860) (lf 900818892459933748) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 6420241643651337650206) (lf 4362592303) (lf 4362592303)) (node (lf 548899) (lf 1008905279020580916) (lf 548899) (lf 548899)) (node (lf 141304359002305) (lf 1130534358420930582) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11208302727) (lf 3195187) (lf 1062963869524000848) (lf 11208302727)) (node (lf 127554691580040) (lf 819742003264143390) (lf 127554691580040) (lf 127554691580040)) (node (lf 15772262603) (lf 954858789789138990) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 963880277192065096) (lf 16040943819) (lf 16040943819))) (node (node (lf 6346382602072256233604) (lf 3260777) (lf 1153035863212032012) (lf 6346382602072256233604)) (node (lf 7717953587) (lf 1144014370574942262) (lf 7717953587) (lf 7717953587)) (node (lf 16443416787) (lf 98967589650476) (lf 16443416787) (lf 16443416787)) (node (lf 134706483601589) (lf 129752774959212) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108525670533) (lf 819744752982736926) (lf 140748628885542) (lf 117108525670533)) (node (lf 66524816023605) (lf 9297933718055750565916) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369933) (lf 7822320302841473335342) (lf 8389369933) (lf 8389369933)) (node (lf 8121032761) (lf 738675560569667598) (lf 8121032761) (lf 8121032761))) (node (node (lf 1843359) (lf 105558351282211) (lf 1843359) (lf 1843359)) (node (lf 12819226783) (lf 9297942726354516951070) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 9150449851752004452406) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 1044925283906158628) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3162383) (lf 1130533259983028262) (lf 155659)) (node (lf 10773132750418740527108) (lf 1135019264605519939) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369674885) (lf 864777995108745246) (lf 15369674885) (lf 15369674885)) (node (lf 7986864231) (lf 139650191573046) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490004103) (lf 3522881) (lf 140753058619496) (lf 13490004103)) (node (lf 7315234829) (lf 136350717313144) (lf 7315234829) (lf 7315234829)) (node (lf 8707854109071898132620) (lf 12886278208) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 963882476215320652) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 711647915559436422) (lf 3309943) (lf 7674584206371291693076) (lf 711647915559436422)) (node (lf 93091568025198314593337380) (lf 1117004867438575692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951430) (lf 7822320301741961707564) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827109511223) (lf 1130517864806744072) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12282159239) (lf 1376419) (lf 1153035867104346182) (lf 12282159239)) (node (lf 2056371) (lf 9371810766343270563868) (lf 2056371) (lf 2056371)) (node (lf 8523604047) (lf 138550143057966) (lf 8523604047) (lf 8523604047)) (node (lf 14020088513050675216444) (lf 1130493676355878932) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 872488965) (lf 3473693) (lf 130852286480440) (lf 872488965)) (node (lf 1368103) (lf 15033172035) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 116558836432926) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 963875879145553984) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3244369) (lf 140754334629998) (lf 9597722763)) (node (lf 7449468971) (lf 900815592649981998) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 139649252048974) (lf 53331750412361) (lf 53331750412361)) (node (lf 139654017630382) (lf 1117015860944044110) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1204243) (lf 3539327) (lf 9076861016248450646038) (lf 1204243)) (node (lf 31339772796967) (lf 1117010364996714582) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248285167688) (lf 9298122878036193493036) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 140204444672215) (lf 140754333794312) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 237595) (lf 95668451000366) (lf 9076870070726705397868) (lf 237595)) (node (lf 12953559221) (lf 136349911810076) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942032) (lf 9150449850652492824628) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358953151) (lf 1130493676490096662) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1006706695) (lf 3227943) (lf 1130534361642156102) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 810733704497758236) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027399367) (lf 819749701456150572) (lf 14027399367) (lf 14027399367)) (node (lf 1117020816129425576) (lf 136352327729216) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 112709673787531) (lf 3514795) (lf 9076861008551869251592) (lf 112709673787531)) (node (lf 1071952929991475342) (lf 1116991673299042356) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150867) (lf 1144050656069271672) (lf 14430150867) (lf 14430150867)) (node (lf 66528305913909) (lf 123159664394326) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182981059645083369476) (lf 117657408553027) (lf 1153030367264423972) (lf 10182981059645083369476)) (node (lf 105015642742935) (lf 1008898685977493532) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728667) (lf 9371765740242601426990) (lf 1728667) (lf 1728667)) (node (lf 9372063017957162926262) (lf 1130533258238197772) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1302559) (lf 1116991674574110772) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 774706002561171486) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 123157382692916) (lf 1990885) (lf 1990885)) (node (lf 141304224751841) (lf 140747891458070) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 1130537660848177232) (lf 13355835527)) (node (lf 7181017131) (lf 86871082909726) (lf 7181017131) (lf 7181017131)) (node (lf 1679437) (lf 1144009974139043886) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 1135017065582280776) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7527046286980775231620) (lf 3244397) (lf 6051198666989325418510) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 954868683783176256) (lf 12282405043) (lf 12282405043)) (node (lf 16443416725) (lf 7379517379178834346028) (lf 16443416725) (lf 16443416725)) (node (lf 136905641205973) (lf 698136016694919176) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237015) (lf 10603749406) (lf 1153051258119880742) (lf 1237015)) (node (lf 516157) (lf 95667980976156) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 9371846805035894243374) (lf 16980386013) (lf 16980386013)) (node (lf 141303956283625) (lf 85221681070094) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1581201) (lf 963875879145463872) (lf 1581201) (lf 1581201)) (node (lf 1581121) (lf 810734799580200990) (lf 1581121) (lf 1581121)) (node (lf 13134604257418583777316) (lf 109963377180726) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3293443) (lf 1071946881670430756) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3424531) (lf 1130538757541249062) (lf 1106053)) (node (lf 99517413531813) (lf 963886874261880899) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358554284164) (lf 900806792127774750) (lf 125358554284164) (lf 125358554284164)) (node (lf 7986798631) (lf 7896107289032050409536) (lf 7986798631) (lf 7986798631))) (node (node (lf 11342520453) (lf 3227975) (lf 1099008061853302892) (lf 11342520453)) (node (lf 103915460010125) (lf 810742500590780460) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806791) (lf 963880282695057480) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438324303) (lf 116561923440716) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 783713206178758790) (lf 3219847) (lf 9076861015148939018260) (lf 783713206178758790)) (node (lf 134702322573477) (lf 117657408553038) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553853078) (lf 9371846803936382615596) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 65428660084791) (lf 1062934733338279944) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118208171532435) (lf 783720904101576748) (lf 1153055658313941062) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 7822338307344378200092) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 7379517383576880857140) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345131228) (lf 891797948303196180) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 135250333057080) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 16643981379) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575462789254) (lf 117658348077086) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1621353597059760200) (lf 7896161332227578953792) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7453250302387237781643) (lf 3293529) (lf 140754334695542) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 11678122030) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085556937) (lf 14362673238) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896691) (lf 17046683726) (lf 16577896691) (lf 16577896691))) (node (node (lf 82814444134824463330082835) (lf 94568939913260) (lf 7674593222366639472676) (lf 82814444134824463330082835)) (node (lf 31339772698647) (lf 16912613500) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608356753915930) (lf 138550008840236) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775308983) (lf 738675560435449868) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1302683) (lf 11678277678) (lf 1153056760912593012) (lf 1302683)) (node (lf 12685058205) (lf 9372080982320913285148) (lf 12685058205) (lf 12685058205)) (node (lf 827427) (lf 900818886755680308) (lf 827427) (lf 827427)) (node (lf 140204310257855) (lf 891797948437413910) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1543626759) (lf 3162411) (lf 1107994368239648838) (lf 1543626759)) (node (lf 92919941079177) (lf 918820095554846748) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 1008900885806055468) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020815994978472) (lf 9372062987713613070400) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 95117487743109) (lf 3228003) (lf 1153003977374351372) (lf 95117487743109)) (node (lf 4362461229) (lf 900819990696493110) (lf 4362461229) (lf 4362461229)) (node (lf 14430134419) (lf 7895990184446622285868) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582258228) (lf 139652339056726) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 117110136283283) (lf 1179715) (lf 9002947946860493013028) (lf 117110136283283)) (node (lf 1107989974220161190) (lf 1144006674798854172) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810525) (lf 7822284274044454305838) (lf 1810525) (lf 1810525)) (node (lf 8121147509) (lf 1107970729880502284) (lf 8121147509) (lf 8121147509))) (node (node (lf 86441664369572064459407374) (lf 864791188308672547) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 9297933719155262193694) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 138550545711156) (lf 1892515) (lf 1892515)) (node (lf 1157564759124410560) (lf 137999715598372) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 7305658333200028598407) (lf 3277113) (lf 140751448268880) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 1134993977180651550) (lf 15772000427) (lf 15772000427)) (node (lf 12249052440094493458444) (lf 12080971828) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68726792233005) (lf 9298113886230101524552) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43432789794827) (lf 3285391) (lf 7305649321597894688782) (lf 43432789794827)) (node (lf 16308953267) (lf 1144019868133081152) (lf 16308953267) (lf 16308953267)) (node (lf 5839151127) (lf 9297978762848117375020) (lf 5839151127) (lf 5839151127)) (node (lf 139104664461493) (lf 698140414741495816) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 47832447049751) (lf 94569274826796) (lf 140750776483896) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 7822239228152575868956) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 954858784151945262) (lf 16980353229) (lf 16980353229)) (node (lf 136905708437736) (lf 936833944174329870) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 303139) (lf 1135012667535679552) (lf 303139) (lf 303139)) (node (lf 17248559295) (lf 98966650126366) (lf 17248559295) (lf 17248559295)) (node (lf 15638241445) (lf 9371864823832450269238) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 1107975678689460260) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 108862053597240) (lf 1138823)) (node (lf 125906229469349) (lf 1144030862041055299) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768226848834) (lf 9150503881753393463326) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257863) (lf 9371846814931498893376) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261177481) (lf 3162443) (lf 1108015258960576620) (lf 110512261177481)) (node (lf 1062952877763674276) (lf 94567664304172) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197556239) (lf 13691584588) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438094895) (lf 136353133035596) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9731956873) (lf 3506557) (lf 7305649325995941199894) (lf 9731956873)) (node (lf 134702322458773) (lf 138548129792078) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272585) (lf 963864884029276204) (lf 6510272585) (lf 6510272585)) (node (lf 113039213253971786519593046) (lf 1098963530357309448) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 118209782145159) (lf 94568939372588) (lf 9076861048134287851600) (lf 118209782145159)) (node (lf 4362575901) (lf 10469621788) (lf 4362575901) (lf 4362575901)) (node (lf 1144037465621446814) (lf 9297978767246163886132) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9335178535360133824700) (lf 1130531059751780372) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1122437) (lf 3522847) (lf 17181925432) (lf 1122437)) (node (lf 127005338443943) (lf 17046683683) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453641) (lf 9371954882630858309662) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 9371900858127027437632) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 24740957888517) (lf 3490139) (lf 1153003977105915912) (lf 24740957888517)) (node (lf 61026049777679) (lf 819754097892048948) (lf 61026049777679) (lf 61026049777679)) (node (lf 1008921229187940496) (lf 15033761888) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880243) (lf 9371909876321398472788) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 100066498052150) (lf 1107975676205924388) (lf 14161207443)) (node (lf 65424633159703) (lf 1144052853481914492) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 98967723868206) (lf 2056413) (lf 2056413)) (node (lf 140204310323415) (lf 85221546852364) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 33537050976269) (lf 819754099167117364) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 92369580572702) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 9298059832039456702516) (lf 942187) (lf 942187)) (node (lf 9445881521099197104318) (lf 1130531059885998102) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4764917767) (lf 3178801) (lf 140754334302278) (lf 4764917767)) (node (lf 92919873962120) (lf 1116978479159509020) (lf 92919873962120) (lf 92919873962120)) (node (lf 15638012041) (lf 1144008874627416108) (lf 15638012041) (lf 15638012041)) (node (lf 7449960523) (lf 112163608428616) (lf 7449960523) (lf 7449960523))) (node (node (lf 95118293049477) (lf 3424613) (lf 1153011673955860492) (lf 95118293049477)) (node (lf 20401618988) (lf 963870385479794742) (lf 20401618988) (lf 20401618988)) (node (lf 7852433491) (lf 7379508371979579588652) (lf 7852433491) (lf 7852433491)) (node (lf 136905641320661) (lf 139653010145376) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12147925125) (lf 139648916652158) (lf 9076843009546522525732) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 7822194192156302082076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 9298023799943902789678) (lf 6510321693) (lf 6510321693)) (node (lf 8121147449) (lf 140754333827084) (lf 8121147449) (lf 8121147449))) (node (node (lf 8191210140077751713934) (lf 12215148598) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 7822203200455068467230) (lf 17114341567) (lf 17114341567)) (node (lf 1089999768121016482) (lf 7822284278442500816950) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 1157563659344150720) (lf 936838887815544859) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1188989884648439812) (lf 3440955) (lf 1130533264412213352) (lf 1188989884648439812)) (node (lf 1417261) (lf 100066833596470) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 900819992307105846) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 9371909869724328706120) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961448981879698046982) (lf 3178869) (lf 9002749776382260445198) (lf 9961448981879698046982)) (node (lf 31339638579221) (lf 963880281084444744) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 864785691690139692) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298276040563618513076) (lf 747682759421771784) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10256777044238822162438) (lf 98967322124340) (lf 1107999865461932088) (lf 10256777044238822162438)) (node (lf 1548443) (lf 9371765730346996776988) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 8265096203806836424750) (lf 1826911) (lf 1826911)) (node (lf 1024123) (lf 1071941932995690510) (lf 1024123) (lf 1024123))) (node (node (lf 1351843) (lf 954873077803057219) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 819741998834958366) (lf 680003) (lf 680003)) (node (lf 2007269) (lf 9150539923744552026166) (lf 2007269) (lf 2007269)) (node (lf 3227913) (lf 137999849816102) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p41643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d061fd84250c2a45649589201267f1eac8ad52b18e921a8c2ef451788a64ac228ac5150a86145a99ec07524594cee2678512a6731adc2ff85dea66f06a48875333a6624ccc0bf5335808207249735325867e4c92999d31311314cc630a850308494cbe9868055265b23a4040932b9186200a1aec62900d210da1adc35b07060d72994c057014a005294bc1f7252d4c9e37e82f30d254c960fc9318a6470aa408a532183f20ce411b92bd0c754c7e42788139216204a98ec1f9046a4c6e9648080a633183402e8236a62f07e40988337046e4c560bf8851262723dc411432b80de10d20b5c21d02d60c9e195837b064d4c460d887810b0a0f5c3d291c903a5486e03a921aa61f06342cd85129b6305742ba84f099d3116c2fa864c8e0f1c1c6d883ab19b91c1e1d0839b073a33a2380c73124c91a4e38385cf0e011a4634985cd0d214c363058638a6171da48ad53098c0608b2983c4e90aa94c1605780e6a3331adc2ff86fea2fb0f841aa5179a2fa46648be9178a3331d948cc5303910a23aa109c1f7006e0a44109517d8ece1d848be53018d6e4bb297fc16906494bf605780eaa5f71e143c187d88e9f151c1cb474b8e9617543a752f984024bde3158254a5eb0f6c91252f3822209d405782a491070ddc4488882a5e30d14977c92910e3244c43852ed8c461eac3a452eb853e0a9c13a80e8a5d31d243a383530a214b9e05780e8a5cb06ec0da80e8a5c713443614901922e2402970c0af021d4b7e101827500554b7621192dba56e020a96cc05525754b5e19c8236a5ab008c2ef52d38c32108e1fd8422a5a30fec0308424920b23dc48252cf85de0e5a966c37f07220a72965c2010c4e177a964c6ad0ff54ab621f92aca58f0ac455852c5a58a2b443658ac8a58b1b343678b28a58701fc421c843122e1ff2960c8e510c7242c43152bf846a4af635688e0a56b245442f52ada55a4ad403f52bb87f6108c95cc07f256f224c95ac9150ff549860109260a56709cc1654fa5a06a0c147d252b1807e105a957c5df0f0e1af42aa52ad87f607e44258893046e1c4421252ab8092105a954c61b0c9d4a9e00a8841122a1f82952c39f07e94a8e1fd841ea54324544494c7f867231fa94fc1f704254a7616586aaa537186c32646b98f0e1ae294cc6ab04e60e5a35cc6b90aa94a5e18285e70072085294ac36910962454439529384e602cc08652918df21e6a947c4630ab611da946c18d0b36077a078c59d07d61efa076c0ed003203c2945c7850b321d0c3de528983620f4c07e81d4a50f1bd437185dea50b0eac33b8790a5072334467888ca5031e0c2b986eb0f3d49fe1ef87bea4fb06bc27281c48f3b15dc3ce527b8f061e6c3ce86b70bf2177a3f3c0150fce1f9293cc66708d949c60399270a4ef1e1439387bd0a861b0a93ac5a70f4e49ce49188c4a4e314343148438a4df0fa43e0526d8bea1042935c5f704b21942934c6070c75499e2f38212a4cb0f943dd526389ce13ac2aa4909837a21de2d081f48fdb02cc160810c8fc721cc43b87e30fda242447387230b6618e2930c025021d497e17b8396a4bb15c4247525b8de61dda8cdc2ef06ad45fe8cd91790eb645fa8cdc7670ebe466a92cd24510e922d63f688b50a5d495e0c984388f831e143e0525591ee21da929c1ff009600aa928c317063a0e5a927c451247922ce00580011165493648b881aa4973e047bf8554a493491447152478c06012c20a48b3829e22cc2975245922e210a921c4f30a5d490635b874ca47f115491ec61f086948ee09d8396816f06ec05b523991ee22d2909c0b5021d20d69098834a46f189491ac62d059948ce18b86010d761c12918c2190055489e9138834a3ab1a54168483b8fe620ea3fcc7f910691e363bf878c91534754454522f8f0a0954313862b0f8148b63168434a45718ac129522984020952913c925118905860aa81610055489613982d0a44718b421c5221840218b412a480b9216202a453c925114d207647b881c91df242c477521f8d6e1bf2459c8b3103548763c1879ca43718b412952199056231a3f9c7f311511fe63fc9217918a169a90ac91b118d484e4928918a4230ec48f748b3922e22ca907c86d122620b2906c64b0ef11eee3c287baa41706dc0dd810ea4130f2c1ea8d50a40f1b341d3878ea40b09cc166520384e61a1c10d829e8caf172c3a446558caa172c32b52018baa176435351ff8b96173435351fd8fea247a8fdc0b90cda47ba8fcc923123147de48d91eb874a47aa8fac35f23e70e2c16a51f1840608141cb51ef84e60a8a8f6c783077a1a243cf488f8efe223a8f5c77f0ad61b343c751e9a3b20fd28f3c8891057247441548578fc6215c13851e5842e0ed414e486b923a21aa8f1c40d005547860a286c509e1477e17791dd84e60ed41cb51db835e15ac0e251d9923622228ebcafb01fa29aa447c56b0f1d1abe2ff84168d5b245442541158d5a174c35741138226007c08a47f78fee223a469c7e311a617228eac8fd1255474e09c802aa3a3133c27851cf843a099248dc91d1235473644391cb924a20d28e4c92d107b233c41e4923924a248a8e3c0b9054547161da829ea387248c49288869063160c2c38c268feb1fd441851c1954a030c58751bf835e157c1cf81c4a37b06c42c383c903a546ee74f84ad1d6546e633583910aa9) (ReplayFast.packedGroup 6 0x1cdc28a47e580be0fec0d48125023e443c86d90f909f604c401a817f1042208c48b88f70fca226499485bd08491fc68a88255273e430211cc61900c207e41fd80a505624ca43f887ef0fca22144618917113a214c4088425047205dc07f53a7a6a610929d2c1011026225a9cfd39f25694e8e2e686aaa743152c2a2850ea73f44f48a183fb00be4e5c9cf5381866e13ec9c08424a73f44dc0fc8619066e4e7c11b52b5834e4482425d2b510954e7e42a8885113a4e7627d8424a737173c3a35399813a2a3a9cbc62104b64d0622f9340a72b245440f539386761c8a9c8c5b70b624e3e19b8236a6eb01149ba537b91364dec391538da6ba4d4c96bc1f925ad4db619c833726da45629c5c5f50c9d4e26098817ea70f073c97053858bae00aa9c1c3fb067e4cc49c0d36326a74d4c44d53778be201142289375891a1052245c48b08fa155240dc5f510354da62828554a68b0aa40884699839201040744255a2a21a642db85b126ea456412a9137227a014c19c9344a5b7212c921c9150ff6020a12ad13d26ea095496d9143010620144018885118622e4488887922b2188410087530bc24da419682530c96490c8ad53698c4217849b49376a5b74b6c9bad35704a94dc6353935b8e4e177a9a8c05526b909562f082550c3e206a8a9c34b06a20e5a12ad3512286454c2f08255226e015404185b70b62200c4618853046a0aa49ba4255a27a08048a1805504a9454e927914322a64d4630e9350a2a701548a985e922ae020c4028885113a4d748ac86b70b6a16c44028803110a230c44e8853084a4d6c27984fb26e244da7efc6151fbd4dfe402937d910a244246ac91711aa17229bdc8c3121d4de61008252a2b7455c3b7915aa68317d432952ab91361a8446188f89fbf01541fd84fb084a224c44c891511ee1fec411807d000a05fa34cd1511fbe1a6489e93410ea617c404188051006221446188b910a64de489b81f900a64aac8ab876b25ae4562955c61f08a2490e21b92ab24854de69a0861f04024de4129864b08694aae26e92aaa6d31d4c9b4836aa6f34d049ab91590106200c4618879100a221448888b90ea6187c2f8832d06d64da49bbc4510ca14da63a9861f0c9610dc1f884f322b61c8429785310b0a15649b4537585664d948aa536f83f2014c96bc61725ad0216330868e8107020c0008084a683187c2f8881b88a2193234ccfdf22a2450c1fd8055268244dc0fc86190d324d4430e876b227a455c9af912101062014401888511862274429842526c608d4279832d05524d9440d9154a6cb198435546998d3244f29a4c61b0d551a668a1861900aa4d7c89093490c3207e402a83fb00fe4b643fe88051006245c44288c311aa22744299363046a0ce41548698a68345449a0914300aa020c4028885113a4d749b75341a27a45443108201228601547ef85f104ab01e40418805110a22749b2825304aa4d043265365a6ba456431083fb0be20d4c89084fb084a18448aa8661255208ec3554699a2b218749ad85d90d66172434c9364a6874d0c34553738d6e1e4c37e53718e9a0d4c8904fdfa2a2493c7ef536fa6ae45629b6c50d22414aae27292ab221d4dae41588368e4b09ec1cb47218e4a16e439053699fc61dbc8ab86b50e461c843079274a6cf07e430b833f046d3f7e7ef9150a6cb1aac8aa536383f2186411b535f83f20cdc9a2c237268a212a7efd1431fbe4d7c89e5361856208d29afc75300aa0fec3af87650106456c8ac9157100a200c30e85f30d6e2214461889d10a64d6c89b935f06a6448427d84250c2245543d5864f047604529afc3fb0e9a4bb427991550c2210929adc3fb03f2186411b8425065a13cc3a653558552045a9a8d14325b701548ac92db26b9490644d935304693f7e8a191531fbe44dc30c81f900aa0fec041880510062214461889d10a64d742128237046a4564279832d05520acc8aa933f26a13f7e8a18055227a020c4028885113a4d748ac87fb122a207c40188c310ca21e445c8621040201e492090f91fbe44841a9825505524d6c08d82dd051e436a7efd0f926ba456410083fb1fbe13ec21284210a5e14c430885830ab2455416492f7065a0dac0c083f10ff20752920d14300aa44f40418805110a22749ae915911721884100807901e64d54890835304a609549a0935b025a0d4c31082010bea011420b841509ba15c4067852f005613cc09c813f09e21dac920535d87f6185427c8424a6b71884100835304a609549a0935716054d56079914300aa020c3fd8915103e201444288b9113a0fec03c84fb2662109429791590c2213748aa914309f605bc89e86210bea4d54096914309f6080402284170832033c015812f02fe0cb4129934104a94d562fa913d26aa105c9acc04903554d569aa93578eda456a9aac201151e2cbc9a081150e864bda9a9c8c310a54d463118751269f1764358534d8c724d2e95088e0a69300c40d1910ea68f0acc11a53438bb21bf29a0c23f047a08ec23085f50c96430421d845122864d048aa91430c2201541fd934325b610929a2c9150ff6020a9a1d14300aa13cc27d84f9224245643a686b722ae020c40dc61100aa1ff44028917110a206c44e8423094243e40ec81a1034604bc88784e500620c240a75341a18201541008083100a221444e934109e613e48ac933f0e95)) (q (ReplayFast.packedGroup 6 0x48ae310926a8fdb01b43f641438372050a361c7870d8509f6101827c8f731e143dc47bd8f0a1ef23dfc7850f7d09461008250849f080412741cd836a0732116c1ff045908ae0ff822a845307fc114424d84020932335c7890cd51e6e3c1879a8f331e0c3cc47978f061e5a17dc20505f5089e0ff822683bf06dc0ef479f8f061e7a447c3ad111d4886038922aa2a318a48a851ed87ca4a2a078c78501e1456603a9220a2af15dc8f6514380b601848795121890a105242ac38b070a0d5a20fc60b07f64d3420f43f1899e143a129c3f1034e094a153c183005509563ee86eb0fb508de30681f9261608da129c3f104aa019c890825300be450c31684352242094c02f937d2285094e1f8825500ce094c42a862d27790a86150837d054d44f62298434a26f14dc1bb9157117d23ae03484f3086509561f89121226e017412982550c1a44f442a843b266e45641f84855a242094c1f88255227a1d9c9c7913703f2183419b931910aa221445c88eb0c721784229851709ba14bc8acc4f309fa0d748ac538fa71e0fc498b8252a71f094c9bec45307e14dd63128434a62f01a491652bf8bf64dd28efc3e123bd455e4678880a2ab0764086510f910a2152129c3f10352094a86dc53b21b522c60fc926905664afa40fc623103d224e95e8636904716649374253a21e09548a1860b227a094c89b937d262d094e8a18255227a1d9c220910f0c160fec1f8820100ce4df4890813109f64554212915911262264315891511ee22c4411852f27121374272832d22ae094c2ff803f0142105a9bec1a707e14c5e89084fb262d4dce3918827a6fa209a9b6c75d25ae4c2e95e8638a45708041a9922aa2ab0fec8aa5307839e07d297bc3fb273949d62769306a48307e411b521b83f218349c750c187720e5a7f1c1f9274e0afc920481f8f561d1a401c07104020d4c97b47e38bf24dca390c04900550fc6860930b09e64ecc8a18255089a18c47f1913d04d20fc4890850d22b21f8c9cf913700a64db496b8855110a1c823f1d13d07e2064c89047218ece18243f188b911d62444297853124d2156439043f184aa113402893cd09e64ecc8a18255089a080490d8083065a014412a876709e611347f1880510061fec44288c3122a22e4475891110f2207c297853124d20dac0c0855907e2161c390927522b21cdc3a18ccea767095422683fb0c1601549d98424a79717943b0930ca79300c4040530ba6160954860844d227a1d9c9e5912100e64f24039825524e245643049223264244da9e5d3cb278244da9e5c05104aa11349e553cda26e4f2e306935ea61743048a182550c621184226913d04d21d9c64d8c9709f613e489091590346443c018932f0bca4c2c8ab534783f24d1a9e4c053244644da9e3c60d26c14f1633087ab0d4d4f0e3318554a78301d49115303900a4c0c31b53bba60620129d9c255088a490e9218892a71b4b2403d53698a0e4da29abc80305ba230c432515180e6143421b50f980ba4c5a7f2c57109e1194e007810084ab43e48a8861f04aa10ec3298fe180d210d2329d357226e44f487c82550876454486080532776005c0399121066e194c8ac861709fa4e3498b9157221e17d427784168ca74eec01180170ca6454487c861f04aa10ec7f28fe10bea105c20a85712766141428387290aaa119c2ef53b3a1f2454412a843b27654efe6d881f4a77b10ec21a4653a2a217d487c935722a2187c12a843b04be194a9c6c0530c2e1d649c653bba1f2095421d923d22a14d5e8a890f90c3e095421d92b580ea10d2390c72106d60f2c8adc58524e923b648b88eca1f343e48a1915104aa110c860913d22b6188495a9136a2b709548a8843b0886430489e8753277244dc030861926ae456427c833925ae215444289110e461ad48ad5357a6ae45429dcc5f504b619429dbc339252a4b5a407c915101d4ed642582dca75f045c15482dca72f009408b5315867e140c98a9362a1f3450c12a913d21f244dc22190c1256b4ad430c806109f64cde98b9336a1f309548a88443272e430243dc92510f60dda7efc82311ee200212ac2551fbe01d403790f900d24304039804d275d4ece30f8430a763191c2ef53afa26e44f48908337275d206e30f881aa75f07e41588083259208c27efc2551fbe45429b0c1f926c14e0635b87469fbf450c7ef806700ca013489b8619227a44841fd9380a66713ec99953ad8be202129d3c6110942108a7efd13d228601347ef807100d606240c8818f226e4ca48ac9357227a430487c932922b218743a686b722ae1d940d191570c3244f4887832700620c245fc931d271703f496c533f8bb21aaa999c3fb274d4556281833b26653f7e8a191552242430489e804d1fbe45649ab914321824eb489b86212715455689090c1227a0fec02693ad010644dc402823d110a2274998915909f610943089155267e04527efc33b1fbd4eb630c935ea74f18649d393ab866e4d8a3f2c05d0c2e4c5a12ac255218245443f293a98c3e116421a539f8402486a9c6d2d70d6a1c8c9be88548fe31cdc1ad47e584aa43048a887f1034e1f92994c0612719436e29c850e8fcb117c89091430fca44dc89e83370c32017c1fd84fb084a226447b882302fe04c499b47e58c42096c10082532242450c27d881115fe4484310825b0402094c19687e49023) (q (ReplayFast.packedGroup 6 0x262e01f85f5082925ae158931e9293016c9b1911a8b571d9c31e40a78b56029c0928b00928b446c02c9363223d225627d90f88fd302c407445ab84a616ac9ec8069251e4df22d5c0a7257e00ec0d38253024a4e7495685f5082e10542b8847d0f6e16aa3f2cd7902ee35123dbc25b00ce028a2d5c253255a4f1c0d485ab0fca1edc19384f10fd2150c26881f30b5e22543b6881e8f6f4ab427393cb279a22b48a4859d12d61eda3f2d3c7276610f48869135229a0cd43f245ab84a64ab42fa93c7276606a42d5832709e2150c3f481f30b5e225430d864d0eda0d6c2d24895a78e4ab489f91490eda168a3f4c7e9095e1264565910d0612452a3f4cb170a3e2c622d5c4e7279622542d587e8915b18743b59380912b25240e7859f0f6e1ec43f447b7a55a44fc30e93390ed61adc3db866b0e9a0e2c1aa47e9887a453a2d2cae102ee2cb22d1cac7163a0d9c57645318402189c9bc802b05ea050a295c8130fd10cd627d84fd2299029e0d388ad21e2435488e8253014e43ec9a090f709f606a487790f51cce4cc430d93b921e6186487c40a7a1e23d947b4803f128a43dc1fd805f09f6182c5008425112a226498992390a56168c2d281a921de43d4098803527121d9c0bd87e7066a14bc05381d509c220fc29b452b8a6214ac3b084dd21fd2516878806906ba4a4488090f3067e13f41ad8dec915b251488e81a704a622b424c8e6715f607c473484fb09f2148489291270eda39b2456c9450bea4d0401f8417082a06a4237911d034e094c88f90d92276443402b80a5026200d445691490c364ee489a93d1066e0d6c8a684fd1bd922b64fe89fb0fce22b42594989882a104c2ff84f0928b06a49ce911d034e094c9ef8499223e451486c913b221a015c0528767026200d44a2809b1312262c9f14945928a250c9f1c7e127c3238431ec63d0b6218ea9efcafb0136324a9eec0a50fcd452624d849922914f6e27786aea73b01a421951b98eba46e288ec253273a44749a093d9887a43da9a0c069251d447688e8069011a021c9ce85f5034e4f5c9a053cf835213c29a0d34104a52a2e54284af15154d060d493cf227e18743b59340a27f4ecc21e9149229a126c27e8b16a23b4e7488e8621277125264a484af12a144769ce928f0bea069c88e913f27af186c328513f84a617d489f93d58c3a194289fd3b3087a45248a6849b09fa329288ed39d251e00fc2fa8415082e069c129809b035244fc9e8911ca7a716740ef53d18ae217d430d93cd09e2152c268848f0cc24d9435385df07d2080c16553cd8c3617d49e6513fa76610f489f490d8262243289fc35b21b2443489a914d0262185c89f511d8bea094c88e861d279a4f3e9e38327087a44348a4914b09360c24563511da76610f488e53cd8ed6193288ec35b21b244348a49135014a04c401a861322394f2e21e93a6a78f10f489d53b3887a447a9cec253273a01a495653ab88d202da9d3cfd91fba15528fac3e123e94e761298433255944fe0528035223b01649ce8941223a0cfc89f539d80b2250419b8339224925060fc894124821fbc429539188de12ca9c7c059278d4e0e3068234a6fb111c87d5353a6a64c229b6c28305fe216a9b1c61905624d4698a928aa69b17ec20a533387c20d5a87fc4170bfe43fa998c499092e43f298fc101263e08d2997c05b26434cdc30c82b1262b22748878234a5d3189c12852b1903a0052956c447087a4512948c62d086d4a3e30f8436a50b03d43f3527d8c2e4ab2933c55f24f948be31192b0a40f18ac97451b98c1a4c827f1c05326392496222932e923b178c31b48b18c1a22c248bc60d26d924563088fe29227014c9db490d80c24c52485c061266523f6100922e91ef1e248dc48df88824f2a46ec04f278d236e029936091b301749c848d780c24e0a467c3fb2661233603093aa918707dc93348c18efe4a1245fc783252122f6256928e838b06bc0e241d583620752108c1f70421083e0fb820e842b07dc10a41c7835e071a0e1c1af0385075e0d881d683a706c40e941d183620742118c1f9046110961fd8424846b07e411a423383f208ca3d4c7810f511e963c087a48f471e043d148918efe481a3c7c77f0f1d10861fd8420884f0fec21347918efe1e423d3c7810f4d1f8e3b487e2907f224441f4833912220ca43ec8cf10f9221646788cc8fd722143f54815910a2052402c8851009219e46188668fdf230c3f748b7918622da44dc8c3113520964618824901b230c40648a591fa22922f7c9130bdd04de489813690db244c4364869923a21a242dc91d10b5228e48e88a290ff249443f485991ee216245dc8f7121909c64858270915f242c45742ed922e0bb240bc917102d202648b880888cb245423247e1922a1f822f7c8df0bdd172646e85c89143236c2e4489f91b21722440c8d70b9114de460853690ff22ec29b487d917e14da434c8bd0a6d119644f846490cf2284232437791020dda42ec87f06ed216e43e837685db219c176485990d20bb2138c85b04e1205e42c82708fd721741384137902e04da00ac7eb00291fa63f480148fc31f8400a47ef8fde005299bc61900c24c6624c8422a617016c9d3530980c24d8a971c44326a14b4e0ff9308a51b1e1c97142138bd6084a945c06125a54a260db928c8f3b1e0c3ce527f8b224a22935c78524fd) (ReplayFast.packedGroup 6 0xf4097881322da12ec8804813870a0e2c033824d06b2061496f44bb8562318a213c05b21f646444a09161007a04bc850909d04ba17dc11583b5229645b430c8061228e10f48cf92470242049c25d910921d247bc32882b1014a186c8d784a1020235ec409851f112e109a8a3c12f220204bc498894122c209742fb90fb232204bc0929146a297097401e80672289451e24c90e9014a43fc9eb91ae80b743ec8c8894122c200f4097811f025644248cf805b087a12648a391a904ba45262fb8228a28f182c2118897115e4e449235135a35246c43b08777193543ee87d9190a203047c88450fb8876117c22e91a9233e182c87d910900b61264211889b166723a459950fb823e04ba599c63d162f1d9c8c24977a48a238c31b4941825e047c87d812f024a442402b81f7040e04bc87482a1006e0a2405281a9222e04c404d9185060a25dc89a49318256467a11cd23d235104be0d3812f232201a411c8605126210d211cc12f232208e4279893588a64e7211cd12f047245b40d4911721f2461211cc12f2322114c0979317232104be897812f2212015c11c90e90076106c27d8515162e25048b680670f6e028c8d482570c1611048c29161084a1d9c2f38934928313ec02b803b0562186459991a9128224e487ed19f0bea4482599c61908824c542124b17962e11748cf4b17a25e13ec884817989322c5a097c23921d200ec8978063025e028c21d817922da0174229919109f618642128941913a443c466918482f3018c11c90e9007604bc057820102f24644316939f005609441f088eb85ea0d620bcc12f225e106c27d8515196d04be11c90e9225e05e48b0812f087623ac8b6825b230a46a43b385e708a6464402f84fb0c16109449ad34b261923ae21d893500ba02bc03184fb0c32109444e910f166504be11c90e9230a018c01d80af225e23ac3a987670eca46a48d8825b0be645b402e833721fa2144989812f0c9924e627d843d084904be2eb861f0056464409784fb02fd23ae031803b225e05e48b080af11d621d44399255248a1ab44738941127246a412d916d00ba43f69a28230927324e48b0494180c60cb419b916d0f6e43c48d491af0bce181c31a48eba2c223ac1968941066e46a412d916c9283458403186310bce098487891af0c0e18d4471924512734a5c88048eb86d20c148804179815e018c12b825d230a45b48d4805d24360cdc428931324a604bc9c38178847344bc11c9109126224e447580b922c20a8401b8289230a00fc0d49161222e04c41828a97041e0c9c42385ff103a105c26e814e91d706a488b918504ae09748b691a90c1a43f487c88eb232124e6031803f014524c6498893588a64642498d12f0142106c27d8515151108e64a0912f0352445c09880350352445c8c2808f0142026421d80a500ae428484e893922c224c48d48459228a464411c916c92631d9c49a914712621f828a3c43b27c1451631085f722874de4128822b23be08a289fc603045525064a09100a2770e141514941806a44bc09880a500ae461449c9161007a2504051806900ce464487e916c92834614897825704ba45b41ad91a9066e18344a04939806a02e410381f705120c141508939226b4a9c10751258c0608a2891c0692751447e86c84fb116b22d444c511d80d248f2880c1a9222d32061ad8337190143f630c81a7035246148978895222d43ee0d3912ea1ef014c9e450f58c320184159849726a12cce9a28234965f2cbc599851b164d43c61648627245143be16492e8a1bb1d4425ac4d90d7e050a19ac13102f1029e19a8067096a029c91190f6814f12d419a80a70876028486e90fd0c22069c878805f09f6436444c931300ce06a487790f527120cb419d93790c5644027b4cf692545437605080670876189c9bc832d0352069c87790f100be13ec9c4931311324364305845f21f5436602f92f6928b1b742ef44b5814e117c4a2805b04a6126419a8067014e10ec25a90d9013e049486e80a521fe4574313825126f20aa40808813112e10849ae84fb22be0d4c89150ff80b64c2c15a93a4a1b312d4129894509322c5c27d81a7224512d64a282530932016c053843b0c16108c95088e1112e22bc04e84b50c7939b63158250928b0cd403380a70876094c73689450c4e10e48a290ff0c7a2394431911d013e049412890d905520b7413f828f228e453c2fd86610d1a1a9c3e18cc6a23b0284546510d85ee4a32736c0a7013a029c0508a84929309ec2ef4945a4464522456c4ef08311ebe15a8ab0866b0cd40d390f121e6029c22990f70c32450c21d84fb084a227488788cd21e90cd6053843b04a602740d38335093239b44a44335814e094c45681a7128a116404e843b226a44ec88f87af066e453c19a876d2731251604e843b221a106c4a284fb15114436886845322694436886845321fd443621d84532219446e30d85f10c9d443658c9144896b12d42908b16a1ff45143b3913a866b0d6c19a8adea1ab0f941cb4f69a47222627b2d2010ea139b627d8b169cd3189421c4d7990fe20a2456c0a1014d1ebe12982b1265e44ec3b2875f229635e48a788ad103e1ebc8a482d3156135e602c932122992c669c786ad27c1207e35b8769103d2b2e33093389403055c0a149fd8bca1d8c31c4945a23e12644a249fba4aa0052295c52b0201)))) (q (q (ReplayFast.packedGroup 6 0x43bc8b6806f232201ac89780170bee08ac17e9185119a0cdc428925506d21d4c95450ef80da43ba19ac7fb0d5a237209bc8050105031606290e9066a46a4974919f243604da19ac05b219e113409bd3cb264245b402d90cf22121fec356813711ba46a209bc80124721fec95080c521d20cd4024932122da44248d7861b0bea4ba48cf921b266e4644228841709ba10c4279852f0ea64a6a062c33500924c848b6910900b6433c06291a90c1a04dc9ed91b10bca11343b093b309db4eec31c4137a64245b402d90cf018a46a4306910908764ecc3fd86ad009e490409b918488ab175499f4137a64245b419a8337034644ba062d10900b6433c017932122da013c22a91910c32110c062845b233e4ae498c40c5866a016c86784552322110c990916d0c320fec2fa9109014a00bc024814503f2013c84d909f082a11bc9d987fd0ff620243f386ad2542031c06282352612436421283a9056e0af417484f5026e217222ac5f5066a46bc30d804908a2105c27484550a8a48f421880730a25115619a85f50092114420b84ed229a46bc30d910900b6433c01780b9009e428484e848f24ea10c42cc8115055201ec3fd86ad08aa461219ad32122da016c8679109009e445c018918500f60cd489792850c3218348c891a900e6493a942d10900b6433c027932122da445c01893f4866b1fec9ca86ad0ffa07e44a08337026216ec118928506694fd603d87fb0d5a4d8298ac305041d1156990916d00b6433c884804f046a08c430c8337232244bc22a9314a78f180c9e353ef8bda0c2c03d93df90860852990d3ef2352016c8679109235e189c02793df225e46149909161245610ec228845b010646448cf87fb09f612649508420a643016c86785f5009e00cc9fa830526420c1c88b87fb236213bc02492a1082e10ec228845b2322467c27d849908414fee2f99222a7f3096411553dfa7de46a488491af0c4e01c48c293df26f209648b093f5060a068c88b53f78d760bea9fac05b219e00cc027807b0ffa491497b91b10ff64a8410a820f0b620a2487492e9233e4c649f9d31f23694c6602d90cf009e10ec228931923214f7e02d90cf27de46a48c28071221246bc313804f2142427419693f327be45842fb914504b200b4954807b0ea6200492a8368a7bf016c867804f006601ec3fe87fb100249149509255042a0da42d885e10ea61934228845b08764f7c8c853f3a7de46a48c291af0346445c1848305236245842f982592447488c95453efa56a4fba9f8d2b50c794fbe02d90cf27db020c599d32b16654ad68d7862700b64ad486753eb808e180418f822aa7d3179c88053e78c06012c20c5279816249e29f2c86305b94f8e305844500664f862f3932c84fb19a413e53dfa632467a9ecc43b0bea194295ac43b088a4ad48c853d18bb2173438153cd8bce181c4bb9100a76700bc027807ea547014c9a351afa79a4cac47493b3235e4a8c8d48607162f2c5c31d53cda7664f2e02d8083219d4f1e0258416a77302043fe924522014ece95191a900b6113486753a9889e4df29d2c8e927234cac041532da65a18da9a8c4ef11be46c2974c5f508b64df2951c05b219e4d448c88443235e4d448c8861100b6433c02a85f5254645b415990f5046a467c429845b26564df403f802f21d14a8e8d793512322184402d90cf00aa4a8c850909d00da4e948b0939100664ba48cf53a5809645129c8c5f508b64df4874805b219e4584019807f0ffa49141449101041e17b48d89185060a445c9c3c04927b54df60229120a6a34a8c037924ea28b09648a2534b8bea45329a3c613268d4c160e4811b26094a8e88492a323094d163fd807aa547016c86791af254643a49a8802d006645842fb93450ff6020c21d84492242467a9a2c05b219e1ab49509345269645b48c8936380ea493a9a8d2a321d2016c86791af009e4c843fe87fb248a1ab4950934522da18849a5919108a248ac8da9161263e4bdc8d8534ba1fa4c2a9a2c61311b54bde18392f6a63f17cc3b7864ca547016c86791af056a013c01780a526421fec40781010936128498f92a3233d4c8602d807b219d4c7e02d90cf009e46bc2509191247a01d403d916d0ff6184c35688daa62f4cac03d531580e648f28afc61f22bd4bde2f68214a5d3125c96c52bb82c60c92956c4670cd54a9e1778358a4b349641b452a388aa464287ec04521f945560359154a4471dbc8da521b80b61124867515f88aa0caa8aec071228945362288414a29718b412851478c2201540178497257543f602d90cf087610fc87e5135900e031a880c03705124a7a87dd25506d9250602e8337248124c6300822a825f0bbc1f0835880b7016c04e812e90270b74960863c884f14e4289405b884e016c64c4239876a47ba02dc05b00d210ec4098238912f058c8e8481380b601a4213894122c200f421d812f088e467c3018417024e08ac1148163076a4e7415184cf07164b7c25dc1870285109e4a09161025e09748d48427088e24c2213c12f1282458412e91a9230a1d9c12b916d0c7a2384356938f2201016e4a09161025e464421391a9088212ec02d825722da4404997893089770494097405b80b625048b0803d102608ac1da84ba9027464421391a9088243ec4a091610c0244d225dc05b23de0a8c8c884272352110487d894122c2) (q (ReplayFast.packedGroup 6 0x18ac12754398aba2242a1bc4d7028550d60c98358a8670f5c2c987a6a68305149a0534f8baa4d3aa18c281061950be35f813aa3ab03cc8ea542d8e621ef2187c2e306c60c3aa15c6010bfa1e7a8c2c585230950a61df921c9183159c46054278f9e5096376879aa847091c8be53ed8b164fb2a10c6c5111d507e1e587a4a3a724848e9541d874e1b4c3c7541b842e0bc419053f58ade0ef42cb87c507ca48743de87bf0cfe4fd2a09c0d72825506613983e905a1505e877835aa82b085c1905413819a00aaa08c1050341503e10b825ea81b0bbc192540b8a8a123aa04c5fb082d501e384816f06b550162c99190a80713c42a5848ea8030ef43e7856f0f354bbe97787a488eb118c23a53ff82c613c20ebc3cf0b1a05dc38881d7068a4ff64388838a7f717fc20a53f58c4649ea9f9c4d302854fc608282caa7db1c343d253db8b2203f40eb53d9853a4f2e2fe822aa77b0eb42b5866d0f214eee3c9829ea72f085c1915351899e14429a0c6c506494cfe036802a9077037415144a5907612927b2c6231ec94c861eb87a5263347240ea52c38c5210c2454c58f08c622a295bc0b90cda0a8a95ac69f0f4d4966493891b112122a63d388a90949495e1c5829e8d97158c365878ea3a71b2c44751b5a3f21e3a8d8c87d125946be1ed82d0a3531c743d2519187a2461638787a49fc318a47f0516d88da15528b0c29d225f09dc345511780924d3287ec5d90d1543a60b7870906b1433e11d82caa183336434f8d38a13f348474880c3173d2cce65480fd18d52c5e02984430c32020495b84248cd317dc31dc03d0451116622c934083bb4bdc1839258827317cc59940c5809e01ea02dd185018a077433491af02722c5c31d861b00b6433c04087fd248a4bdc9f991b0818b46bc06281390bca464402d8443219d07768d780c5027217948c8805b219e110c31d81dd22c2461402d90cf235e031409c85e5232209648b686190cd22c5c84f8fe30ff60aa435692a1235119a68d780c5027217948c8863b03ba016c867802d006600c40179161222e43a48c281ff04b202bc87e916d121644bc03591d2827304e421d93ca827318ec228919103ba031402d90cf0ff61ab43348033006200bc8b0911721d2461412c80af22da2334897806b0272494a334c63b08a246443fd86ad218219a48c250c1962e03148d782a9059245b4850c619046919a631d87fb25421ab4228919103ba10ec58b91af0c36031435581150bb2199c33490a122c2096492b916ca143016c31d87fd248a07743258649018a46bc850909d040e4bdc12f91b124a20f9486084eb09ce15543d891b4a1831c0c37e82ef2181495e30c91a9919a4c24212912f065a13cc8cf4b17a35e18ec30d80c500b6433c026805100a60154897916d23220b2492b91588c77016c86791a90c76014c8b692b527d921769d2863c827704ec17d463b8c7646448d780c500de18948d493bd00b6433c041932b11d221748c2860d0ece4fc48b6485d80b6433c8d780c500de46a431293bd01064cac4748b168c7721748b091a900b6433c20d863b005a00c4017911721d2180c9619351082e4f9c2428460a58746a402d90cf253711149d2525180da43c2911c32d0552467e0ec910980d64e5c0d0463b80b6433c8d48445213e4cac47491852352016c86784450c161d9c31d509f80b60204867509b80664b0c9f4485d80b6081c13481dc86374e4442441dd8636016c86791af018a43bc8b6805303ba4584019807f0ffa491442e85e5213e43a49f4909aa13f427c062885d00de02bc08d8110a13f0c6c02d90cf235e0314877916d00a607748b0803300fe1fec356885d0bca0aa49c1909b88a246a242ed191221246bc06290ef22da186418d805b219e07748b0803300a6426c84f807f0ffa1fec99592450d5a4a84474929f042a4c2411a90d907460b8c1e6826b10ba21c41a2836325ee18e48d893fb235144260ee91610bce46a48d785e10bda488c8d84b338c361dbc32749fd8b2e1ef218dc0c5235e016c867843b0bca4644222831b235117960379374863746bc30d93d883bb46bc02d90cf2212077421d9375232211148d4861b0bee19420eec31b222e4fac8d8805b219e46bc06290ef22da07748c8910926ea11448d485e50c1a1d849d28638863744240ee9191235e03149ba805b219e43bc8b6805308a246a459993c883bb016c86781dd222e00c48d780c521de45b430c9109233e3f8c154831b004a4c8218dd1af018a43bc8b6861900b6433c02981dd222e00c404087fb2542109427986ad26120cb48cf910903b206820eec9fd235217dc8d7861b2212016c86780c521de45b402980470456467c18a831b027207743fd929b0101077609c91af018a43bc8b6861900b6433c02990a1213a1ab49509309046a109419682a909e606840ee83970cd21aaa4fed1af018a43bc8b686192212016c8678053214242748c2919f2632445c01880811fc61fec99582a90d5a4a8447486032612109419684f313fa46c499f802524a207740d0533f818a4c860ec8116a4a30064059925104554c6688480c500b6433c9f5813923621d8c2f28925253700bc87480af24a5442602d90cf018a01bc8c89109235211148d790ef22da1864035912f250b020c90dc7fb254243628cfd1af018a43bc8b6912f12164612884d1af018a) (ReplayFast.packedGroup 6 0x4b2a91fc5fb19c54306111829c99c7120c20a4ce1837206ec9c24cd3867231c24bbc4f9162d17ae37584f0801351fc00485ea8cf30cb41b487530c9d17ae016804b007e0124a3b8feb1e2e3e842f586788d67014403d4679810603142218449089a3df4824906522be41f22f5c7fd248a4c5481542d986fe06d41c68ce116b90026a3f803f06fe0e44151947f0cf20024669828f19c625dc9ba8f0721821acc2f580490426491447182d91e22182c220863685b311bc2a0854f24da0b6427850c1801251fc6698ce3051e00b43598213108a202c7d494811ddd3ea605280c692ef51fc0048cd319c610ec35985eb08b6113c7888f070c1625dc1094ce3851e0dfc1c882a30aa615046714ce19a3205341908ce099c7123c78684731a3500260dc81bb24a60024a3f802d28ee3cdc2f58ce3108a2124431932b05ba0aa4a41948e99c751dc94f8f368d3b186498e40098cf251fc01680090d3a338c02a8fa921823de4a4182a90592402430c8235109a4914109804b1fcd430602a85e3088a51ea7d4c055005a3ea40258fe70426414698b88489f53178c222860b26064eca671c02d19c60a3c7d487fd10c20b741549483018a3dca7d4c553037215242a0854f037649141099253274d338e312844f086923de96493b28d3b0024147947f005a1a7423990610096094c9f488451092218c99582dd0552520c0628f768d3b154c2a0848f06fe0e44151828f1a350c6e21d844b0bca4112128c31b27d1002633c947f005a09442f5910110924cac47b8ceb0bd64404424932b108a202c147802d19c610ec03d8009009e031c239869c99c717ac880884926562114405828f27724ecc00480c708e63ddc82084510bc923de128867928fe48fc47b85eb22022124995802d19c633ae02a807a99c70dfc147839105464144103837f0a820e342a7804906523e5c278830b09ca338a47bc5eb22022124995884510160a3c01688f718b7031c004807a9333110c224904091ef17ac016837f07220a8c239804911ee10ec22d84512772015482048f788e617ac880884926560a3c16c8083018a110c34ecf770bca410216cc46f24da186c674931f0de6339c81d83051f5109460dc81bb04a20b64929807904bd0b66147837f07220a8c62c42518cf251fc1bf8391054606e40dd88f70d3a494c30d825105524de4147837f071a26647fd87ff027233ac431832318b60b641b38c4c8d3b19e412c869d1fab06ec0db82c9022d1a76147807928fe00b47b3869d014a43043fe8809018e116c7ea50c1805a03127eac46f097a16b47fd4ceb8ea60cb44cc880124aa01247c6836906123fec3b78ff291ef06e40dd92531fa91a761bf83910546154c2a0848f025a094c2398a9c8cf319e4154947f0d3a23dc669c03f1dd523de14782dd10c2491410986b3809600fc77d469d87220e1c33c82cd05a20aa4a3f802d292651dc34e85eb253e4f94422469d805a154c2a485410a9e51dc35982dd10ca4cac041807b0876015447b4679a8fe524ca3b9497293619e477d869d10963f4a34ed493293619e477d947f292e51dc01681bb036e1acc91489990ffe218ca4c869c9333020c01685530a9215042a7843b00f6015402893a71f5a064c94848f786564e9a359c6050c5a18847ec8fe700aa178c222932c8d3b045c7b346798d3a51fca4994970cb251dc2f58213108a23bc33d847310c6526433c82dd05be0acc359846f28ee06ec0db88f7022e3dda47bc37f07220a8c1f7878b036a15241c3909f21821f0447e87bf0e6216b43ef46b3837606dc7b590050246043234ed49b06fe0e44151947f2926525ca3b85410a92154c2a788f7005a3cdc77585eb253e2104356869d25463cea34ec6591e6e17ac016929f248a238c420949d1e9218849148f3f1e6e07dc00e837f071a01242fa8f330642177c18286b31332334c469860f0d3a3d5c39d8ceaa93b181c2268636a93700fca3f5499856a0b72a4bcfef1ea200b41098849265600fc78d85530a9215042a781bb036e0314a4ac1172495524e0dc81bb24a55246310825090970acc309805305ba212c11a548f818a3cc2a3bd48f28ee3d32a47c289051e3faaa46d48d056a0ac4808548d8aa615242a0854f1ed60acc9255483837606dc08b547fa8fe06e40dd948305160a3ca45d2531e6d52261c8838725394c760dd81b7022e0aa498e548787920fd24cec1b9037626740155485823e482aa41c37f07220a8c0dc81bb134a00aaa40c123241551fe0dc81bb1e9a00ac0ff8feb05120dfc1c882a3134951f63188266a8f7182c9965479837206ec4cb802aa8ef0a2c79b48bf8ae60ee445f48b589f222d49ae54758186071aa39c23b04cd51c60b181aaa8df148c2928b02a8db2c94a35c525166951a62cd8737033a144a445c8711115519e3c494658cce1552a31c20304020b2aa30c5850f0206bc2af8868a8bf09e4168545d8dca1bdc2ef545b8baa172c381518587a24612a2cd2190b4d515e2ff9387082e515607081cca8a7152c2a28512a8a316142c38c14a89f0f741f587dca89b0efc3cd544ba4f21552a14c57b285151260ad8326a7e30df41bc823d27e1511e11e825ea88b0fa4169c72f0b321ef2167c2d3070a0b3aa21c23b06b550d63a19434a88351046de83651b2d51061b383611be150fe11d8855059950f61f487bea877))) (q (ReplayFast.packedGroup 6 0x25ee7e982b11ecd25d633093488fc709441c383910596024c1bf9493053a083c3f185d7132e0a2489e8fd890cb3f4c9c78fe68fc7083c390c1b9037600fc0154251870e0e441658093041e3d0c79d8f310562094234ec7c30f3509460dc81bb007e3384015843512f6027c49d409384a2083c1c881b9070e06ec34e82cb0e423cec7988499056231944d78ab1012600aa390c3910d3a0dfca49829d04a2083c1c38391059606e40dd803f19c200ac2ed86ab291a265c4d7828926611a76a42820e84a3083c0dc81bb04a217ae0ff803d0055094612890051e8e083c1c8837f070e0a741298289023e0b2c7bb82b11896024ca3c42d9837206ec4ba802a84a3482c8028f47041e0e440dc837f070e06ec1658f77056224ec015803d053a094c1448a94841f0e441c381bb036e17ac53d820f2082094483582d9059a401408b82b3025a3ddc2508ab085b317ac1078f0d14f6410402a8c531e8e06e40dd82012926094c144872120463e6c828931484a30b64004866104a217ac53d8f9d0c361aac1078f0d208201546298391070e1f8c165869d20091f8e00482510bd629ec7ce839106fe48b433085f1275a42b434642d98bd629ec10789991e19083e107899d18a6267c25585eb08de094453d8f9d0012154c1c881b906fe15242a0854f0376494c14e93ad0fc634349d3904d05120b649c888649a1b154c2a485410a9e06ec0db8055092e12647f7924b0512045c03f82a926ad1f8e3f18f4298a706e40dd92532799267e4ce8a7b133e3d0c21f85eb041e11bc00482511f3a17c41bf854125b2181430886190c2a3d4479d8f570cc208045aed3c524f61a2a4cfc20f08de0e440dc837f036a06ec929829d213d2676107846f04a217ac53d8f9d00120e440dc837f03763bac7839253053a3bec9d682891e36125c690420f837206ec107899d24a63bea4cec37f0722081c14e820f1dd60a2400482510bd629ec7ce85f1037206ec4ce8ef3133e19849d6868d215a0124015825f12e9267e78381b903763c6c24b899f0e4126761bf8391040e0a747758289028a4e12107c5eb14f6266410742d9837606dca4c82dd26aa3dca107c5eb04a229ec7ce820f05b23d0a3f1c4971ea10b660dc81bb2916015400485f107220dfc1038033053a01fc3fd87ff254222bc9d78f510cc24eb434690ad1e764cdc30c931d1e61083e2f59027249e0dfc1c88207053a1f8c53d81b5041e2d7454e899d1a1a04b402484091a320b646298f96841f081c0dc81bb041e00ac5adc20104bd083e1bf8391040e0a7401785eb14f606d40248405081a2a6c5ad8d0f025a314c7cb814d0106210c1074c53805e06ec0db8055228e4ee403f85b10ffa49141078117263a05347c88fa3047643c23f1c1b9037625d462987e318a1493e2f5825114f63e74004855307220dfc2a485410a9e524c14e93a700aa00bc2f8914700fe3fbc3fd8661275a4a8434690ad249d52562a983910a920e1c2a0854f037606dc1669494a75f125c259524f80aa4eba813c0830ff64a84144827f005e17ac004825114f63e742f8924f204e451ca498fef0cc24eb434690ad275f3f4c99b8619263a3d9a856c61b03720dfc2a0838d0a9e06ec10092cb00561014856864ca04f0a240dc81bb204d493e53d81b903760154813d2531fb13e767a48f1120c2411402a843f005e06e40dd81b724a63f9c144807f27721ffc2d8886325b212649d78f7894f717ac1288a7b249e3c4483084491e9206ec0dc92531fce0a24100802b00923e7401680830ffa491498a9026a9031b7436153859de60dfc1c68f0306420c14673523580fe4b249a351e380a64e349a350ad8dba1b0c3b6879a94f7493c20d85eb04a20e440dc837f03763d247889061201200bc02990ad2102494c14e8fe704c60a2453d812d06364ee42d8931ca15b014c0dc81bb05664d1c427886305ba0a249298fe68bd74e1412885eb1e9248d4840839103720dfc1c381bb089e478c1688f79056a494c14e8fe7051242b4625538584a217ac91a8391070e4114a4082510bd63c4491a90811e9206ec0db84432066045c7bc45eb872206e41bf81bb270a17aaa47cf3b202240048198f6aa903520416845eb8bd60022a3fcab715e251ee16b8aa2a7c7523463545eb8be215042a7848308b6445c208868f0d22174c2f58ce8a46b002491a8084a79b00cc0178f36a573015495c92e2a70b494c14e523586fe0e44916d49305390946004839103720dfc0dd922d04a2494c14e808484a3094422684471e1948b6128844d2926094421d8eeb1e363bec14493e9108a218ca4c8eef23c6110478351e387220e1c0dd81b7022e48d419540858bf60212856d22d04c542a679b8f43213701549f15033814a3fde25090fe9fab188c9e247e3880a00aa128c009072206e41bf81bb04a23bac2fd9253053a3bec9f493cd248a3c6c47186610c7a1d8478f8f2b0f261a32128c25110b90216241808484a300241c881b906fe06ec3b387610eb6494c14e87e304a240ca3f1cf571fee426c9e68053009e42a480a8fd51f0509460dd81b924a609443f18f5d1ff6426c9e68053215909460dd81b924a6478c7ae82511ff5478e3c985fb037206ec34686910bb6478a98bd3170c4e188c80a5317a15218ac808530380aa1092951c31f02d942b62fc86b70fc642b480c926d8cc2) (q (ReplayFast.packedGroup 6 0x4a41518f4d005e4ecc05287fd0ff64a844d6823d0b7a2f6c5e582d703de30324d6cc51224a51da2dec3fb009a090411e8cd50fce16f49c589ac99ab05c40b98d4301fa10824a1c009041e01d482483fb00e23f040368f7d15fe3c5c026843f20ca06dc40f8f4d005e4ecc0528a6b12862a0c3fe82410fce05c456b420f95fe3c5c004843f20ca33547be812300de207c7a6802f041d33568068aff1e2e06dc004804d087e419466a8fc100e6412430c88f7103e3d3401793b325b229ac3fd80fd1a331ab411a48f7887e41940948f4d11ee236a66ad00d15fe3c5c004804d087e419466a81291e9a0ac401793b3014a42b43fd4cd595fe3c5c004804d087e41940db881f1e9a00bc9d980a50ff6475c8564aff801210fc83285490a9e01a4032812b20923f0428884fb15fd083e8068f172092013430c820f1f8201ac7be931b11b503161588337018a4b241184009801210fc8328129087e419440fc045090a4b9230bc39106fe06d40dd80e901da010c14f45eb824e00ec051443f903e185c7a6843f07220dfc14f81250bd5207e66a8f7d1e2e013c21f8feb0066112403f87fd0ff640ac92292a125ee425c68c904909324b6498584210c2a424c279909d103e428a68cc43f1fd63c5c0198cd51efa013c224807f0ff61ab430b8f4d072201141c38cd7201a0b2c12f938f0562318c228907c99af06e40dd820100ea00aa66ac43f0c2e3d341c8837f053e046c2f5c1b503760114073443f837206ec929843f1a323f0221fccd5209217ac21f900d07220e1c0b78d711efa12641658cd7258d35c60318f17087e403466a90490c3201342f586171e9a06dc04187fb0d5a08d41548d658236044a68cccd5209217ac21f900d00d64cbc7be4cd787220e1c0798499056201dc165808b1ac93356039806f00d23c5c0268fc10bd610fc8068cd520fa18349af902a99ab3f047be900d07220e1c1c68451059640ac1aa82b1066e350a2f5c5eb08923c5a2f5d49300d210f4824443f887e3c5c03385ea887f33540dc81bb087e412403a925299ab185c7a6804329260134036806700ea01c47be8f1720923f0424c8cd51a32335c2fb93f91ae22a1401880dd1f42058c9f34d7180fa1fec95084fb08413466021912499af412424c84a908c2324a66ac25920fa182c96e4b6d82364b9230bc0b90c2e3df466a8b6d1e2e185c7be84a901720024029822f00de01ac66b4cd5a01a01b40494b6d8c2e3df405c8063001117ae0dc81bb0bd5185e05c86171e2e2db424c904900d200225b6cd19201a03cc25485530a8202e4247839106fe06d41c382a305960ac45b68d710186335268cc6171e2e02e403380088c2f03cc25485530a8202e4247839106fe06d403c861701260a8c09680751a32412230bc0b90c2e12a42a98541091e10fc225904920fa17d48a680170011185e052804f201a185c7e0802f27661fec15890ac8c2f4034027844927661fec95093372092185c3569241065a43c230bc60d0c2e41f484e914788a24542878c7fb2542013c0dc81b7266e412403981a10a1a016c96b902aa15b07e440786ad046a08c407f85bb02e21f8268cc4991a3142a62c981d4a13f01bca41431b887e0c6a813d1251fd53e8e835934720093e768268f9b9f8a083c8084f978ad60eb43c84f9182ee1c747e54f03a39a0fd277dcd0f1de7126c24c904c9dd701d48a54d1f8ad61e4268cca59153e030c5844d0f8aa615242a0854f1eee492c24b8f729a1b06d40db81f499d30fbc0fa4ce3a1523d22670c43f228d335e8068fc1209240ac8328619087e4d7a629d3c524f5021604980851dde01bc783806d1dfe01ac77b8549070e0e342a78f0306aa0cdc28884fb1c012c5e1598d4a94f70acc9da934682f3048c089408581260214783807500e60e1c079839105963bfc15881791dee3bfc1c3838d1e0626be1aa833718c1267e958814e82f3024c0428f0700ea3bfc158838701e60e441658eeb06fe05e41518f17051e33624bdc49b156105e60428f0702f211440bc85f1010a3c1c30f809300e6193430f85490a9e10c4795876d0a2525ae31293648fc7120c151417981260214783807504cd021620d80f3012615242a787e31dfe01c477b851109f60214786812d02f1021604987e31dfe01c477b84fb0a92153c20d85111dd60e441bf81b7010a0aa415a8f1b126e0a8c78b828f17a203f468f49378c4e4d92042c0930fc63bfc0388ef70a92153c20d8511126e021427d8eeb07220dfc1518f17051e34b2042c39101e60e1c1688085072203cc1c382d10cc2024c125823d0046005c1bf8541071a153c14e85fd259608ac241868b28ba1b0c9e2879a926f024c0388ef709f615242a7841b0a2236123f1c0f3012608bc1c3839105960ac430c8eeb014a01349b0896b10a61264250889b1e1a3c6c3f1935d1e4604543d58f2a8fc7106c775839106fe15242a78441083a3c4430d811519d24d941518f17051e335c397850e841f13ec58b40938012083c16c80928e43144c9ce42d98bf600fc22e8ce28127083c04982010e41024e049920b0126047c10742518aa615242a0854f1e860a249d3409381260dfc1c89493053a083c0048387059609443f1948d12ea25ec01b8289133a4fa4422880b0bf600fc390893705b2027c20a846f1f523dcc01f8ce1227926767bc82b12011) (ReplayFast.packedGroup 6 0x5e482685530a9215042a781b720d64cbc6b2924a82f3014c00481b503764d1c53d885304fe4cac03f802d02e7123407740ff811201e4004900121363f4c133849c8113024c026889901fe01b4035808915fe05cc0bc8f3b20023ec4017860b243601fa0bcc09301fe01b4044889915fe05cc035804d0c1a05e4017831b1e6905e6049804d00fe1fec35693830566024c036806b1f3905ce049804d1e924024840802f2469022644c8aff01fe0024330809300d601b444c804d011205cc7a190011f6e00bc03f87fb0d5a4e0c99282a9037e41520b9c093009a226407f806d00d6002433081730112182c0bc8f351e760c6e9af8f3e82f306dc017807f0ff61ab49508b331f624e0c1548178811341147a490091f7a00bc30c88d700fe42243fd8089037d05ce0048661012603fc035806d11320c6c2258173208a40247de88d7037e42220b9c89901fe0c6c96d889901fe0c6c22580090cc2024c035806d26ca06fc0b990011f6e4c9482a4173812603fc035806d009a05ca225c093020a01e42308b0086370c6c8308445208105ce0b9802f0896110c8048fbd11ae4222225c44500fe1fec99592a111d218f42258fb11f7649f47e5444b8c0a43620b9cf491e6a3cec7ab844511ad03fe44c8093009a002407f8173208a3dcc7a180a508964ecc3fd86ad101e4e3c800898302020aa415a8937209926b62a48387071a153c36187930f79260e7b98f430012112c9d987fb0d5a4e3c80087fd101200bc05285fd0126008c00b838d0a9e260c330862725961aac353823d045608a413f80c708de1a2c5ae905a8897112c4d6904093073d0c7b980091de641044c189ad887622d24c1d3b3265623a431e8767203d05ce07f8899012601340b984450c16260c03889ad005e01fc96c87fd0ff620249508bb921b23d825dcc09300e200242fe8023002e0e342a780a509422ccc7e286610c4e4b2c35586a7047a08ac114827f018e11bc3458fcf16bb51743d586c29667182c86c49ad8c1611149428f349307182c2228093009a00241c883870596260c0178f311e76237448a88531ea2226c3308425037e13e47ab4983870e0e441658093088a013400485530a9215042a7807f0ff61ab44c18f6b268e492c95c8f830c4623dc7c34983888a024c026807f0ff64a84356838707220b2c985844500124e3ca4786610d564ae498b4173812601347a48f79005e110c03f87fb0d5a05cc7de80712012186446d41739ef23d2404980ff113201e40b7817300ed23de33087ab0d5105ce0048017088640cc84086270cc201342fe802302e609fc11481f7847a1aaa0b9c0090cc20294017837f0a8201fc3fe87fb10124a8406388cf08de2d7484440ff9132024c0268391070e06dc96693cd15fe01fc3fe87fb248a4a844d683fb11ee0aa4165824700e208f407f8fe71e923de47de81f727720a2405287e70b622ee40b9842481ff0fec049804d279a01fc3fd880f2542182c212909b1ece3cdc7d680a501fe05cc0bb89830fc126b6822825111863f6247bc093135a01e41318245009a4f3444c8aff00fe1fec9508b3311ee426c56f4b33812601e4131824500e201349e6800911322bfc03f87fb2542008c7f38f491ef23ef49dc9033119e17b4840908915972b2c8424aff888611348224adf9ece4c2c7f749ad91324b340db8ce318b22f0c1448b331ecd25ae227923e9133024c03a807904ce22624a1c44f116923de9b280089133024c1c3806f072201d4165889927c522d6241924691330e1c049806f072201d4165896b0011194e31286aa8b7b40141588f76893b010c24e45898ca605fa27ac5fb089a08042a981b90a9215042a781bb0092335c01593a700e2182c7d684fb21b2226491c84f528121064241846089eb1374277852f0ec23fca24ec5fd053608a221fc125010e024a15ec0170076024a15bc48725c9083e15f84a10fca2f720e0c1b90376176c01541bf8c461aaa0d6c75d0c71049e3af88b481130aa468c4009887e41940048f4d0252207a004c43f20ca002422e8f17024e3e840448feb037606e4929802f089e412402a83fb08b641f4305843b1dce06b40da81b701021ff43fd86ad25424c0c86c84230b1213d47e0806b00e23df480680a5093a07e498482350fce0ba415e82b701fa23dc52481c1037e44da093c0891fd6012c21f90650012117478b802f089e412402a845b20fa10ec0dc81b501024cac47488df212e13bc9514089887e4194004845d1e2e00bc21f90650012117478b845b20fa179c2279049124a1d9c81540098012083c0448f7d00de018c2de4089841e00240448fc100ca01cc2de40898012005c21f90651286022478b8033005e3fac7a68603224102264a18009002e10fc832839106fe2b7c04481271e9a0a8c01b9026928726b4004808d1e2e10fc8328bcb103e3d340528943201a00240268afe979726b44a1900d0012013400b843f20ca022478b8bcb1e9a30360528aff85622bfa5e5d2e92242180c1314adf801201a44a1904902de40342a48387071a153c288902b06aa13ec19b8ade95ff42b49a249ad81e6250c8068009002e10fc832839106fe0e1c16582b114fa04a4151912528ee312a4a1c20f001201d403385bda092110c78b420f8012005c21f906507220dfc0db8aff1e2e083c036807500e23df48248fc11286))))) (q (q (q (ReplayFast.packedGroup 6 0xa72001c00911ba000c0b9808911be26620b9c00311ba022403c800907220e1c66b8179012601cc03782cb02e652340fb812d1562093c18d844920d50c6e03c812d070e0e44165838d06aa2aac18d849b1f760cdc811431b9ec20cdc7b7424fa00a3dac24d901083ef237400488df011105e6243800281cf4afc00440038012022446e88df00062374044800901ce05e40fb88991fb200cc127904d040200240dc81b50376123401580ef009a01b413f807f1ee61ffc15a93e4849f002404480e703ee188410085f10cc212342ef85dd0d1507de001817901ce237400481f7040e112a0fbc1790006400402980e711ba00240448fd9006601fc3fd86ad268e4134330861b091a2db4a44417981ce02249bb800882e7187c9b240e7849e2374001809302e6039c0268023001202242f880791e8600bc03f87fb0d5a07dc0369001268e4134330861b02f107de1c883871ee604b40fb904d1df60b443d7424f91ba000c049817301ce002404485f1229905ce02690411e8e335c039806f005e40147dd8f77018a408a073c46f0126008c46e8009011217c403c8391070e05cc073861f19ae01bc165812d155e523433086a90bbe260c40d40e781260134001808900123d0c4d6802f00fe1fec3ff86ad115e039a0b9c46f0126013400188dd011200242288f43005e01fc3fd87ff0d5a22bc073861b03ee01b403590011f6e416c9e2936720a9039e026904d268e12cc800806d1df5000e46e808900120154073802f11be000c9e68f4701061fec3ff92a1115e4d747ab861d02e64f9c23793af1ea24f147ae41738112000c073802f00623ccc02a8f3f01061fec950935d1eae187440092390d5a002404984dd09de3d543b2852f09f63cd47ae806b00e24f1456540038012022446e80e711be00cc00185f102e6094c24692e502360c6c997849921fe3f4c7f782010c4219840bcc6a70d1619e42ef4173801223740da81bb02f1039e46e80890012237c073824f00aa106c46e80890012210c44c8adf00fe1fec95081731a1e3bec985906a82e7015403f8009036a06ec211827f02e52b7e0db806d11b5226612c849c90870e441c381b7059a359457f841b25b2343c77d88432009039e1278009011217c433080e7091a1a2a073c0890c360024330824f0be20e441c385dd0d56039c96582ca90cb09fc16e40e78012237408d81b5037603a434480e68bbb186c33085dd113119e6330837f0a822192127c0930012022446e824f03ee01ac036861b0cc2015403f87fb25421ab435586a7055242847d888cf202a1eac80c41f78c3619841c88387253a024c01185f10c3619842ef838d0a9e07dc88d86790d861b8436e93f9259a1a3233cc0230be2186c330937083ef186c33081f70125093e02a807f100249543fd92a10d5a024c46e8009011217c41c8838716320b44565862100e22ccc2d886111ea24ee456f825927f2093c17e8679205d2cce02a807f0ff64a8496c8425166613ec7e24b33894213ec7b04b1980aa01fc3fd92a10d5a024c036806b15fe109458c934709f63ec258cc09300da01ac7cd4aff8c2218648084acb8836523ca4690a0935b008c2f886610c36177c32686a7130715241c3838d0a9e1c9c3de931f0d85237e22d923e91bb005c022809291b7046c97044238ffa1fec92292a1084616c4308929f1fdd22661bf85410d4e219662989ac9087014c117807f0ff61ab495093471f464cdc82640ff8d16038c346408981fe0224243c00908764afa094c129056d03fe04480ff090d13d60ff80430055121e00481b9036a06ec022848d257e03bc972827f05363f9c01984872012080466b802b208a0134036807100fe3de47de87fd0ff64914950929f2616233c2f6908121124c5c5654487806601e4029807f0ffa1fec92286ad253e16c446d82351ef20aa408e909f08c103fe04480450112002424680ff19ae13d404481b5037603bc972827f090e230c424932b00fe014c027811b1ed5121e00481bb036a03bc14d8cd71fa6014c03f87fb0d5a2374243938289eb03fc0448009036a06ec01680330062335c2fd848d083203bc13f829b1f1a3f4c2778ff30ec22c64409848786360aa484f40ff811201e400480ff090e00b40198031089613d4254855289eb01e400481b50376123444c80ef05363e342fd841909de13d47f98865257a237a243c983008a00240da81bb090e015403f87fd248a1234077884304fe230c44c484380aa01fc3fd86ad0ffa4914004866100f206d42a0854f037603bc13f829b1186219410086270bf6106434584f5250e13c2243c009036a06ec8208487056e04740778f7304fe0a6c0278fd900fe210c4614983895201e4004855388c24afa19ac5f90d1d03fe04480ff0402154c19a904d0c0e00240dc81bb008a00ac225804d27c10cd600481b50376015430592d900fe1ff49228983008a0cd424688c304fe03ba4c1c0090942125c84d8045113312340da81bb063603a4077811d0536094a2a9c201001206e40dd802d000600cc19a844b1fee4cfc18d444b8aa606d42a485410a9e06ec0bc93a6866b06d40dd81791fdd0c6e0da81bb1ece05e6246829b01dd03fe07f805307220e1c166808902f20c6c00b802d00fe0cd4a4a431b82f2014c00481b503760c6c24382b701de047414d8f7f1fde00cc19a807e8637) (q (ReplayFast.packedGroup 6 0x1cdc0ce83589eaf15d47ab52b18ace11cc3c8424da876456412692a380e21452788c2ef2142477c3c38f10a53f15c4a014ff78b3a0fac7fb529d87421e3a948c7430f814a1638489ac9e230bbc8ef83e10f123c42939c6f324a3058c1934f0d876a3c34190524f842e0a82925c6a50d463eda91fc6f1043e0c9a160c3e1036e062c3f28397058210fa91ac21d064d48b61f486a5059a40263158f609fef40247fb8f60a43708ec3f251d78b1e4ad28d4c23b06ad45767a4892ea2b706442158514a29b26b48a5d1c903a543a64d690e903a544de0b182f1212544960d3843f03e944861028fbaa13f0f2c84f511ba866475485450ff8f2247f42a950f7923620ac2b585530f2202e43368238a1e314e4a0550cf923620ac1da856b133e154c3c8838b256d42b60ad8740a1471e2413b8396a1430ed411286f10645427e48c8921213b24947a442a783120a9a84dc06301451d060728740a12f08943788326a127060c9f9508582de4cea840c4cf1b6141f60dc82f123b941362b583ad209a0712835c6450de21dda7f5c10b1fd54196111815f064d416e8b5912d066e46020b2c16528a941368fe888ea06740cc660504980d206aa822c1cb01ca512a820c6fd064940ce1b28c82a05f0e2c166502b97960c9a813c3b725fd40560b781aaa023198414f500d876a0e2c18a829ca013200c47e806d087d40163259148a003172c9d14ff7a4a223f403881de9fe702e42a9494987160df41c889489fdf0e2c1be83229fd704240154fe7843e3f6605082689fa7054c0154fcb8c961dea7e2c2f30d853f061918325008e08a27dec2f30dc249da411c72f10453eee178802a9f6f0ed48ee91f105e6177a7d8d1cb03a91d062bc81cc8e771d0439d4fad887211827d1c2cd1f360b427d0c27905a925268f88949072d3e761e483c518053e6e03693789f1b0bcc1cb4f838b9e172c3a64f7f9e1a0ca27bec39723e209dc2ef4f7980e223f27b9c04508313dbe35e85de9ed7018c21f4f67913206fc0784f618b3a0fac3e04f5782d207327aac6a50bbd1cee39d85de9ea309dc9564f4d878a47a27a4c7f707e93d1e1e481d49e870eec07282a29e7f1a8c9564f3b877603948f74f3787c60e5a79ac2770cd53cce0bb8f318b1a074a78dc21f04d13c5e177818b06b13c462ef8efb04920d5a786c38b05493bfe18a82a49df71cac39a85de9de7085c1344eef84e60a7a773c03927dd35c63c0915a84a300e412840c580a60312040c0530101359622192b89a3309648ae4d0f80a64d7a55ac6f3156924de2ff893681df17b407746b387ca50d2018c0310d65338e2c9932099ab0ed49cb4c53889a43da628c05926c121660fe885885db07f417647eb83f61faa42bc1fb10ad09c60fd8270902f07ec40b486787fa219a232c3fd08c92bfe1d48afe935b164c4d6498387a2260a3d7c3b90f5d154e1d68552849f01a41274c4b80c242825eec5632839233e2fb93f880bf017c46742378bfe08da5e5c04b22492ee62bd944c8cd30974334498b88be262a5b6c07525212d7602592d296670f5c8e589230b2626b40e9870902de144a58cc3e90d4a08fc9024aff8ad251d256fc56907ea479ca3a4acba48e4afc14e416782ce073255ac2ef25fd2ac62c989192396248c0ea8a95856a50ca4d6c3d70f49267e1d6856b1056246c0e29341111d26761dc81630df20c924ccc23b22f9260e2c591a89273165c1f287bc926f10442bc9456924b164c8e5892303a60cec3d249158de613c247bc38506f20a7a46ec59d07d61f040c59417087d22be0528035133d22b693987a4913b0f8486748998b3a0fac3de48938a72150c421c6f327fd1ffe94185a68fcb062c1f183548f5f1bb43cc467987160dec10b829e8bd70b3416880af267d17761da9257064516f61d086ca8aa715ac0e344f58e5e1dd2244c04924ea5022243c6890f39115e2c887bd0f720f0c34a84a503a9112e396935a887f0fac9e9442388f612242aa441d8bf249b218dc11b26690af60ed83e902250ade01985e712490946272830b029d093e22b85ea846f012445641f7837206ec27a41298cc21894353411d8bf24d0a077c30b0429039e00b84348113224c11a40858d4e1cbc961404d866e08da004c6eb0f35000e004800301120214077804d26ee3c1a026c08900060474786804d1dde021400481b90a92153c0dd81b70836126421e932f1dfe0804022802b00e23bdc28884fb18463294120823d01ce1f92077c0890006047404280090aa6000c0448f11009a3bbc0428009036a06ec0948cd71dfe0ac49c7884f091a218c43280ee82530114042411d800602240048085008a04a2073c2a9056a0ac478d89371dfd01360018089010a00240738017009a047415b404d80060224073806f1e0e01ac77b806d1dfe186402680091e1a10f487a893911ae3c6c44e8f23221e188c85082a911ee3caa073c003011202140db92e10006022408d8084811310fc15e80090112024c24692e48113023c0738093070e019c1c88063059607dc0448009133a093c0468a82849f0b6422385bc83ef023453e408981ce024c03485490a9e0194288838700ce0e4403182cb001226b4a46808904ba29f2044c09300d2018c1c3806707220b2ca468089155e2ad4558841d04a105e606e868a82e7018448a408987220dfc54a8a7d04ba) (ReplayFast.packedGroup 6 0x90c133555787be0fe23f6c7ed22a5555611d885511394ade0389228991b04f41cb4c83990631d41b08c8c869b086495b413d869a04f2aa9c931045617f43cc54c78032531aaa8c019002e043aaa7d0a3037d3dbe7b78554aa9b0bec1cb554b8d0a1ba43cc55499fd606faa82c2612a0a097aaa3c599287904f609e9542aa8b087404b825eaa871afc17d554185c60d161e78344aa7f0c1412942c5830a0b12a9ec6f325754bc60bb92f08e830eec3a041678aea0eec06f8166a9670f84a59553b85c6483aa9cc3b3001154de1d0879086830aac1a052af8c524aba9cbc5cb0bfa4e5aa9ac02125c154ce12d8778a29b0f8411d83d70b2626648a68356890f0ef424355319c0a3ccc767488b85c60f14a4d888b068554be10c9512aa5b0ef436e879aaa570ef41cb54a3a91220da8edd4a323b5547e2b8951f091d54a62fe868aa41f0e94907949eaa4f455c34487ab0e7e3d449435525816a11b2a91c02500420442a90c72f2675547e20084c2aa3b0ec41fc551b8cda0a82a8cc6bb0dfd545e34382a0aa2b1d0c99d551381c60a72a88c3df0f960fe2a87d1fb1111543636084d705f5537e1de868928ee455aa58d4770f31392e1ed83b12961378e38786d69b57378c6d58dd11b35378e6f18dd129bd378e72583631bc5542e17b8356aa1308ec1f092bca2bb0f2c8ae44d989b21b0aa83d4f30f4d5416050864caa070bec35f8776aa031e1c17c8396a9ff175c2ed86a68037009400d80e8a9fb472c491911aa9f7162c2c78ea683030e6ca72417d8302002c0be54f98dd6455aa61d1db111e0514a6154f7a93e47f45ee54f3875a53caa7ac219012e09a2a79c927125e3d26a448f48a9e307fc1008260a9df1cdc3bc40098ae6002296ed2dd1dbd53b63e883f8a41f053490754eb8432038c15052dda5ba3622a74c03b01d1539e48c8829074a476c181888ea9cb0f2ca71c36707e95386443892327d937461b083651ba1537e1b38e06a9a7472c49190a9286603cca6954dd850e21eaa6dd4cf089553662688750a99f15dca6754d78b1a3b42a6ac6eb0ee9534e34a82d4a9a31adc3a454cf8d061ba43cb529187ca4a424a2c5770f3a1e6c33e8683128953361ec83f8862305343678310a997187c2ef54c98dd61e5a95cc7c32571531e00b8110a6e30f8c9b8419b84762274167838b033553163258266a983530444e54c38d8a4742817c1d102de510c4cc87ab205d53061c58998a9130eb4a4442c585ea2662059c2c5016550c6414882d10f621b4a1852f187a21c74978898291bb1cc446e54bf848e0b2aa5ec349059552ee8ff822aa9730bd41cb54b78bee08aaa5ac6df251952ce8e5892321d20e2c88d54b184e647ec4938837223552be39b81930fe23bac28a54ad8bee0a82a55c7090ef152a63628774a94f1bbc36f8f54a94b00f40d554a38616223aa50c6ef0ef5527e1d28565029a0712a4ec88929370f141fa51fb875a15ac415891b23f5446e1eb911a9e670f3c7995499923222428fdc55323f61e42a4bcb33105152562b592592809523e30e8750a91b20ac0e2548b809644faa44c82b1236476c9fec309111d0d160bb858d068a4ff40e954858be61bfaa41c3db07f1483e9078310a8f31bbc2ef547785460a7c02189308db7010c02083208daf4e2c44345b38db616cc36b4f558d463d529d1c3b927461e7aa3ac325008e0c8a492c3d1124a20a2a2bc59307ae074aa2ac3b90df215cc3cf544d87ae2492854c3d72151512e9f2803d064150ee87488869f43188c7d0802aa86b1264882542d89361e9aa11c27901a64eaa327c64f283b17dc2f98326a82f1a5407982cea81717642e9874ca80717e434653ff8c561d328aed15d0f4d066e3d5819aa7f3080c10082cca7df16643e05319a8660f5c2c99318a7d30b44166806d25c14f9619093b304511c9634a87a285871e24392419b85860d5a0cac19b032a00aa9f1c69d00e20b2a9f0c2ef24350cf61e88593135a0cf40e94f8d8f0e3e329e9c04100860c9a34ec2d10596189c9bc427d87721bb434e40b3816609f29e6c6ed0f862ee20b2c579076e059232bc6b70cae1bf29e2c1ff040a0c8a95ac3e325692836506802aa75f1bcc2ba93aea1d3164c1eb91cb124643a29dac3e528594ece190860106493cde1778f36a75f05a48e853a3864617f47e0539784c209a40339228a717248c4d6523582be48d29c2c59b03bd4e0e3988358a6ef476444753718b3606740ef53678c521d229b0c62b0e914d7e17786b2a6b7085ca24531d8c364c729abd1e707e94d56031806705954d260c79422a68b0e2c18b829ea6870ed411192b6a5a70ed411192d2a683189c354533f876a1bdc3428798a29b1c240b7914ca66f0eb48ed533589aa1ca43708fc4a6631dbc3ea532f834e1452856c3b52159452e1eb8593229650ca95ec3d7257943de1d690f6a6430bbc1aa4f6b80ca3daa87fc3ad0ad643fa3d6c74d0f5a4d4298ec61d0f814c6e0f281128c9f193c954861d0f754c5e30e8748a3a70eb48ed883323a5136e26d8554a62b16341eb898302ee452a97fc3d527d94b7634f8eaca5b70c541cb52d9828a06aa867c3ad219d4b4e01d829ca57b09cc165920501e61a5495e90a8a59b0b4416586272593019c9bc52c784d2098403392f8a57b4724a19524b87d2492a95cc73111314ade06f829ca56b))) (q (ReplayFast.packedGroup 6 0x4462210d19722d256048954137930a261c1b0897e809f448c8a740318bea187409b843b0ca204dc21d876b0eda462c2fa804f0092012c01f91112282431c0778443109245dc9959151006244a2027c43b082e105421090c70892110c8c091772752457c8a8936321c644148949167005e013c6064421a246097412d91772282459c21e80610c32460416c92e908f2461c871821310821ab411a8c5105524414090951f03ce044a09bc76d026e431c21095fa88fb0cb4356930888431db409b90c7224645dc2fa876b2316117c911861d0ea6194412d91670c32447a09bc76d228e44a4028813721c600bc03e876d228e44a423e917709f601443b5918b0bea1d4c3fd8801254248e496890d9084214bc8b386112446462422d864b230243bca1a41378eda451c894847d22ee13ec02892e9230204dc88284992486108209bc76d228e44a423e91770ed6462c2fa875309d2488cafe8137117113a63b69147225211f48bb84fb0c3a192c274916700da4de439b8cb689d3490c968447d8eda01e48a3912926b24d2c23780510bea11f48c093a912d6457c8719187220a00bc052807d0ffa202414780c688fb1db430e876b0bea451c228807926b24d2c25495ff082e40ec81f84e908fa580493a44e98bea11443b6876b00f2451c9ac84170c3a4d2caff84e90ae240ec81f92d5084658062838430a5ab17d430e848f258648f4233872925a957fe03c9359082e15c49e4d1d10861488e26e84e5082e012488851478eda488c8a39176a4471db402a93c92446459a9e4c76b0eda462c2fa92210c9609648a085ed00664ee48718045257e10548c3828b1602037468952238eda4f243fd86ad25424b4427986190eda31449848c4b244644129e4c0552792068c88855fd89f614ba968c61925a157ee0d39128abf31b642dc8940a8df1614a37941eabef2c042588b0cabeb0f44adfc5852b7d57ce12991a5060e4602af8cb6d0e6e4e7aaf7c3af2b760fe2af6c56d23a14f0e2fd868b0f124f0aaf5d33726d6074aaf4c2ef2575579e37695c0a9b71f0ca6488990cfa536aa9cc7d12a7157961f487baabc7157c52e52ad8cfa4ab2af0c6830dea1e7a9f6c3d727d9577e1cd94e2abbb0e940e255db806633aa684c39f1a11552e1de954aa9f71614a7d53018ed24c02849c15521253cfe13d8f3ea3af0f548eb4ab5876e2ad2077c03901dd136617c84d887230e44001866d06fe0a8a2f5d3f90bd532060b78c80a4fb018493e4d4187a235029abc39f26ad54060dc950095630f1c55855d98646575e9c38320abab0eac3c755d38752071a408c193102157463a887769a130ea46844ebd9d7a39f428d8e769d7b147c2918ebca6af4d5c0e344bb82a612ea61dc5850b0e160461d55cf8b0a161c53c51fda3fa2302ae6c82b0aa602e41da82a30716267a8e3c99f0aa60e2c8e352a587924a92ae5cd411ac24c546ac55c9918e169a913d2270b4d571e31685de9ee713c437d8045082932c62468f72992b32c464a851b192d32c6291851f196130c66188412886f172c21b55c58a9614f427855c387520712ae0c3b90f3d51bea37892cab7f22b42d355bd8b0a507aaddc38306f20c8aadcc053237156de179928cab5307fcad455b58af61e7aad9c3cb1ae156c62ae855b19412e562ae855f172956be98a8b3e9a130eb46844f57876e3d5a92bc0e90446495c36d4a0189a62802ac7c2f32b1d3cde0db8f3695bf0ea456f55ad85365122ad5c39f038d56a6101829ea7a74f4c97e4fdf8cda000a25dc4d7097505ee7ef817aab4f156c2ac8b0aab4b0a2c12955a383264c82ad0c5f30bee0c8aacfc55d0ab238f2721c70f0e3a390a977d2ef068d56765548abd05ae2bda9a2c3d907b645627bfc55f0ab615645cb4c3180963dfa616cc310a4214946164c319862146c61c4ed9876a4d12765c2f103413afe76585210a4a3afa765ced90a363b2aacdc3b928ba1e7a26dc2f1071e0bcc26d4b5b83fe2d6a3fcc5870ff20742accc415003a177aacbce170a4e390a06cc0d90055565617783e506a928061788a0089770bc425d5593a4420b3aac8c6fb06452e762ae855f0ab62e72ac7c6e7251956362ae855b16213df61da8f7c974b15742af85591749562e7138d0715fe2e2a7e9c0411fa556262fd84109ee717ec7b9558787420fd2ac2c39f073a0e845b3558380d200f40515227a44e074aac0c33703b955fe01e909aa1ab1e1417790d4aafb07640d54f7f876a01140248f7eaaf70e2c1be8328a76708942f985dc9c6f4ecc72185251c6d47c60c6851080d701ac03693209f7747c47dd8396a8df22142d34b2fa8de2c9c2938afc9647168459785210a4a2c8aabcc5d50b961bf2abbc06b00c606aaabacc470a4a30caab9c5bd074247a2ab8c587079255ae2d3922703a938eeab58e3b0a46386aab7cf0303a955b65e4836517a955ae29385251c293a662ae855b0ab23a62ab4ca890a422a3a9d9c5210a3638ea820c3250d6e4ecc820511b9246472c13983e12235556604d86412ab1559ea4f936b1e655596010801702d951e636f9478a99315cca64551b87960f2461f5431835e0534a18949e991b06dc64681dea41f15cc943879a9a3f0eb4415891b0aa6347c05c951a8d9f1b3c9075563831e091c1ad5561a5c20732aafc5f10bf21dcaaaed42f072d556e0ae81ccaab3) (q (ReplayFast.packedGroup 6 0x5ce805861900c208d4429889b25a20e4c1c482cd210605cc87a8f7b20c6048408981d909f63efa1f9c25d211a095c80587890f0a0aa4159833321050dae3c4878703fe180c2ef425184ba095c12842e985521ac2128d00b20521e241c985510f0e0e542a383890a7e0e3c0ff860308a64abc2ef908d06ae189419c82cd21060acc6a142118f1215441ca85470a7e07fc1088603255e0942108c2e904210d1e305860d20050cce31186a8865f1e1408a42e98f121e1c0ff86030bbe188c128c5ab04a1098e82582d92085094681c875b0c7908461089021209e1d9c9344211842216ac81842118c1649a431b85e3042243d43b3902d05b24092108c7671ffd06ce9e384b727cd0226030808880b30164158808882fb019c01e8257014503be59b86771619039e30d862704c50226306808881970e2ca5e40c98f0a492a042c3b90ade509a03dc889009f20ac48d9267111d003e1b2949a80170ed48ee90a30d550016863876d000a002c007843d009e261c12d9168809f448c22493632189003e8b5825b26c6261a005c005218e10ec01885f50ed61db40058987007e097420b800f2be6469426e8753010a069c896400f800a1db400589870bea431c12e80310ed61d4c21e843b229e465c18385ed001e21043568987007e105c26e8847120a1b642dc8941034e44aa007c21122020a2c87292bf2325002e00290c70ed61db4064800f001641dc7fd844904ba3caa005c76d0ed6001400580c9001e10ec8a8807b006217d430e87530196112412981ff278e491c26e80850612013c88a40cb8016448c3b6876b000a0324007843b22a201ec01885f50c3a1d4c86181ff278e491c26e8085061242f4027c4310e52141c02785de810b0cdc1b48873010a1ab446c40c9a34a112489190d2801f00c43b680050876454403d83370bea1d4c18385ed001e105c26e8369010b21d443989010d5a57e203dd12d0892448c85f404f88ce49d2007c02d03b9002e002843b006217d43b5861d0eda0e043c38789216641ec2ef8449087a07fc10093c51e5e417c7fe901d08b2454418387371fa20cdc4df4005887617d430e876d25d200148af800f00160e241c0878707261e247c480850bbe566485781ff0402120c1528ffd203a0b548528291057e265a005c00f000a457c21d915125d200c43b6800b1f9e3e1c9b19019009e3cac0348092809f00bc062400b88760014005800508761874073400f800a4ba43b6800f26c64382007d2e90eda00c421d800522a2435c7ae876b21da3d7c3a98337001600b402581dd21bd002e00585f50ed6187420b8415090211e493a93c88017141c9614005a5d2431c01885f50ed61db43a9800b00f6097416c800521da439486f90eb21c20c1c2f6828b0422210435688cd034e435a002c5f5087601ec01f841709ba262c23782d9218e09743a9876d0ed600c4005800522e644e48b783070bda03ba002c5f5087601ec01f841709ba262c23782d9218e097425480310eda1d4c0028037009d00162fa843b00f600fc20b84dd131611bc16c90c70ea61db43b58031001612a4064800f232e46cc1488005034e44c2007c4dd0ea60c1c97b884724aa241440e884510162104356800f034e1082007c061001d03262fa843b007e105c26e898b08de0b64863825d095200c43b68753009f013c8b1828f000a069c893407b8ea61db43b585f50062431c00592e901920ba40298347005e4e34064876d25d20d1c3a9876b0bea00c4863800b05d2014c065807b065a1cc498492410462184c15481152329032e01782e900a6438c21d93c712fe414497b407b81921db49748347005e1d4c3b585f50062431c00582e904a2120c23c846f00a6438c30e84dd081a032c03d87fd1002202492692451202495497b897f001e0bf411683910886014c82f8c0d24ea1ecc9008751022a142c154912b066e08c2007c00f046a16c42dc86d8801f0da4199832f0556003a065c4dd0eda1dac87180310ea6032c01780530886464c03d85e906121ff448086d90b7e05f2065c4432225003e2d9836d0efe0e8416b80c7019606cc007856b10f6053c41481c4868f110c8724251a1c610ec20a9247005a25fc97b884926560942174c44322d10946016805300f503263b6876b21c61d4c2fa8031218e002c974861d2192431430c90b91e563cbc254843b0ea6097c5ad88b5278e491c86884dd08de120423c828f000a42fc0d190bd1fca474401a83090a8613447b780c9065a1d4479f8251217655f4884425198a23ea4405884e82fb0a3c476867a81934a54984400580c213ec4668337109a2144404931324aa48e40be817f06d614b4002800f1f5203242af957080174ba421d825b245625fc871800b0092105c20a88df09ba11bc128803325ee2114424880b265633ac01990e50512316a128c3070bda42e486880ef84260a24422884711de241436c85bf0cf5002e274800b217a42e401a80ef03ba211c12890fa801700cc00592f684a30f144238905103a21042f6822f0e12002c7948f2d217a42e41f984e504a20a2436c800f02620ba42df90bf068e200c43782a910ae216a005c8492656211c40e95db222609440058ee6a1c7434c2219196a18f10ec81dc5f527a930368b491e32329261e4c384430892463a4c3d0cb087a43224bfd0c30886453a274c305060e) (ReplayFast.packedGroup 6 0x42aa437c7610ece40d215fc03d0d2a04840b98393071205f484d90031eea0b5415f8aae896f4cf425b48578f120e4c1c487850d4e045431382ca8e2f0acc6be41f9a5421ab41fd81f926124b4438b871d11a633443378ca2841f083c66348518f121e0ca94484fa1ea4252424c1731965211e27c88b3024d21160d48f9e908313e480b481d86ae31fa400d00b0e120e241c7902906ae0ce464247b39cd61a7c74344a1859a0acc631420f8c7e177a090c43b278e083c0908173008e058ca5b424f849e3c2c2249042841f048421d8173041e1952127c443087a3c3a107c173291614fc2a689148243093c1078121067f3c542219046849f083c090844d08823c2a11ac2b51af9083e1c4823500c6019403381210f120e4c3c3838f03fe021c1078f7520063ee412790470bee177c165861d05620d7c82c833f1555093e11a806502423ee40339003010e05cc1c4838f049e0cdc1aa8a7e841f1104107424f82421082107c2350712018c2a3806500ce04840b983930a9a0b2c1b5824f0c3a186c28c8389071e0d7c2a381df041e3ecc7e38f6305621284632420f841e3db47b887b31f09083e1078fff202e404c281833b056a351a107c20f206242ac3d9c5031901093e1c4839305963dec80582b11f7e402c1c4838f135e40a211ac173007a10ec051812b087605cc090853f0a9a522c9e388430caa089c821844120c5089e223843d208d048621d88010f6605cc01e80692b060e4c2a881ff046a093c09080b70056089c25d939c844f05cc1c98381044e08ac2fe82a2846b202c3c48551072a151c29f81ff0c060dac39092af0c4a111c11a480b82e618d41c9838903fe180c1b587210c4a402c8418809859a0acc6354801889a0fce31a81ff0c061c84805817307e62f2a008c8ff1206234c4058011018d1ff619c8c868f6710ec31a8f15088e3c3c0b98bcb0c060e4c1c089430d634df415142119e3a3c041c98389059a084231ac1ff0bee142a108c2b318c105ce10886b108764cf43588635042209640b98f0b089a411a2d5c083265623a42d546b18d6218d4108825903fe180c1b587210c56408482390590eb71d7442e47218f121e1cae346b18c6a08440b98f0b0c5a0daa31ac21104b205cc3c487870a8e153420d86351e2a3c1430586b10ece18f447092a121b23be4301836b259608fc121862b1e3a143c985919f1de11ac6108825902e618d42208f148c6b110c9218635042209641b5862b211a1e243c386032596420c121823f0c0a4c0c985805f09e63dec8cf8fbe8c6b111431a929b0b5518d6108836b0c56111481c875b0c7a238495092e28c271e1c3c2862b06a61d42306c7870f0a18ac3a345bf8f0e1e149b345b9888e3c3a2d9c7fb26564a8447492d10c7a13cc3a9874a865f0aa419744b78f120e4c1c487850c4a179416586b087e70dac312908304fe212a108c1730422099a119c7870f0a1d1c3a484f3065a12da108c23307e6151c1c4838f0a9a07fc2fb850b06d6190430e86430c360d5c108850f07020e243c285b307f216e42df8df31bda1c3485b45bf8f0a0d9470f8e43216d16e63c28df11d1239ec38e90b68b671e0c2d8c7850faa07cc3eb452da88237746d183631c3508461c7838906ae07fc2fb850b0a8e153422190590a1e084225bd35325a108ce25b83f302e63c541b58f0107260e241c7861d0c360d5c79382cd04663c72285c7890f0e532a1f9c17306d60fcc81084e98c3e099a1f9c36b02e63c1420d84b72052187430d903907e6214c44d92e2896f05cca3e448180a6245a23cc5e30c690d1e19c8dee84230e4c1c482cd0f0a400c8278339056635346a3870d1a9d05ce12b8173087608440d383471fc20e3c1c4835507261e1c2a387850a9a14443a88623059a108422090031f72413c19b8b168843110481043f39ffe40c41f99346868f069c108817304ae097421085470a9a14641a3838f07120d5421d8441278e40848018fb920b20ccc19b84fd21f2380c7cc84ef0eed10860d381730876151c2a6872086bb40fc3ae90b686671d6c3b3903885d334d46c682d71c9d08d61c98389059a0e3c1ab9073200e4094836823386722c5a118c2d9213108460d3825d04ae402c8148fbf0422411c30c81a9112a3e7a108c25d04ae402c0b9843b034e084415982b1210617947bd4211a01640a47df843b04221794841861303523e7c87c84f309fa0d748464211a01640a47df8337071e0e241aa843b07260b2c1089083046206a47cf82330c2643e4279835c8467151c2a690910b5a3524289851f1a8d08463c48785042108c68318f7b2106126c6a2417384ba095c11981730d5a40a48058231034e3efa118c7890f0a01744a08337268e181411882e9210508ce0b986ad04ae1e241c48785071e069c1aa84210c1a4e3c11a87870a8e1e142a68fb51ec6018c1198fcd06663ee428880610ea24d1c3118fc6866718a41b542338a8e153438483392652144c1198fb9056639a47e3423580ba25049928235268e40c481c82a90665108612b81a702e64a847d98421068e43648014421834e095c7d98fff071e0e241aa85470a9a0dac31490170a2613f419d80a11bd90fce81080611ffd094680380612085084631286b082e7238412b825d042240a48058251208e4ca412e825711c208441289047211a0fcc0b9862306d5)))) (q (q (ReplayFast.packedGroup 6 0xbf409087830f0a18f4473925524720db429983ef0b421f6c83d4055805e014c1b590250ebe1d9c839861d20c5014e0b9860317960e4c1c0811900a606cc0b993eb06d6048422e845b089e022422d81b30ea601543c187850faa01e20d9c1b3090621420d9c1b300aa05cca458053005e2f2c1c9838103f24f9c24282a283f31b141c087830f0a0e3c37984011982333c66695b10b0a169c463891b133e4a745a981eb192106ce301817317960e4c1c08119916a1ac202ac1732916014c0d986f3198e05cc0908bcb00a64fac02a9247089e116c22e836b011216b403c40898f0a3e548148f0520420ccc3158fff03f2314a040d03f00f31d9c8484055890a120c459405382e62f2c1c9838100a64f9c24287e280a705cca458381071e4aea017c05502e6522c3c2805300f200bc3a5854d0a7e210a017c36b00f218ac39a862910c600ba029c36b00f218ac311862900a6048404087671ffe408487a903081030dac03c8733005e05cc0909399193501e602a80530c620dac0b9948b0242151c2a6925b00f20ccc65c8c9b0852143a03fc3ad23d23e5a03cc4f300f224d40174079805e01e427d84f9034e3f3203cd05909fa069c7dc405580a600bc0b98bcb04fe0dac30181210f121e1c2a387850a9a145c02a92cb0c56143c6598ccb195232dc02c869f0a3a204a02cd04f09f242aa02ac603005e145c029863106d605cc1c9838900aa0b3431787090f061e146658ca918d6016434f8733243e331c3b090a680b31df43c187851966332c6648ca918d632dc2b1858f0d3e0f54264904f1dd21ea424891b080ab151c301802f0a2e15341b586230a1e014c31881731092016402a93eb10de016e3bb8cc680b3151c301802f0a2e1534287805902e60e241c784e309ca0d5c3c18785196e32146658cc9130647e43c640559f3212047d34053805e015422f880b208e0dac30181210f121e1c2a3854d2052014c80592cb0c56420c846850f092e13e4754405590160dac0b9948b02420e241c793c700aa411c810861d0c4241641ab8347200501560b184dd05fa0e041c783250de619548148f9f00a6402c315908d0ebe211a029d32921ea42343119082805f01541b5860302e61e242a883950a8e0e2429f838f03fe00bc7858f050e424abc3128f0106ae3c9c19c8210805f01541b5860302421e243c3802f0c4218b4965862b208e408482790590eba4e94934402f80aa05cc5e5827f06d600bc1f990472006186c0298a7b209d00be02a805906d61814090817300b6127403c8f452042400c0178fe300a646e415990590c46413a03cc63106d618140b98bcb04fe180c09087890aa20e542a3853f03fe4abc312808900f240c44398ffe80f301e43ad901680f3014c8dc8a7b2155016e0b98bcb04fe0dac825900f0c4a014c53d909480ab106c254836b00aa1884425405582420dac02a805b00b218140b9878500f2186c311907f2016127404493231fc501e602c817300f201641b5860302e604843c4878703fe43d484a9083093a187408c90ab005e49f41078c9880b70e4c1c48f011e2a186c1668f1d092e1c5a02ac12100b6015478090f51e390156318841b06d618bc02c817302421e1402a808103f201fc0178119093a213a0fcc7fb08fa16ca08cd0f51ea5020602c817300f3403c809849d19c23cf202dc63100b20dac0b9862300f2016c8079017093a02246b2405b80aa0dac311805900b6048408c808080b718c409081730112127402d91b9205904663fd86ad065e312a044c121005e0b7a03cc36b0c4604847808f2700c246e4782405986d6180c0b981ff00f2046404480591e1502261c983890e42189478088091e3901660b98bcb0cda0e4c1c082a30242180c1b5807906be046478a85e300b202bc30287830f0a106c11a8f0111b20224311863705523c9c47088d703f23be406e9154846b106c1af8079023212a430181210f121e1c9658f1d092e118473540599e2a1e241c9878707123bc402c8f010c5a4b2c7858f1d05a2126411a411982e62f2c336839307020a8c15f811910ad0afe0b98bcb0cda0e4c1c082a3057e046424c8125163504660b9948b00960e3c2a681ff02310afe0b98bcb0cda0e4c1c082a311360afc827489b82e62f2c229958301ba491a15fc66d02e62f2c1c98381054632a415f845302e6522c025838f0a9a07fc24d8f750233018c08c80af25c2494c1538fd302850afe0b98bcb248e0374ac182be86bf05cc5e5866d07260e04151807906d6181402581210a8e0e243c2838f0c6a186c30e862111b2117c4c593c701ba028cabf80652676077c1af88df1136126624c84971f01237e7338e711bd64c5460b48d99e163c747808659092e0acc955928a90c7151c1c48785071e15340d38355108314443a542df9e963cf47ad95b91e8101e603c84a902e62f2c13f836b05be0fcc420884b88c22362420c61b0c3a1884431884b0a8e15342879003092e210475448638a8e1534287904f2156120627c8cb685bf01e42548173179609fc1b58603024207fc31885e311b2118439086250c0a0e4c1c487830f0a0b346658cc90c6e32a463588e50d3e0f548eb8863090224bc16f87f72b0d23660908173193122ce1c983810545226e15f904e90eb40841c4838f0c3a188482c881d200521ce1598fe2890318b431490130902) (q (ReplayFast.packedGroup 6 0x8ce3af93b683bb01340178381071e0774119835306ba0c840178fe907260e0404d841b1e960a741448a96883700bc7f48089257e41fc1458a9686bb06a40ee435383ba00bc7f48353205108ce017902907020e3c1ae95d904650d760178fe9060e0c1484393871f3d0d4e1828844867f0d5c66941dd805e3fa48148381071e09a40ee8323210e0c1c119c02f1fd20224626828b05120d4a0eec1dd005e09a4823833f06ba40a41c983892016207484687690466188c250908283bb3c541c4838f08364cf40ee8356883700bc1348f15273e0774805908d005e09a4117880083bb402c0178fe9006640a43c383890f0a0e3c8a886291f7e0d5419b87490ea61da40ee908686bb08040178fe920521e243c383810f060e3c9c385ff06423e7c2ef86ff0e0a0c14315875309ba211c84643539e964afc83f4227889a16e2109c22704250ade29f854d1311084e3b09068810300bc10980811fd9084e14582891e9d0226017839307020a7495f875a81030a3c79c4059805e0e4c1c0829f0a9a151c2878f1d00b202042218d10810300bc7f8828b212901962ff8720809b00bc7fe903f00ca3cbc0448081042642442f38353056e417c2df91511fa21134028804d203a09a4af842b7805e0adc7fe4353805e3ff41099091011202040328f2f06a64cf415b905e86a7084c85b835d0ee6424481f802f1ffa0194797901d26de2134922929706a50d761099091011202040328f2f005e3ff415b905f06ba09a49cf435d810240fc017901d04ca1ff2109c089010240fc0178ffd00ca3cbc1c0838f042642dc20d90b306461dd41838dbd139e244c221835d2039106e10990b700ca3cbc0178ffd00661e243c385f30836177c285862120be25dc80e441b842642dc0328f2f207e0224040802f1ffa080480e8913060a0d4e9c38faa8427022481f802f1ffa1e243c38381071e187446685f50ed600142ef90b306460c1c4e34081a07e1d4c04088cd0ebe42da044c0651e5e106c848821304020d4c82f8721005e3ff481f8033065a02242ff90b28837084c100835306bb417c2fa872086a7084c10087890f0e10f420d8213005e3ff40328f2f0f0e151c1c48785071e15341a98359056e1d4c9034353805e3ff40328f2f04260d4c1ae82b684270cb40178ffd00ca3cbc1c4838f203a0d5c1aa915120be4c24429932b2bb5019681f83930a8e0e241c7854d0426018c033806900ca3e24165901d20be3f441aa82b1066e239485b85190a06351a466c7870f0a4c5a109c213203a4cf410087890f0e151c3c2854d20be233447688ef0a1e18ac91092070bbe096c2ff877a91df417c46688ed207e184c85b875f09f239eca998c9691db417c81f802f1ffa0e042a3838f0a9a3f4428884fb03523eac19083051b71233610087890f0e110421ed0910c4217d42ef4213a07e069c7e8843d20be2334485884d248a084a21ecfd1207e0cdc1c4838f045e0d543c48787087a16fc31488ed000a17d44ec85de91db08bc017878904c21dec4c29338887b3f44117802f207e151c2a690b70a2613f494782611901084e0178ffd087a110483d909125d20b647af82132149239601787870f0a31846a192c7000a4c5a40ec389071e1c2440e48df85460a7c057923091b30f8413982ef23be41f40dd83910db600ac03594be91af0f7c9f748cb87160df419048b580962f2c11c913e81b3033c06c48b38bfa49b203cc0791cbd22c625884ad1cd5226e2c385a711a21fdc1d1948706ce331a439c15b28290dc61b883f490df475c8e4927e90c71bb4a2448578fee21461cf800e909f1f7445f484b8fba121a22fd1cb124646f422f941e90931cdca2148158b2e1ee2409c39f03f1202e17192ee90130f6495347fb87b6481206dc0db05391f8e0a281c48f1b1f1c935477d8fa21eba3b1d4fd242d1d8601795a48eb70e4c3ad40938236024a3aac7610eaa46b43ac91828eab1d543b1918c8ec3462c8db875d23551d6e017829e8e2f051405c81c28d630ee4a1246ad87520a3c0e34655805e0e4c1c0829e8c6f0ebc1fc46358f86121a317c8a51195180e25685a68bc70fac16945b3805e450a2d4c3e31e2d158e0ae87408a674764a4344978796125a275c3bf0399139e1d7940c89c715dc13e44c98dda12761dc832489330bbc1f29382892f0e6ca7094e4868b0b8c1b18711068912468f381c48903085c193447d81e6074222fc16f0e12145222dc3af2aad10463ed877487e705bc8de436b8e1256f21afc3db2565040647d881502010d1e3b480f083370f940cd432f8b32155216fc587079e489a15fc2ef076a5052128d1fd15fd08d60f787da842307ec0fe885a841f20ac48d933709ca223a0fcc3cb07e906ce2cd91f082e71b140a2904c824f198433282d08243172c2e9868e82331be4af440898ec6077203cc4b1095e3a4202ac4830bf2104427584e70f264f0c2d484bc80a718a499c402f83fe15342a381730242180ca45836b05fa00bc0298055204a01e426e808920c60464316862b208641cc287848082331e242a883950a8e14fc80381190a2e4abc787891320e50466803904304a24ca445890730c4641b2044c053005e40941b581210c6a1874310904320e64ca4803407980a600bc812836b024201e483186350c3a18848218251024e41ca03cc02f00a640940b980552916) (ReplayFast.packedGroup 6 0x1e0c3c283db07f21f5499894030de2020424881eb08f1124601787890f0e0984a78823f0bbd11e60a2878318ba41345a3447185a24fe47f5441d85de23643c3802f0eb610741914465803e005c07444599e06074a226d24724e5111e12b92c88887098c414444184f64ab221ec1e915c110ce2bd8151039910968e6927e884317cc90f441f842a1ef20cbc4d7032e144a1c4c73f0e72177a1c0d1c310250d763448f3a867f09cc19f435384e6489419fc2cb23de22cc14e410182021a8219ac39f0922204a199c82b1236530a185c64b24b50bb68e591bc85d716643dc42d98af650a45dc822706690ade2b785950b5e532437595ed26a201244b542959056246c99b91e10f1d0a463e283b90f350a2e256828981fa55c2131d1cb24fd093e2cb856f0f7a08543df4235852a0a641cb42338c3a1afc2ef42318132023c0154227877a54b4aa5921d0cfe177a10ac623243a198493d42138e6224e20eec06f086506b633086250bbd069635c92630e0904d609a833105da20840bf40b18cb602ac2388495096611944554089924e24b4415883d03aa019699b88af0aa5017e02f850326f5016e3a690d50e8d016633180b108d9015630481ac809b166439787b88023004436c403b80d244f201cc04126090006026933d00aa0134100803b0c6200bc3c485510f0e151c29f854d00b200049d3860b0072016c17e80650c56177c99c85e106164c3447092a121b24c0c7d781a51df901962a68551005e151c29f93a7007208043c487870f061e142878e7b192e39fc3bb85ff2596177c3828ff1047e13746b4852f0d3e3da202dc04d000215342a8802f0a8e14fc9d380390076016402a863107020e3c02d87090a1e39ec6dc95d70eed016e02680010a9a154401785470a7e4e9c01c803b0c160fec02c8055040208bc3c4878707021e0c3c2838f1ff218ac90385df267217842fd8323261a107c7f689c51b7e37046dc88e10b1e144439b816f1006365c77783d119be4bbc33882eb11a500e601784f309f213ec7fc86131f5d000601d804d00b20154100802f0f121e1c1c085470f0a0e3c2a685e700b617fc9c385df0642181431586390a1e238c922800118e637046dc8215048600e46cb871d1f4d000601d85e7009a016402a87870f12080402d85ff0bbe181431c88e72472238495088e3248a1e0c017838f07024e1c190870509ba15342a3862b0a1e1b143c2806501124d7427c8001192e39fc73e841f0a52230c11f855d2baa35a448c892323ad022681083051f3101961a9903880b700ec2f3804d00b20154100822f0c6200bc3c487870702151c3c2838f0a9a0c8c02d85fb0bbe181431586390a1e1ddc4708e7b19363a246de92a10b16090c0ee90d91be213e41e8880a80b700bc1c78381064600ec2f3804d00b20154318805b205a412c84c860b261a0c1c47188e11b7a49149508777042a43640008fc3084a13cc309405b8076179c026805900aa016c0ee830b0c164c3447088e925424cac86c806503463ed2032c3072bb63f240d28f2080b700bc1c7838106460154145875b19bd01663c385470f0a15343a992070665015601d804d00aa1b14017838f07020c8c2268441088e4cf47ee82331e16410c16c904b005e3f74044828b19cd015610080550842019481a4055889a01541008441088e016c02c82130bfe1c841314213846241ba02dc4410402016c39085ff096e429a02dc7890f0e414c82785ff259501663b38441005e181c99e90531fba4e1c7cc847924924a5a02ac2011e4211040328f0a809b00ec318804d005e0e4c1ca8381071e016c1328213044e08d41278059089a3bf479085ff270e01549be83211dea3c6477682a5060a0a44626424f889a3c1211ac44d1e010166017838f07021b14191863104ca0e242268efd060e110402c8f0b22a20d5477c833718e1084e01d8631005e016c1328c9881471fdc030c3612935016e01d8631009a00bc1308c99007e0e241c781a706aa00bc31882610a8e1e0c3c2854d00b6093c030851100d2028c0f8823480c30e3c01f838906aa1e1c29f87850a9a1d442e5806080b718c4199805b0a9a151c289803f011218c4017878907021e0c1c7938728060c8415b939d08420a24040848504250a263c28c4f18be3154626871d06a5093e2a387850a9a1da42df8840846711040eed053060e4082030d3cf082d01667938f0507120e3c19f8f008077077401d804d00c217d43c38789046601642eb865080b31e1c3c4823327ae1db43c1850b0bbe022422180890f0e1e241198059049e4ba40408c5880b318841c98389059a1e1c3c482330f0a35ac43a87b300b108ce5ad835c80c31e0c2d8804c80bb07cc3ea403b83ba013401787870702151c1c48783071e15340d381a9064210f401d81250f6e0d54144851308b20174185876f290901762a685470a2600bc1c78381064201740308fb51ffe40e4486902080c30e241c7835509423ee47d98fcd00c208ca250c4a1202e416430c889489430cec27e8d9880bb3e547c98f8b1f4e0174119443d805e0e043c483930f060a74221843c861700bc1858fd71fea0c247c7430b9f4a0c1c1858f94888717c4346443d8a7e15342a8804d0f061e144c5848f0bea00fc20b85ad266213c220dc62104b64b221aec64127610d4e0178ff9060a3e9a144c76d1199))) (q (ReplayFast.packedGroup 6 0x24844478301060e21ec15582ad023643ca053c54712c607fc4ae89510b5a15ac49f9357014e0d9c4ac41798a8e258c0ff89bd136616b42b58553135220cc0538921112226e206dc9a5040607fc4f880db06f20a744aa812516b6263a09bc5b11325036e33680030406081408380db12a9041e3c1952a81b707fc10180db02f2258c1da89cb0ec228ea011c02313e2269410087fb0b1e1e14a7f4023934a255401181ff0406036c4b1402987d20e5a011c955020e1dac011820304020f8416581ff0b62264c1de802782360a72011c3ef040a07fc3b9802706ca008c2d88991076a0c8c3768992804f18641cf8027013600a42df82b90c7225c2014c5db0ba2080c0ff802901720a8414e83bd0d1500a630c81f10039009e10181ff13260ef42df829d0b922632011c5b1026d007600e80230052009c9ab85b90abe28323b9c5b113091dae0ff820312aa036c3c58179076a272c3b0c5ad0a8e175c2e8820103fe263c51689df014e54122d6c39f0b59036e1dd80da8e231c44a4346d1952a42a20bcc5db0ba2080c0ff829d02f256a22f0c2e325e1172605c85b98ad24d5a2c7c3db0bc10436011802703b6043225bc79d0f3e1dbc3ee4355873e15a40e242b98a8e28c2143c6d10d921722053c2010a52080410280a70e620f941ab40a78ec2258c4e58547073e163ca79828712e6029c1fa9489106e26542d88354814f25cc61d858f0abe0e7c0ff8887111222348e5882b1236221425b81d5237e476c2d3816f01e6051425480a6850f272c4b187610b1e53cc61d877f073e06bc1008203040a07fcade87a70e121dac4438889239620ac48d9489237e154c8ed86b91f2e0c0c05c887b050e0d5c1ad85b922660de40b7829d057246f45e3476ba9e656f4384839f04020fd4a44835b106e05bc8de896c8ec3080410287e48c2b1b1430a475b834614523a3c14529191c86a5181d28e23221c8e589230ca11bfe1b086db87423d343c746d98aba14ce1d083670a66224230cc3c5078e186408389a88d73157494e468da6ee0fd232dc39f0c7119468549417286518e62c3855f07ea4d5c443888d0172472c44281d50b4e03cc318c4a9025918661e483c512cd18560a295ec8c270754079812c820f080410183e7020d182e2c287a689d715ec27546098dae204a2f3cb5b0bce0804101860912aa047c16582cf07d253fa304c9b7134a0b5c4f84607924621ec15787a68c0b07bc49d42b3856a0acc8814107820e0b2a2f3c6050bce026c4aa4605840207fc12f85e783de24ca2f0c203040a0ec4ad48fdf072d16fe34483bd2b5116e61008205266516c604d8b5a86ab0f241008205127a0d8449f8529129a16340e9816f06aa0d6c1f28709135a257a2d6c3611a3e5272053c0a70355163e1e483cb12e5154632587768a8f07c44aa453f82de515a294c1930fe1142e37591d08a071664a9044b792e646f451944a18fba487223cc5870b261644758444586c25502190c73b24c90c5639f82ea85b70d84a9d41f787c209cc16881b507760e5c17a82f7067e034406f802a8273025c10c825e81ff1be444b40ef960212bc58d405f8476466a02ec0ef154500e60f782a907de09fc02f839100720f6c83e8273075e0e3436d85eb07f201741928321042e04e40fb935508f207fc46c930105b60e3c07f87cb196e32143888a8e81ff4c0434a81b50a920e342a781b7075e03fc18a8bc5191632f47998711106e333c4cf87d119a10e3e2a4854f0a1d0c5698085490a9e06dc18a8bbd0e3a143c5e042db80063c8c8449055088a182c48e92c105b50c5634a85490a9e452c0b7851915123e4453f40ff96ae2d045a5914b262a05bc28c8b4c80bf00e41ed907d04e6477418a805f238a3b6411280430bd6032407f80dd01ca455c0f28a7314ba2ce47258b3681ff07bc139803923be0c541ed91dd00be19e48e2804303d60e3a02fc3db075e0fe402e831505360c9c1398f8d0bf200e424880ff00be079446d40ff815e0a6c19385f90f2609cc33080ff2aee3eea248c2d124da0b2a1c7d2e708ca1a721b6c6890fa90c561ed83af04e60a748f282230072477418a912123be1a740818a8c863729bc2568a6c862b0f6c1d782731f1a017c19f805d2aed017e97a806d0ff501761398039075e0f6c02e900d07220e5a02ec03907b641f413983af07f20bf41f780410bd601748e28225042e0c5418f83970a9e15240fb93550636037423c838f27ae10ec95487530eda143c0d1805f206e407c27c8b2c80bf0db478f8f071dee017c791436d86da4e4443c405f8c2a1ad419d805e871f0f6c139805d238a0ebc01c8315072e07dc23c831b01ba207c1c7447980de01d4165438f84e601748e283af07b600e418a839703ee4d54112804108c2058c20b431b87b609cc02e91c5075e00e418a8397037607240f7925680bb00e4336800323be0f6c0e4827300ba172c343831b05960e3c9bc81ef08c90e3e02e85f103523bca18ccb31095a2c6a02ec3db007219b400191dd063209cc1d78f8d008241f42f583f90cc207247db80c92596188c30d835f02364b9c344877700b900e61d78393005e00e43ad829d19620ebc1c7802f01030c842778322807307cc1d7838f005e0c84191878907261e1c3c1878507b60fe4040803905a20b2c96586f10fa902061c783af005e0c8c36283210f12) (q (ReplayFast.packedGroup 6 0x258e206802a92bf25444aec4fd13592566314832a814f0e1c1bf80a692ab0fa4053495183620ffc1fe8537107e074a4a6c3a1290d2526a2b81d3079227e24a2d1cb107a221c49694870ebe507a4a1c3a10efe06c41ff83fd10fe221c48c94870eca4a724a0c3c90b8a16ec4938837111226b40e99393290d24fe0f88956927b051449dc09d035524e641b927e926b166c9a84933875e4b3a01dc6290075077e44b81de923b2c442568b1e922f0f8411d82cd0716453248ad1cb12461b4224ec2ef0939244e1fe83ff10d124361f0943e9217190410b91c50b1e177413b86e10bbd24162ae92592309240e1e583a10aba0fd43af8765236a56f2480c69f1ae10ac61ef83b30aee0ac247fd1570fb523ee1c191f291df0fa490248ed8f922052405c61d0eda193200ec01d1015065600e81948563007415842b3803a0aca20fc01d083d151e00e8546864300741904231803a08c20d6c01d03590e2600e8388842b007410a4227803a089a16cc01d05b1029e00e80a691b3007446c48df803a237a06cc01d01b1014e00e805291cb0074a6d48e3803a566a470c01d2a91234e00e8f6e919b007490748c3803a51e22e8c01d0ba10a9e00e82a6916700744a245db803a176a458c01d1ea922be00e94a6912f00747f54895803a3c4239dc01d0e75224600e927a88970074225488b803a3bea0b0c01d02c121e600e945c90eb0074a094853803a4fd2426c01d245d211e00e93388bcf007494345df803a177a015c02b003b263c00e85e6908b1cbc7b0401d84fe0072420c3870a921efa3f2c9232396164c3f281d2907746d49f6481fa396248ca2b87e5a80e26b2390c3e7020d17b610d8eee869f15dc3cf4349869e0d241cb45318262015c3f0452b80ae0294295448b85ea50da183c075046500ce2f680332bb60c1c9ef441d8e560bdc1ac43698bea52821a9c1b50b32133c24540058eea00143bd41f7877e56d20cac1b928260e42066c3cb0b0a541a044c1e307c2518c13982cb048e0d4c40e80cd07220e5c1d8889d191e0224298819507c2518c139880b113a33220cac3e128c609cc165824706a620740668391072e0e640fb9225083a22740ca8b5106d205bc1ac8731198d0da61e483690fca084c63c872119551f961e48c75194e1c862c8872108b10da61e48587237a116441b948918ed06560d883e128c609cc165824706a620740668391072e0e640fb92250d2a202c44e836916ae2d4c2c9914b286643a40b78927125a24641ac883d0e6e42a45a681950efe0434ad987910a3e1f921b4c3e128c609cc1659225083a091c1a98695113a207c1e4832d229650cc874892d29e620a4443883d12fa26042a99337102642a40528131006a0da402b89fa903f09cc44e8cca8a6309cc44e8bc2811309cc44e853117860f84a3182730596091c1a9881d019a0e441cb839903ee489420e8695101622741e4881f1076210463e897d13022d242c987a7229643a42b5892d105224640e2883d0b7a04c48548057011121061e486cd06ce521c346888729662d5a41dcc7b19a250ec0c0481f87920f84a3182730596091c1a9881d019a0e441cb839903ee489420e880b113a207c63d8cad06ce164422c816f06b21d0c65d852103e2330a40fcc7707921b341b3868d16a11e8ea4582a08a630f84a3182730596091c1a9881d019a0e441cb83b1113a323a0cac1f1169d03361f0946304e60b2c1238353103a504c0dc839707620a5c1cc80d7019a037405c81f7244a107434a880b113a14c45e18195087e0d640ef87090afe33245a88d1f124e1e8c6654531991e14c46508c7b16aa15a40e3882907920f842dc94b306ce33446668185270514c61238b5118ee53dc659815509a60614298481d87c21e1c3c292250f1209cc16591ff25950d4e1f0837b05ea0bdca09835290170f8413982cb048e1e0c1de880b282606e4a5c480b877a1e0c1f082730722497c1a9441d876a1072401c5990e5e1f0c1f487bc9003053419a47fd870613223dbc5990f6d1f9605884f710d11ee61b083348b930e6c2e44235805e08d203cc8b100f1032e1c180ca8f6f064ca8a47b38c923f9a3d6c02f1a3108ce0179144840b0814119450b8ae6142a0cbc59b032d04661dc81188ee715dcaf04393870a0e4a23fc43d16f1084e3e4821280b311fc02c476b8d023d423b0c3a9286118661d694c28c0b1eb43a445db8c563e822ebc1b520891746a9384868b930d8444545bf874a476a160c785058116c6ac48c3089b70e3426d45ad8be24e5a01bc0372771163e2f893b287270e4c4a442b9857207a454645478b3249bc2208388883f16641c487bc8573157c5a842b38b320ecc1ef82b18f8e107c3c642ab8dd64202127c15d09d5080e3e18008840352cc44341ff877e05749408401257e13aa086c55d021a2a420bcc3df0f960b4a086c55d0abe07a45aa40db979649ca053c7c5049d008e1de8689107500764d285db0bae0804101820503fe008c00e83b12b520a74336800301b6029c08386a907ee181409b811b021904de159910b056245c2053c1eb014d036e10182050f0a0f7c1cb40a79476080c0ff83b1053a02e4ad4866d21fe258a00ec023134a080c0ff80db2b520a848e28399077a0eec4f889cb0172258c2a38179078e029c06e801d026e06bc05c820103fe1dfc2a988291066) (ReplayFast.packedGroup 6 0x51427886f913990b562b980ff13810ace3e18a36818b01a40068573006e0acc4f9405587260b5201bc8271481004e2b988270a2e0e7c1d280130f8e03fc4ea40138ae603fc4e1400d8a2e0314009800d073e1b52009c0c507921b52006c0c500d210dc2c381cf0a2e157c0de893f0daa0fbc0fa8037013a0e642d384a9001a01540b7850d237a11848e5876d110e004c51b4055886e145c2af893f037a073c06286d507de00dc0fa809d00aa4b640e24055801a01a406286d5104e20ac4448013146e1cbc5204013886e1d4c292800f089e1d0c4ed400d839e145c0de893f018a1b541f781f500d213cc21b85870abe06bc1ff83fd00aa20a441591cb10fe22240e983f502de004c0064055886e161c28b855f127e06f40e780c50daa0fbc01b81f5013a07140a28055202a116202ac93f0a2e06f40e780c50daa0fbc0fa8037013a40541fd403780aa209c21b8a0b13fe1f0c2928a06801b145402a84f3006e04940958f59001a41c21fdc0c5039e145c0de893f0daa0fbc0fa8069086e161c2af91bd12a220dc8e5882b118a071c2d3800d895202e4279800d034e00fc04e94532812104c2bb848e801b01542768037278e003202ac827086e148c2938a1f0f86287201bc4ed104e282c02a87c31035003600685b507f63c247ed8449006d13b641385c5001a001c2dd83fb0876015422890571e121d7c03e937f0e3d015602a908b0b563c9202ac8270b8a003400385bb0b6a1d7c38f891111762014473807d00aa3c4a009c8270b8a004c00685bb0ebe0cec276871e8dab209c21b8973117a1f1c2274399918e20ac46291cb073118ce04d81aa8733073c21b8517037a24fc1f791bd237e07d416cc16f1279031621b85870a2e157c0d782d91226231c2d383fd07fe14dc41987f7107e01a427980c50daa27cc1cf83c907ea46f4ad591bf02de05140d5809d0c66220c1418399090e2172319c5c5001a18ca42ec079086d1b560f780c48c670bfc09a4399886e2684291899a85b30fec82e8069086e003400385bb0b6a03141cc8633143a148c16c8a068c670fec82e8437001a001c2dd85b50a4e14944ff809d08a23cb4996908e889f209c21b895b14850e661fd905d104e10dc00680070b7616d43a98399143e148c50582d9813a114479682d9211d0e663a983fb20ba13cc41385c5001a16ec169872f23da0fa485a91590e3e406c488910f25ae40f2062c069039e145c0de893f03ea03140bc894a818b209c4b04069886e0e6448384370732261442e87c30daa0fec82e8375129225042c381cf0a2e157c0de893f000e0fbc0fa80691e5a18cc2d3957120f2231422791cb0c722db40e980c5203518ce21b898510ba1f0c1fd905d00d23cb40068007089201f499588e907f641742dd85b50c66423c30f8451086101a604e80688dab1b5421b83990b0e145c2af81af07fe0ff429b883f129e46f40b789810356027404d8c94893b1bb424e494f886e0e644834949886e0e644a485168dab10dc1cc898510ba1f0c4a085170daa25261cf890792fe07bc4c046d5828a10dc2c385170abe06bc1ff83fd038a20a441591cb10fe231c1ba85a703a61b5481e485d904e262421b46d58b760fec82e81a91e5a1124687901b10ba4d8c84743998732250451b4399886e161c41385170abe06bc1ff83fd2a721b5429b883f10660e644fc8a29129246fc28f816f028a282c49d896087331bac2b98517086e157c3e1820329920de41cc81c5028a13c42fd85430f7a1efc330844a8dab250421b8a230a3e209c52086eb09ba1e2c2e2800d000e16d41fd87c30406532482e90b106f60de42fd86d524ee241c0d688050f7601f401d8f2c928310dc3a98985086e145c4a0895f13de0e7c1e4897d0a4e280c4a7809d0c71257e2908436928310dc29089c4904f209c0f7895680230c243568010904f273c4b4896f086e0ffc1fe851728c2249cade855f0f0216141e58889073e0fd43af895f1316209c4a04969886e161428b855f07fe0ff4a3088c70b4e20dc4938969286642a424d89e8939f078c4ab49cb875e57a24adc525143d252e21b894b0a4a256a4e4c5730bce1e5a4e3c6f309cd27160f7894e937f10e4938806f087d26f617b948093731ccc39485de936f0514285496b8a2e06bc1ff83fd12d526ce2b9879b0f2e0dec341867d0e760c8494688b0935f0e7c0bb858d08b1224626a8fc490831e143df884106f222442aa866324391b3e17183630d9d26a6342879e934b063428147578eae1e3a276c82702fd0b66276807c809b1f0c02694290c4a0efc3e1804d1166198416c4433877e13ac21981590055265e0c880e1132b068c27540e181a6038401549938f56085245ec9f50a4a27aa317c6030c5e22f24c8c55b131f24b44428602931b1b3436d498b802600341ff83fd03620f2443f8951110e05fc19d83f4931328a428d8a1e930b26145128525142d2616290851b1439257e1ff83fd036246c41eb895e9303253c28d894a92ff27bc28d89ea92830ffc1fe81b110d225024b6c5a712da1e9a127c78306a6093a0b4c57b099e1be40b484f092fb0d941b389dd023227224bbc7df113125ce3e887c313f125961f592888a2f25940f48956886f24fc517406980d210dc28b4971a86625b624d90a892d74cdc2b58d788c2b246c41593370c2a223a4b3c5952675)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa1a5c0e5077606d403b824106960d44a4590a32a2e177a3f6c741034605440d48159215a0b1c07283bb0fda09cca11802b00ee08f4a45829c8fdb078485687ed0ac6250c2928b3b167a2b3c53a8ab915622f72349c55d0ab22ca2163c2c703c20d7408942c7a15a1d042bc81b50b420b1c037869303c205640a887db005611a4482800126d227769c38774920b01bc94980e50af20eec0da829d005e522c9b4920c8d270b1c03785a10e8242b40728579077606d43ec81e12526158c0ac81510d262cbc015842908d2044c14e802f26d2522c48292010d860e0c16683070eaa2cd2482c21b0bbe1a047a147ed95ee2bd45798ad5120a2b02163c741034642b407983bb036a07842b181a90a2a044c13989df005e522c10d8f430d0226e44ee87ed058e55724eec66d04361c24ae78267040a08d48be83c3128627742ac89190a4a2bcca9b8b3a93bf09cc07283bb053927768e5892303aa1e9453c49db952629f45408a851506043434f84af2b652766376915693ab130c244c489091d24de6c085251b1916c61dd89370b61274e01792da939f02dca29846b137127361ea8d408c8b18fc32285de93431ca43b489a083bf0f9c0ef49c585f6428a4e1d4670ed5270620589b8937f4b7c9d5434d84e60d324cdc59b0212266c44b49a1917a07da361c4d50d85266e26b916c869b0eec1a6498b81a226261188985928e06aa4c0d1cb1246515c4d6816f0e1214549cf865092a309cc8f2897d268625424bfc193025d25f610b808d288d25ce39b896f8326510a229c453035501861cd8060928f06444a3496b8ab6156474b4969834625860e6820b81a2082a4afc3bb036a09cc1f087ef0fba2ee4a14895b8d0a1c0a4abc0b708652546068802a929f3b242918e8692971f745dc494986c21b4c36d4843899e15c44214947830e00aa4a1cb2716562ca4564890515b914de55683d315da03f429b404d8e5e013428a4941853a0a842f8912e8a6f2ab457b8aeb0a6e2bb2439c3bb10e51c963848725059d24fe46593bb064d24f610b91e505421e4c7f749258476542a489d4c929aa19f44454911877a00222e2d54b08950cf622595e4861b0f84ab189108417037c01542098746248ca19860f23961c54a26833d02e20c34104820b0b892446219835901be0bd401549078af6056c37695e72b5a13aa473c7c32a96089ca9688b10e5a579246ac17f002b4c4c00a48bd8d0a19fc2ef46d78dae2142051c8d10736028a454d4b3105122861d09489290d227e8a986bf27fd22061d281c690bb1dd481d877a90831194970483fa402553241cd27f1c5d1f9e0c588dd0e62510a38fc5870fcd17162e2871e904f15742d392151181202641591c68fcf160c611427184e21f9a3f7c78724bd14c61da82a2800f001c298452b800e14aa143c007050d01960038064802b001c00a47e1800e1f823f3c00711011c7e00388a08dab001c46a45c7800e227a2e2c0070fdd170600387e68b771a548ae405b9f1a016a2dad0a3191a548c17d45ab85de267a0cdc23b033603cc81745378d3e12b44544341906e20e442d8871068112962c284ad08c649fc07e869f0949145e256869f2b6513b61d080f31f6211ce443891907ea113e3b286b888934854301443787ae1e040d891cb12460cf443d441385de45321ffc3a12322470c00743fd8ad620a448c86ad1f2d0fee2b483d70b722494ad54399870a43a21bfc0070d9a015c8f5904d123e04c40a487f502fe154c9ee882080d320dc49389ad28ae1c240b78808806f18a44df4007939e001a009c829118a24642a992b10b4d001e003896e801b026c0964007886e161c28b855f035e0ffc1fe8007001a1dfc1d6853710fa20cc48f888f24ce286a003c0070efe00360068a3c800f003421b85870a2e157c0d783ff07fa21f448f8013000e1b144478a3c8027145c0d784370b0e157c1fe83ff0a6e20cc006814512d657740b189d2800f145c21b855f0b0e0ff41ff81af0a6e20fc009800d000e0dbc1cf83a5075a25444fb89d302de139c4f18f33144e133c2cc8011a67606ac01d8510800f145c0d783fd07fe10dc2af858710fa247c00680070cda3e5c0088a0f08023f9450484cf0a3e289a008c517035e0ff41ff84370abe161c43e891f0cda3e5c48988c7001a0042003c517086e157c2c383fd07fe06bc29b8833038e02e4ae28913118e169c254887d123e1374006925d000e3e5c50780118c062852003c517086e157c2c383fd07fe06bc29b8833038e244c46385a7001a11cc507800713ca07bc4a340078a2e06bc1fe83ff086e157c2c3887d123e223c48988c70b4e14dc41981c708e607143fb85c70b8a001c2dd85b50b820f241fa89430021004e00684370b0e209c28b855f035e0ffc1fe8a470efe0eb44b5853710fa244c0a28833123e231c0e3888f0f22169c05c92b10d8a499c33684a914224a7c50f400d80d200342678573002600dc2cc80c50bf60acc3cd86e305aa0bac18a884085ab08540d6850e856716641bc837f0f7e519c20f40c58b32133c2b987830f2e487437a837906fe107ca3287be8027209c52080c5079201a4006801305660e648e5888729c6003c3db82d4873310dc28b82b300d216641e4800d237a05bc99d93510e860e641b3803b0c72255a1ccc4cf0ae6145c21b855f05aa2144444882b038a) (q (ReplayFast.packedGroup 6 0x2714355453784ee0a8a282cf610bca10fa1f6c2bd02261f0435288bd23dd0c660c881870416265200fc57b1286064400f84bb02b616641dd87390e7e264c45e88e304ee19ac2a581ab0a2208c47f0430d8cfe4f440fb42eb819217aa155c6672a49093639c873f117a238c12690a282d3166417581690f7d05460f08599077606d42bc80e50e8242b40ac815103460aac1f4943d0d463cec3de868707110aae8f685990f0a044c1a882ab070a0c343da915b28a62752186c2eb062a1ce43f682a285571ef43df942f2a9d05a61c1904081634d6c43985ff264d01d659c80750162156c58640b180ea02c4578830d0b420aac4a581e10dc605a40b383cb0b0a05741f684eb01a2251c18c85052b7a1e9c384869528a6145421485e7117a3cd2282c585125e26443fb8536863316145878ac5161229b40c0839b06ce22344a2915d110a42a424d85a6861b01d4ad385850b422c3418c807515e2569c0588715161a07843998907077606f445682730a0a064c408852907c20c34316841d01a2254645e82a28e6715ec39989a1044d0c6618c85a68a0b11fc5398505159922b658d8517156d1c5605880752b4e2bc42d08b2f0e2a07841a58729115a257c163c9510a4a0b1c58e4951962a21bc55948ad915a2406571852515b922b62c288ad163a2b3c2828602915b16142929185131e2c52394cb0f0a4a2c2a38ac57b02b6250c0c8808f035514de5638181163914161cd862e88931c3c59a42c790de2ae20e4cae303022afa058c0750162072458385050a462caa0e4c53701620b1c03a81c903c21414ac685e90892196640884dfa67a14a2224c87d0892137c1d08585213e18bc2d384b115fa2f74561462f8796231484e88d08393161429b80b100ea56342d08af515d22b0457583a70962169c463891b10961e3c26786c5277e14dc2c280752b1a2bac0588ae90962169c463891b1096133c163857515ea2b041d3878f0d8a13c43c8866d077651a40e491ef120117a65948523160914de163807501624ebc2d844df95ba148c56b44499616148c57c42bb94d6148c53840b1858e01d4ac683bb016215d40b393af03c2057484081cd2b9e1b1405c80d1128e0aec29b929d0892247c26f8b128a6f5634588862f163d112694e8919124656f438484530a290aeeac68af515822bac57683a708921e3a058c0752b1a02c459f8b1316560784ae782bb15a62f7448f84df910a180c59042bb816201d40f08a792b1a12ec3948b2101fa2af44a88a9281630b1c21d80752b1a09fc0f08537115a0f2c26f80b1162229dc568839b05760fd41b08ae51522064ca218abb10de2c7a15dc585111a22144c540b1ab1a10ec45684df079616142d080b105761044362929d1232247c55891cb12462214a5990a90f4e25ec2d342bb94da29bc22489da8163563421d88ad09be563421d80b110fa0e841e58585139a252484f833b0e2a1c6c35c953707ea45742f488870cb2472c21b90a903f60aec054827092932b6456e8abf15b611245ee487d94e2299c4a48a6489bf1c2439b95bd125e1fdc0588ad100c22b92058c5852b7a24b444285a7125e1fdc493891b07961e041d086b92a6e0fd44ed81b119c602c443e84df15920d8456e49db94e22f7453248ad8b0a5634575884b123e22143018aec8a6f161416380752b1a14dc456915b128614ec29c842702de27345888a77163e2ccc4628602939b276c53948ad82b6425c2c2958d0e1226e4ade8277124e24b448d8885115a2c444c5c603163d22b625d815b07761ae4a9b86c50cda41944c582a28a6f0b1c03a958d036a29a445688950a6d22b603a88ad0e12456c4a1842702de29a45758ad515da12b416f490195d62bb44e68aad095a2402456c58515d62b5457683d1115a180a4edc5a128ae20dc48d86b9137f1b14208484b95de2bd45ee8ac0858f01d41638505165e0b1e1dd884b0aea059c0ae90810bfe07340688947058e4664a8c915b286e082a163c167077615d40ae81cd01a20b1a425c0752b1a0784ae7834b12c2212c4c4c98916762c3c58e8449120926262928aef16521b645644961967a1494595484b83c20d2c4b0842b128614ec29c8b33110e212a4b0c1e112c21c248ad90db128525861a589ad125e1fdc425c84b166a14944818aee92870eec0ad84bb12c1109e29d84268b7b2bdc59f8b3d0b7a2caa482cacf17ba2c9a425cb290a4a2cea3adc66b0bbd1ca657b8b13164212b4ab8450582ce0fb69fd9080869729c42928a74858f12ec4c44265846206aa126c38b1dfd01d62d080e50e820b1c03a9157049a212c36e86e906ba04540ac81510ed60d4421785de849b455c24387410fba1da43ad40758b421f6c07285630e8206a412682c702b205441a8807508562cbc2178579077606d44ee872904ca1fb48f742658a0e141439489c30bbe17d43bd860104ca276a126c0e5058e1d042d081e102b205441a881a3035242b428a80770c560d2c40887290fda093448287db07d924161dd91ee87db18ac39490ad0e8250bc1dd81b507da428c2ef85f5270e1dea126c7410346145431587290fda2044a1780e5077624143ed824c920b09cc11e948b05491fb634386810bbd0936408862b077606d41f6824d2146211c7e5434ba15a1d040d18515058e06a4072815902a20d4403b862b0fda1cf41a54351937e) (ReplayFast.packedGroup 6 0xb40e784f3062e44548968b2f026210ec04c90cb00a205ec03e4317836600442d081f5031a12ec2cd81df02be0f9c94483b51a1a09cc7c687df0fba0c5c298c09903550c5e0c685b10a0a14ec2a587ab0e7e22f433588e2849b02bc00885a12bc606cc4ac824d0e520c5c4568960862f01342d0801103ea06340d9935f1fee416c480424d83ea063425d859b1a1a0ed497d87df0fba513c4b2800b0e721cfc45e94c725ce14c43ca86f7049a3df418b8f0c8a63531cae0853b0a2210ac96f8530801706341da8f61084e14548ad862526ca002c2df95c092b32cbc057c5a1002206cc0fa818d0976166c057827307ce077c944815f25a655f2057c5a1002206cc05795e3161a22b459c40afa66a07d4686878506a21cbc4b2857d1ec202bc45886a31336057c84b41bf8f5606fa4abc4cf0a1e01cc99d40538ae2133c0fa81b70b36270c2678163031a4c3c7f28053126923864b2889901e2548ca6388e0929751c40508fe081bf133c0b1818d261e037c49a49438c3e1452088c965015f531ca91872f1ec2063403a851522b6189408892df26ca02bc29845bf862e4bca1b5c36b0eed114e2bb88e2837f1dac1c441b395e200442d081f5163606fc2df84cf0022250c200894b118e20ac8df8145031a114c0d9494b8b06578c3018b0c8947160c23184ad0945250e0088a5c8b7f16fca3648ff9056527c592487d94be149452d45bf802216840fa85bf06a2004458d8acd14ba2c94a4f88291056248c444806116722b848eb8529156e08ec54645bf802205a225fc8b10a8d0d36a7b8eb4863316643e193b4837f00442d095e3037e2ba45608a5315da12bc2c185a7118e0c64415949f15de246c1d287a315ea16fc1998571097e491c12941c9895e2c0a0dfc0ef00221684983834d037e29ac2938a74837f2b34008834d0b42166c0df83bd031a2cbc2678573126a4cec2d8862912ca4dc4a6887dd0f3506feaf184df0b06169c46388d1037e1fdc26780610b6225949b881c915cd137e58e852715f50d3600895e309be2b3443e87a311fe160c2d388c711a220ac3fb949f00c20d3453848ff95f6148c58a487d89be578c2d0887d0b06169c46388d10fee07d4030882b293e0d34267946915ca2694a44881315cd0d361a68adc90fb29bc58f94f7162a133ca348adb00c2223444289a50b4e16145904873a48e0a8226fd5e3149e292452c85830b4e23443fb806114a20d3639b937109be0d32425d1cd2bbd1ed66138527182d1e8e1de86eb0a164a048ab91168e8315742af8b8c8e67157c2ac8b848e43038c00f464f8a26143c0c893748bd338fc6d9949f171d17966ed8ecd293e2eda2f1c3bd0a7613543cd895b243916c60c6859b261e2564288453da63a0fb632685f704bd0f96139872086a31f0c2f1434d83b2145218ccaf30a4e2ba2186c04325cd0aee2d382a5918e23443fb88a083ef20dc8e588871141072e07194eb0f4506fe415891b10960d345308b29293e2b420b4cacd164a2974a7b8b3682a30de489d413b8e5e1da447f411d877a1ba44d440758e5e141200fc35101aa00aa008c3bb00ea166400f84cf0aea059c0ae81cd01a2251c00840df807606aa026cb1b095a2c3200fc075003e4d7c1f291ed0e861664948804d077606d42d087df061a037c35582730fde177c45e85ed28ee07da06fc1930c4a1452058c5870b0629ba00fc0df00ea02c409d801f02a102c62d0807501be42b4260804d0fbe04ec058811d1286005c215808f08c217d420c411d82d21cfc25d81e10b320eec0da853b0a7a1444215820b037e09cca1e80c9044a0a9408e9448837f082c1dd8113037e1efc1c280b7268600aa0dfc1bf26ca14da0b4d15b084e250a058c4bb02b60eec0c8820b034e05a40e5850d0f6a1184058864e8397166415d87bc81bf013403a813b01be0c340a887390e7e22f442381f682a30c642bd81e10b320eec8ad851328a6135426b820b03960fb44ab40df809a01d40f085a10d261f7c06f81510b0e2622244d1bb0b4d00a63c28273005110ce1e495de869b2414962929c82b30eec015820b02b1072e1dd820b25be05660ac81cc8277013459740df94d221f453b404d80ea013440881930a5204ec12382411dd5013603a872f0b42037c02684c30982456c3a081a30275037e397859907764cd40ad84bb215a425c06f81911286082c29d850f0b6210a42ef82770395037e0ad872f0a2a412409d404d80ea1cbc026915b0276061c105831903c216643c283bb036a068c3a081cd0a76143c21480df04e60fa493786a3072e18b434593f7054a1ddc1a6864b04550d361398019021e0d3434e40df81be1f0415dc38503974f9c14e40df8bca4d9489d404d80ea1cbc2cc8785036a01342bc80e50e82068ca298488809b01d41dd80df039601340c8818712d1013603a81e1037a013415d85e883971cbc0f085990a7614f40e584270a1e06440c3894726ea4b7c4118113016d037e39785990776006400b815901be10cc0e6853b0a1e10d491e85d50b961c143bb42bbabee1a4c15d85870b4e231c468891b0fee212c4a6847f06c22b3238ad0a3071118b62e585cf0b9a0bec94c42bd8b0e55aa09dc1e10e5e16643c283bb036a109c28994531286135426b820b039a056401592df016e0af408987c1072e0b24294813a8a0b141428a45e588aa))) (q (ReplayFast.packedGroup 6 0x143c2888389032207042d645d78bae26422d6c13d0e2903a600b94c51035005e4f5800b0b4227c400b84150b5a086c07482a093e3076c4f7d24704d127ae923825e93d3188445e49db93b608d24f2d551108200e43f849e3834e06a40469437003d26864d0851493bf09dc808498587b21fba3c3c50d03551c8613992ed05f6144c2a783968c5b06fc46b4021a5ea0d7c313803904e60ec401087d523fe0db4900915729be484414f8703113a54bc11e80d5088e05844c2402186be4bd41ed83b10042091c35982f705ea1c8419f402187620f6c97a835f0c5a189c13980210fda135434e939f03222772316c2732a5e277a010d2f506be189c3c3803907b609cc1d89211053e038c06a894713be1a749cf822b004227742a7862c93bf09cc901823d1162540400f49dd8b321eac28c49dba1fa0bea4d4c24913510c3613983b106192756164835a93a719b430b432f8f0a0cba2f8c5f1295927361c5814325bd26469b28990938b166494849c388c217d495449a98e8a0d6a4d0c4d50e91256e3ea868929d6256a4cdc8cb23c926569a693870f3d264629b86aa8c3b039c3ea91570d1253ac029861d0e8a037c2f344e981c603544a381ab02c2264421584e893234d4428a80770b3218aca6888e0931f15cc45e879f0cd6179a4c5c573099e13c43c9881b08c2190c2f394d104ee4e84335481ba2b2206c1334699899e04f440d850e802f005c10c869904d2188412f44218326025c21040e78b324a443a180e71313014c30e40e7843253ac073936492f706440c3895f0432007a4b4c38b04ee0d6439e85de92bf09a412f8643245118761ad861d06b1256e3ea86af22ad24fe10d82688c3b0bd4120801e8bbb085c49f424d8b320fdc1d8826904ce3bcc10d88fd037e09141c7824c89d3456427440e983d6119400083f70d3217542ee895b0c3a186c310838f11ae04e412f940f0faa03a41498107004a0bea4adc1eb07ee0ec4a7a82691de64b940748293004a55322eed33d09d1122e21580768843023424541b9a9d603544a381ab0372559410b8ef3281e17748ac84210a29256699e8fe106b506e6071801f0702097c0178293037123868ab87d48d3348a40b644e989d205b2245c1a90916007a1f6c1eb29d105b61f6826680830ec40f581930356010434c92eb004a085c0b644d789ae4b7c132430da4220c3414f424d849a14622fcc5f90a091e1e3c387ed0ca90d263bc83490ef501b62a7824c80c701b40318266915b086413047f184e60ec49ec92108f1318041ed82730762192c90180a104d2099c01782c9047e01b43b5920b0bbe26e41cb86bb0eed18061ed803904e605e41d892f506be189c119920123fe1a9c248833f0f120a7c07180d50456251c11e80a10b6706ac0dc801e84670d7c97a862707b600e413987d102f20ec42df8465240247fc35384910f12185c14f8043046616cc44e86008f2b310c7cb8b448e53079400545458b0a161c62244ef8a8a4d42241c64b014209a410d82671de653d43e88179076204542419159268a1cdc0c98551083a06ac27787048907118426084850ed6120c4dc82a30a2a456c0c392de8d87153c132404f809e20da354c03902f2196417d93f724021ddc91587fa8d17061c0d5412784e622741af83db007200043e883b10b7e1804323922b024e3bba300d4f525ca03a41cb802527ee540a2dfc3db04e60ec49088317024f049c345454d85420a743f6838b0d8506e60dc923a8a0b45841504457842e3fbc8f244038dde10521c0d15925f214521a5d20d1f96192c96383498c0226e218bc2a30bfa0a72163d34f0d521fb429b419f848e067c3f8410f84e6043c9708019053a0a8c9e585fd0d161984a1f42658a9a54341cb424d89aa543485185de844726e4aa190a28333066496f834883b745643b68621256e14520d9c3a7074a2e320bdc5231d15054623180fd08ad002e0058af08277393c2928e38815f0eb4057411181fa0af207fc59b031a077a057c04f124d023e2b980fe80d7166433f868501920e249374053833e066400f405194b2293493f8a48805b2cf42938b0680230d2c1638960801700442d081f5001606cc13983b5031a12ec2cd81df0446544c016400b805a002c08885a1002206cc02981f5031a166c68681150ed604ec597824d0a22135402887450fda1d1408a876b0976023c0ed806b02f5014638495e30e922584057890128de0d942548a8f01420142047c18d26e205449b0808f00ed09362d08011036600b4029800b022204543b5813b0fba2cbc24387091a1a07d4314842b02f61a1c3f6921f05e61cf4057890106ca3354547417b89760ed40a881db298e4bcc96f82251f1a177a0a8d289003e038c0a8413b827626e437885f50ef504462d080110366014c0fa818d03661684987851509aa044408a876b165e10a420185de82234c3c26a818d0a2a27643ed87750ef21bc430f85df01bf04543b5400b8b4200440d9802d03ea014c06f83eb12ca063425d8d0d076a002c39c873f0fda2cbc08888e104ee0a8c14f80d513a60992088c7df0f561dac229400b87d61e140c685051132002c3ef40df822207d2016c02d002216840d980df03e902be43e8961070256f203ecb13095a2c82028c6290c3a1182016c0af0b421304126804d0b4200440fa81b3031a12ec2cd81df02be) (q (ReplayFast.packedGroup 6 0x4fa406a819124021524390406d83d600e40f287d100da55440b484cf01ca06ec2a4920b128e01bc28840e583ca01b4930955103d600e41ed827307620354343822301ca4fa414e87f1046a1e2435440e5a40204a417d874f0a1d03561ed82730762484432a883f27d101b60f5803907b609cc1d892f506be18048ff92010c4e00043f6833f03960a7c06a822b088e251c11e85b28037019c0058011007207941ed8273076216840f584c1009a01b43ea801b061a55449308841166a1e4c1c8829d020e0bec90087fb119e45e200dc3db07624bd41af91ff240249b419f8617003501b601c81e507b609cc1d887d100da0c34930884107220c5c4ed829c80db1f441ed82730b7e180423281270d39019e00587c702f200440f283db04e6168403380212aa201b40dd854f0722482c4a393e900de2772036c00b03ca49840f58599002200e41ed82730762099401495430a264fdc0d18fe502d1019e00580110762019c071802880cf002c00880390f8e07ac0f280b102f20134af185a7118e246c03680670b32039407992610ff2550c84240e58016004401c87c703d616840f280b102f20134af185a7118e246c03680670982166497a87ab267605bc34c82df22fe2b8a033c04d2bc6002c00883db04e60ec42d0857d00ce0f3c15e80f325ea16fc93c80e513a6000a072c265065d006e1ed82730762484432a801b2a99038e00189d30721037e46380179236005a036ca7514ca50e453b40678d2625245724053957203f458e4041957249fc58e401180222a3200bd3bd10110046005931b00160ec400894cd0082014c0f2951d070a0f7c00b84872a5e019c10b84012bde12ec32b915b003d019e243800b03d610040b440538082002c1d88011299a05e41a583f907ba037c00b404180160ec400885a107f20f7c07784c3022a2adc88382b52345005e5398ab716722c6c2528b0c8023002c98d801700a6108400b804100a64dc400583d90b42039c033861d0021019e1ec864b0e6e09a410c898880a7010405080170082002c2d0805300ce04543b5848306da1f54200806d042e114c122895e80db455ca2d915924525344951406787ee45641d885991ef223f412682450c9209640cc862c80a7005c020800b0b420ec41fb94c504be099c017821b042e190c03680530faa455ca68845112f61452029c3f7076216643e381bf11ae26449b285d709d206e2020c01700161684020805308420ec41ec824300ce038c39b861d12b5038e4c480e3043209a498f854c80cf0f6407340538082019c02080170b42014c07281db0c424c7c47040e580a6010400b800b0b4209a4779821b0432039407480ef09862c6c5708ab716722cd4566869f06c645ea074c7d522ae0ec43139341058e13a49e840e5a2b204543b589b92546007c01289470701014e00583f70082456400b85a102f216643e38f7911fa0934122864d0b1e17c427480e502d101464408ad08083005c020842104be099c10d82191016014c1ad4041802e002c1d885a1008203a40e0805104ba19041b6816c80a3002c00b804101d203bc13088ad042e07940f581a913c6573caf1950d0b4e2c042938523118a231c59291cb123615c427880510d8a223c59b87d11669070607481c1223a4c7c8ab87d50eda4cba0e0c0e9022a1dac13088ad0436177c04681a713c610d435f851481d30fdc1d8859901d2172c98e873f04c222b446b82170c4a0e3c04684d7038103a60bc83b101d20984326868702db53ac14f838b13c503a62cc83f70762086c10b81bf00da193c46b404180160fdc2d084c3002e097c133821b042e202c02080e90baa190430f836d0faa455c38184cf09d243c428740e9802e002c0f581e52b9e03bcaf185a7118a472c02888c7123620ac58081150ed6099c12f821b1016085c10c816d263e177c3e884d9003e148c0c88b250356109c30c81452bba2b42020c59904ce05e429e40178e52044c02080a10082002c1d880170b421314afb80e90486095c12d8199138a0a6c3ea8b3504ea1e4c8bc427587620a7c150827507d90a6e32c801681d32c0400b80e90e6e0dba149c73d2a15010600583b1002e0f642d08293048610ac02082690c92192c0cc89c50faa064c4b4829f0cda22f400187ee8333277c35540418482090c1d883d9005e086c10c9493033225a44c283970bbe0bd4015846b016e0a6c33580410f6e0452215c0170526090c58089ef08561964326442b8c8e0dbe2938b348527002c1d8801707b2168412f826704360dbca628643091604543ea842b0a6e0a4c14d81930c2e26142ef804109de19aa29bc5ad0e7a177c45e85368857099c321825f0432086c1d883d90856524c38a82930536261402081eb0fd2263a38ac5ad0a1a1cf44b489508b5b542c42a895089171d0c074436f901603a60c9835a802f1ca4089801680cf019c0d38380802f005c050801700160ec458081a70352025c0468523164a133c4e68071a48e2b2c14f4017802e03a48ac804d0b42130439480b100160ec4230862104b248a403881eb2bc6119428a81ab0b4e250449e8709028a231446387c7239620ac02881c52bba0dbcadf8ad281d3005c00582670c86097c10b8219043653142d084c107620fdc03680e927ce070408a87d5131615cc0d1823702aa122c28a879f2a86524c11a41c18b32) (ReplayFast.packedGroup 6 0x32fc41b80ca86e33ab476e856924fe472c4438837123654dc450866d2b9a373a1aac16f25b10cfe39883e904e610741ac88b106f60bd41c042d58e620fa41e4839f07ea16e40cf8887017205bc8e5841d06b207541bd80f3067e5062149cd3304a23b72035c06b1c91075e0b780f30a261eaca0c406b8c4e3b7c0f18371187a3ab403587c3122209347608dcf293e20a48e5927f1b12024ca228e052ace3b3a035c1e3187a3ab42c887831db6075c1f480930236381413983c9077a0e7c3c183f50b72067c2f88889017205bc767882b23de0c5c2cc806b0cfe373c1c4949f26763b020ebcedb187a3ab41de85691b1249fc07e8837239620ac44385d506aa02e40a2841f197e185c6e78367293e12ac7608e050ae60b8c0eb921d0f363b3c33f86850dc6179c2cc829305a912ae1de949f1d8215cc65f921d0f36026c33f86850dc60c84965897504cd107e1de839f0ac20d9c65f85dd1b9d09363e187af0dda19fc1268774862b0fa44738539287a1ef4351824c85ab0b5418a411b84e636ac819907d00c725f4031409384e60fa41de801d0236041404991ef062e1fbc45e88b1049223ba1b8c1e3095634cc61e8ead15fe20a48e5927f1b120dc476d944503b654c21b8caff1052472c93f8d8907d216441e481d302de0754079882f114a030c3248e051e663b3caa38cbf0d46107c2108ec10d9e0dc46e787b31d011926a608cbe8c5b22c4a1e44ab83c61f0c6998c3d1d5a3b6c0618aff09560f242c885b910520fa41b291cb197e066c702462783d22eaa0edd3b50e621c042a185390d4a1a8c0ed85df0dd2557c3cb461d86ce55ba30cc4ab1a65185e10b899a8c070d9456f4601a3ce4a922ffcd491b1617c45f145f9877a17722f8c36504c91586a4383f5078e2f8a0fec1fb03fa21ea255cd8905ae3922253c6cd074e20ea23bc4ff094d0dc62b08463095611da1a1d50f12990a562c983c90e1e0d94671941f01e624a449782cf10e21fdc1178371068503e61d6829481eb0eb48e986cb029624648e58923215203d407c4173842e479422b8173119510c648a882881f34bfc07c41dd83ba10c22f6c8a915fd0a1e1d082a906c201843888887045e472c21b85c9215202a438d87eb050d178e6f181808bbb24f438b85dc8baf0d8413245d58ad256aa07cd457215226b409880f90e1e23522e3c70f0dad07760ee8625267a0b3a2e2c13100c916fe3668367036516ce3e494448b5b1cbc476458f82de259a2bec55d2a6d15366a991d71c41152613c802a8a7b33ec57f8b80820f041c5c14537a6d6562a28bc2d717a513be336847489d312b475444d995fe336a110c2211161135e2568b9e81ab12b406a44c58f965332245c27907ed120e1c5837d064911f642c85c688e32a6457f8a5288cb08ec392955488bf085c22b8717064d11662c085831d5511461fe83a1213e10dc1428f96872b22541ca8168886b0e841e5890308e62224491891b0eae56f2093c127001d10ae3e886b086ff47ac48c91cb28ae0dfc85444218bf603121fcc39d07362a5a0cec19d10910d5e2c185851c6905260a481470a5509ee11d889d059e09ec42a87450d4d032e11d944306ae05bc23e80ca87ef0f8496743ed895a30921efc10307bb0414015409f8476027ca6242eb87d21664a1e86a3083e1ef439c86a50f0609cc1de806b117a17b4a58406b877a0fa4139907d00d6150400183910cda035c8e2879f0bd6089437288b080d70fa4139806b0472471406b822505d503960728b8e80270eb42ad801287b3231c12b8eb6871f53f4a4c438190ea0c5a1b6c4b1095a39ba1b1cb9d2a723dfa1afc69f095e35c21a9cb3711822a8a1a5c5832432095a199c5830b0a30aa197c21710ea493c2fc8456861b11fc57f8cf2860f2dfc57f8cf885ef297457f8aa2858f298c0618aa8856f160c12b429ba4fe3ada024c04913290a4e26785e284eb156c28b4265879e26ba12dc78506a5095e2ad8602849b1f0c2e2424587c22492121c3b5283508d60c3899684670f6449942238f9e0ada10dc00b1659076e39589bc838309cc44e41bf99ae0c1a02fc3e100bd06962ff81a483730eb419941b3873e1a320cfc3c908b106662c2845e80f70eb403d416d87ce11c20b4c3b511b104a61e383cb07922fa2093d1c32309043e0878e21095e3842087c4b1095a384a083caff19fd03a671280e7895a38c2072caff1a15038e2c18587181d03561e9811081631ffc1fa406790ae2342031c87523c901465ce85a6808f2c2433b8a9e80872bac2568aec80434cd437885de803708b4023804309d50046ac281b30e0d002e00583b100220f6c1fc800b00220f6c13983b10b42079401c801b03260144033802124c201b43ea836d29be455c11d92032886237c031829310161004381406d8b324a443a189d480cf064c4d481eb03ca0f6c0cf841d0cb21fb430088db24210146008800b0036064c4d481eb007207941ed82730762168402880e30fde019c3ea88bd24220c3414f93e9113a010ca5d406783d600e40f283db07621f440cf8737021e08ca028c00b0022006c0f595e3032600e40f283db076205e42cc87c70f6e4a443a186b301620134a2182f70b4e279419f88c7017220ac43e855300a1006e008800b0b42019c00d806d007207941ed827307621f541b680210f06537c908926111be)))) (q (q (ReplayFast.packedGroup 6 0x1586379953d2bd21dec3ba82f3291d151e1f7947e896f2cac4c18adc88ab15c40dc44538b32208c3978452862b164c3c083d304d60e8c57f88292396248c43d945721520b840b783590e120ad43d442d587a64f6a14fc56b0efe0ff403f94dd26ad0a5634b869b0da90a4e0c288ea84830f84874420981e23d843b687de812b1154800870481170254045802a832b4cfc10b83bd243a1e6433c88f70a72150437290a30f7e1ef431185de82971e0c00e91df020a0652012c14b04120ef401280dd0d1247bc0f182d4829700940a582410412121c3e38e48848307bc726402583de00920a5c1e3096e08241de814b03d209044ec80dd0d12455c243928123de1b143e18ec3187e2eb414a8dd2829712dc1208c3d0c4e0e7c10483bd01ba1a248f7814b1c0e3abc6c582931ba2493c819414b873e082424383ef0fba0ef406e868923de11bc7ce827f053e35ec4d88d490bfe16441b28851062a067c443888902de472c41581d501ee151c6bf85652b5607140a580072269151e2cc84be853f0e7c10483bd01ba1a248f7829f249e40cc1498eac853f08241de80dd0d1247bc14f44bf8ba24cea25bc1e3096e082412084870f863b7a25bcedb0c4e090461e8209090e1d4c1f787dd0126362410484870ea60fbc3ee80930d12037414f924f197d0a7e1cf8ead05260d9c6e7424187de009206cd1cb053e1f94854824101e603649d5802a8943249c41b86d0884f02449a644258206517a17ac2f502aa4fca20fc565100110760c9884706b10e665ae8268841308240f78e4886e33f54adb88b08623133c20585990a8e12fc39c8452841312841888e0507323b7c1b88e9d0aee34cc1f781e9175608246e7841f262a19f43418ecf083a0d9476d8cbf0dda26e499a87770c82177a20ecd3307320c4470281e917563b7c1048dcf262a3b3c0478ec10aca0f2c1ce949b26ae221c14184368413178c76d83610bc23b3c2c9839d1456526c0cf8887111205d44918437105621ac4d6826f04da527c10489b71d810c460f1831107323b7c61e841d082632fa20ecc3d06e23a7418883991dbe34cc6e7841d06ce32fc76d9559013651cc2bb83ef229a245c1bd86a70cfa12da20ec1e917560e742128edb0b260f841e592a522ba067c44388890d2a05bc87487e51056110420e837b0492527c2ef87731d8110962c98497030245740cf8ecf110e222434a816f2396248c41590a9135a527c07987091d82158428a4399862234cc1ce83711d3a0e6470284a10aee17ac1e281e917564a9419e8edb110e22248e5882b1e663b3c22184271b9e1b3c760439989420dc474e83111d5a0cf476d8d33073a164465f8399084a373c0b78367033d0c862ea89b30cfa1a0c37188b1064117ae1b083651b9e09f476d44a183c630f2188c3111b11107e1dc95e709410e662bb82ef083e57049d1839900bd107e1dc83e90dee107a2eec70912fd175679f89b313921bd435283208b771f0ca6782030dd653241bd837924ee19f422585df0f76186c3b84561a3ea100499e45358b26535a255d4cf1225114e200864e8887110c33e8683097e0e243728890888715dcae08f3f08a61bdc3528546884f16642218145038a14d40e9816f084d110e267857709e2102c37184be884f4cec39c840b097d107e372841f1162466c220824910f10e363b985770f061a8c3528993116223342f384d1251a1ec41a7838d084510964cc837b013608eca21826704be17dc20fc5771326110439d433d87d21f0ca67833d11660dec1ff88b10882177a1ffc7c30dba49da19ec5d30d4a0cf21ccc67d0d061cea1c0c68308a50dc61f7846f00490c560e78d8305263a9a00dc3bf0af650ac00d431185ae34ca14ac2db293e35242218df8852710942b04287870608061c582f3092103d613c82a6810308041fa406b8f0206c4491887b135a1c2c09a40259d3a39240f18c3d03d201ac012808101ea09fc1398a2b1dba2eac65f83a10ace542470283fb213e02e43c8888f23ca19bc1438dce8487018c0a9824281eb0a4c5d5408180d61e8401287db0c32020465f81e9175615a476e8d89156210c494e95370aa61b1433680b91f9621ca040ccbf0b2607a45d5856914563b746c48edb0a660ffc07a8dcf1c0a3b041da821705de0202012ce49197e07a40f1806b01360c4418a8139187a2eac70285930ad20e7c14a80251b9e0d8419a8355033d0a562c982951db50096376897d00c60094240432f8976018a012c02501950c561e581e303d234cc61e8bab0186164c2b495d31052472ca2b81d502de03cca6083fb1c090a5614a83650b750c460f1806b05ab30f46c4886f1d590a7e1c5839884cb191c49f42258f860c52064c3bd04e60a7c8f783e90f0a41f411285eb0d4a1a8c064854111c509161d2831083b71f0c0ed41c18136091209cc23b058a04e40e0424592163bca110c7312ac6026caaa823b058a097c122890d020608840154139820a040c09c802a80c709cc03141ad8a2a109c0d6921c8237021ca2340cb82a6057c015406b9c9201ac0f181e9175615a41498edf187a3ab42c883711b12032c70283e90f0a3b7408d82651b9e0ed483e8cbf12fa0cba132c39f06c253dc0cf82651d8205bc2818ece82373b6c08d853306860ed46e740cb83c630f476e83e907921e140b48dcf0b7e3b6c39882d52912) (q (ReplayFast.packedGroup 6 0xd3c341867d13724cd42ef823512861dda28bc4d90dae2d143808c430a2e0b5c5e980dd02e62f0a28bc00b0a2d1c064ec83fa8daf07a426c84e9801651ea26ccc110b0e13647128af103d22e242748e51002613d68e5857c89d3389437681951ca6129471844d9982213a45c484d909ea15f693f8e3089eb39441d6855f106e20ac48d845524ce1e3a274c1e915e113662718e5310de38c2227cb8310de2e3a1aac919123e472c3fa81d306aa4cda0cac7c309e9044636b81bf03d213642c383d3022239045d48ed31442157c1cf8195089e3b520cac55f1da614942938ebb1cf204642008e0110a2223444284e8822306fc26c86d703d20654088857d073e157c1e987031d6a3acc21a85271d6e39ac9af809d0e0237ea381c39f0abe0f4c93f80fd106e472cab8882b095a12bcad580b90e2211cc3818e8508023a82388cee105d205cc66347038a4a1c422bec3d317622ebc1d08473239649fc5cf4111837e0f4c7288e4f0aba149471c85271c32100407481111c61065626c81bf0dae07a42be87030abe1c54759886f24fe0b5c77188371a6a20ac0ca8cc68e2b149404787119d4a21bc93f8ec923964d7c44388511bf91c0e5d78525011e2e8a2d5c55f0ab22e8a2bece4f0a4a023c71c453d8a7a384226cc47d186e11f40df86d703d2168426c87df18220f1c6208b451886157c21a8c4523da30141b28851036655cc444888d0d8a30bc4158885099e4cdc0a28fe50ac3307415b8c2489b311f4047848198821494617445b983212bc61243fb8a2e30420dfc0651a7d05d641585c480cb1c0c03240d98b5601a2061c7cb08b501962fc847d018603640df83fb0252120403284d9076a1e2c2d087db0ac21c446a54065837e3644061847d0bf203640df83fb090204a438a81e916de16843c587db09b20e8484f86b90afa1b1433687750ef6070438480312622338ca26817102ea25e441480648e2b13641da878b001616843ed85618ac2360226cc4d90f1616843ed8d4b0a363614388d4ef295e192c32c44d989b207a45b784d90b0e0ed4057807b0a46253400b8837237a0cec3d28c6f1ade1c2e04d87078c963bca240c1bf08fa17e406180d907f62fa42408bdf24e6085c5dd448189b207a45a180af0a36148cade8be117b61c2425d915b10ea05cc5dd43fb876a2f64a288d6107f6355c44986f32bd2572c9d78843099e2dac6a98b3300250fee6b08aad03d22dac0579433076a157400b8837118e42a42d3849b1aa906fe2fc80c301b206fc1fd848103d212ec397852316de35ac8ad887502e631aa318c09b281d136628d821a8903086c28d81bf9b02058c379848118d5036606185f908fa16840df80d924e61bcc5e5878b0fb63f2c0028d6a81b313642fc80c308fa06fc6ad8d8128fe0fec6c084bb03d22dbc03d92a519b20f2412883fd1b2235cc8e5944d18d646f46a5809b02de036427ec15f0355136623e8be4837f2f942c38d5b079206fc9398bcb28fe07a404d947102de074c8e58cd907fa2dba0dfcbe528fe36040df83fb8a3636120dfcd5b03d24d7c1e483a103621dfc66c8b6f1a960ff403d92a5239646f4198887b050a0a0c87f40c38bf211f438380c31b1e09340f48be51ab606fc5b78d9107f612740a291bf1052472c49191bd135a13f46c243fb9a964c546c241bf8b0e09340f489d9037e2dbc1cf8d911ae6352c31782571af9030e38385f908fa030c93981e91796026ca38816f07f62f9c6af8b71237a20dc41584d90802210c6b6851f1b0d0fee9398bcb013651c40b781e902c60ee4101808f0232267461d82f1034255dc5f295cb237a20dc8e5882b118a2dbc2af95ab0b4e02e431840c388fa17e43858be51b1e356c38a87111b0a2dbc38b81bf19b235cc6a58d9101860fea0dfc6ed07720bbc40887370a5251d419181bf0eed1c5e37683b9069e1a0c33e933513721ddc2ef864118d51c5637687c309ea3614388c51b1b011c2e0f4870788fa21dca3f85f9120e2aea382c6f3204e0bcc7ab93af156a0edc939804b040651540ff92bf02424014ae845f98bf21c0e0f78ab68e030d9431c46e988fa21da2fccd8d08fa17e45f285870aba1ba44da8d5b16de0f241d0844f88e614948e591bd03aa1714415883311122484227894c8b8b015c2e281c48dd307a455b46d7843651fa366c5872396248ca2691bd03aa50cc9ab833502e2126c36646d590521d7c9c545f98bf236342908d848bf3363c0478936832b026c2fc845f281e3bcc0ca86e513d11b4606e812c8d9b00d429546c187521f8a2dac57708550bee36082fa84ef1e140db8f6704ee16d201bc0371cd23d8235fc21f2b2111f60f1847c8d63565c290851f1c351aa634f8e308d4f260c6f2447d83ca11f4578469b83b2280222ace391c821154728454790564cdc0a2902a88fb078c2a34133826611f2287c6ab0c4a143a26cc4d91ae91a661da856082af28040ab813f1fc913a634c8e9b09d2169a34cc5810b063aa234bc5850b062e82346c2d71a6d1a1e05b82a68cf30b5c5b146778d3e34822eac82b12361ab42be45478baa17fc2a346558bd62cb2324c55f0ab62e6a313c51f0abe2e4a30cc2d7154917fe2f5821a8bef133c0c6893512964c3a2f5c5211669178e1da81b707c60bbc2d490a12146222a2eacacd0a8e086c2e8ca8d042e49cc2b2c51b1649) (ReplayFast.packedGroup 6 0xcae1f3859b031a4a2425d85f701fe195cabc815f012e0874298832b0a32135437e941d04d1043608683d11646058c81543d1821a0f9c0c69289097603fc0af81ab0a6255fc193410d821a0f44200872487a306b4abc8b2307ce166c0c69289097603fc0af8470821b06b41e8848d02190ac6290851f160504365968459021a0ac42d3448da26e103407f44718a620cac38a43d1aad20f9c0c692890976042408580ff019614c459741ad8f060ee40d682ef03164d2479b917d04f2092406582c2835b06b43768a8d246a0ee41e880ed08e20f440d68a8d0dda48d419c8b2d091a147c28d8afc891b192c3bb85cf083111c689b889302c654f434d81df2b8a0e2c34343d1835a1bb454683b907020d3c33e847107a203ba238d5e3035a1bb4546923507720d3c2388339165a16042d388c51246146c25b4471a26e224c34d81df091a1a0c15343d1a46a0ce41f381b70142192c3c486430eee054c0c190dc8673166c0c684bb03be057ca52832681cb039471542b1918a248c39d42a388e22baa0d6c1e50b421f740d68b2d151a0ac43a585a1009a13048d382a3278213e48c742b1877215dc3cd86e507021e7433e85df047e16841e882a3056203ba151c74b234e45ac8c0833905450f4637283810cfa177c26182b18142190a03bc1a900ee032a0d6c59b031a12ec0ef815f035a0a3604b81aa835b07942cd84bb031a077c0af83e7251216843ee88bf07721e0c0db81ad009a13040768f7f20f241d487385cd1f1a0e5c17085f30d2e0ac42d382c714a2231428783d105060a3443d45f3a30247042f993611f3618848d3875d233917ce82d8a7e835b166c25d818d03be057c2d087dd077215dc1c0879d0f3619f437288790b9a0f9c91b818d035a4d8428a41ad859a188c0d645cd8716512c0d542a395c61c3457340298f0a0fa483e83b501ba0a8c1c8802885470ed413980dd019e1c1c15183170b9a00aa02fc73100bd03661d780d884972e9c98a8b7680ef092c03b408b819e022c25c812d020a101401540cf84f2040c23480cf016d1736082820084c3160438f425f8c56145212ec21f04c2097c2f9811f04b9172e352873f11ad0e062e585cd07011e261338643047a177c01582791f191dce1dc82028ee339e42578ea888b3161422c469b8d36225a381c40101dd1bc637887028edb08f41334769888e04b23b3c7c30f5d1c0e38188b101e11d5e11f864104cd13ee89684fb231d186e16782cb0c360e4a1bec38b06fa1d5a3afc38b06fa51d23abd5a11f811c867b287748e071bc437087690e41106e10f88b084bb106c12e87028a931a742a4838b28e915262a4869c8d7f0e2c35f83928e9f0ea42af81c48e5320acaf1872914b91d161c582f311620b3239dca7f13062a4a161c3e7036e0b0c43c83248c8708fc32182668e57564c7b047258b421c92394c5532ba62a9a392ca8b15051c864588f608e370b248048f9a8e2f08fc8e7471593421442388c3af29051c1e13983b521811c0e7f782ca8daf01cc01b468384f24eaa2e7c5cf0b961d42326c7c7117d18fe32582688a2f005c02981ef1659143e5b2852516bd014e0df8517002e014c0f7855b01aa2c6a158cb970a4a2e6a029c01703de014a0bdc17b1d990a265d9886f173d044e29285231d05014e586847d037e005c28b81eb0b42014c1588289108610043ea811301de130c88380fd09bd0a2652e870307a6161c38881d5009e0a22158c0170a2e06fc0f580530b6a023c59a85250e05014e23e8599056205e43c285a1022618fc267857102c61004278840b0a1e03bc26185d308ce498c3268f77204641843b380528c7f29743188b25009e149402046319dc21494763450f899e166420583890a1e235a28bc01708fa13a60f78a7289b3309434f8c44894b12bc60c4457809e49fa198c00b14a62bd41288a9881bf0ed406f404f875a013a144cb1f10de2cfa0cac86f1c2505ce75c85271cdd044655085251549005e08881bf08fa06545968e41186e0f1c0d8858702e63a6c2ad82891daa1dfc1d082d71a5a0ed40f48ba90026472c48a801703aa46f476b8889055a05bc24c92a510f60cc470042898dda07a45d4839f05ae34b41268ed70862071c65b80b908ad05ce1448ed503d22ea416b8d2d01ba05cc65b428993b20b5c696426383d22cb20cac111037e11f426c84e90a2e065438a826304362e7414484a500f2027438384d7995212b464f44a5876a161cab885a701fa231c00b8eb485132e6426b8289173d098e23e81bf022213a40ca84d90e2a098c28b4135826a21ea22fcba30a462e42131c5870cf20b5c3468d1b1a42098c009428b89ae2e620cac4d90a2e1bb4047819512d618c431f84a5051621bc218845f19510a2e751828b1d6d12965cc8bb3094a2e7a31fc5170dda065416b8d2110de34e2318c1e9120e51ea28bcc1d0a2e1c545a282d717a6310c1da8c2501be0ada28bcc1d05ae2f4c1268c4504ea3092274c47d037e044426c85170dae4cd431f84e90d060ed43188cc916a232a400b89388c63026c0e086311de618843f64683ab0a210c16b8b631a6e3494690927f106e20ac48d92670d7118fe99a83b90dda138c1a786830cfa177c4dc88430eee1c0c31f85231cd621bc74346d788fa06fc36b81108e2b07a4274471181fa2c6a381cea510de3b22380c3b70dda))) (q (ReplayFast.packedGroup 6 0x976120807b05860b0418f8d250792161c027851b237a07540b780f304ba34b218fcd250a4a34d2160caa10222146c2918b2d05822a6a161c07b154607bc682424180f634da0baca450f020842010d3350e5e208c35286a311620084a0e877680f700cc03d8b4500f600cc621807b006630bc019807b02ea1684292852314e607bc3ed8c41183207bc0198333015e30446228bc3283e192ca554175985e120428d8523186e0b0460c407b80f62ec40ba824100f62e942d083ab14ba07bc3ed8b8908be2ecc5d1851b17520b0c23f909f2baa1b147e58b50848301ec0ba845f17460b0428d8ba882eb01ec09acbaf0a4a2e8a065c09d08220d54a10407b974a0cac03d817501963b1c28d85230752161c1548e511d6a2cdc51c8ed51dca3a141e484bb0586383431782570b4e3a8436688292ba602e4045407b82ea032c18f807b1c720ff47648451048237f203dc2fd0a36148c03d82ef07c20b0c76b90e907f901ee2c3807b009e02bc12883a903620ce41e483fd237a0fd40ea8057026a0d5404e809b193104d63bf83a9111e3e5c363828502690ce62d087db1c4a38647298de51c6212e44d694332152515c19d849b23010cae5d28175019607bc59b81ef063f2c943bf80af009e161c0d88b1b167250cc854849f0936169c46288c710fe20ac27095c28197032c763851b0a463a141608ed481970c7c195858706720f241fe91cb237a07540b780f3093209740658ebb1e6637f2065c2510a36148c74d8e79019e02740d58cb7298a08f4065425d89320fa499a872f10460b0428a86a50d4622c499e80210eee09741be82ca867338e428d85231c320b04720432b964a146c2918b2d05822c0218fc1ef02f2054a0bac1750c620c7c2d087d50e220cac09d83fd1dc6248c22889ad0bba382a195c5251c7210d4764417582ea0c7e18f8ec50a363b4a18fc5250a423aea0bac3e90b424d7c2cc946d03de1f7caa387bd0d460e2431881751c160c762928dfc82eb0ea42c382fd079e04ec1fe91cb03a607540ba8ec502261ecc6634175801e14944448a1902e90c1e38881f484830bbc12042c38e6e25fa160d3350e5e208c83588b0851b08ecad142698e06013212fc55d0abe2d9a12cc51b0a42349a114c03317a508761f7803310ed0816362902a835b32d42928cce8353377c2928de682db05dc0cf410d9d7e30b428d8521262a37fa07ad39f04be4de201ec2ef269200f4065405b860e37da01ec1bb091500ce0f183e7006600f43f3805b01ea042408580cb064e120c08686690eee1dec39687ab088e0b32086c03d006608a407ac05b0fce0f9c21f818903460c9c241869d247e025e16882cb0d460964225877680b71b84378403d83c200cc02d8f6b03ca1684892810901ea032c1dc810d007a028404b83d1096e2cb4290851f051900f61dc81091ed60f9c38d944b22421d1401e86f7064d03d602d81ad0066016c7b58109019616840f2897701ea4f8404b8f83054e225c25b84b5243e1d34241922c81eb0794019805b1ed6042406585a112ee03d47c1863b064e232c35b816c81eb079401985a105de06a202dc1e1006609a41dc821d01ea08a421f81830312068c160805b1ec21a94351887905860c9c179841a80b710fc0d183b91f06502c102805b246a1c5c43c405b8312060c1f381b7054e176c13c805a840b0ee42ce83e7263a081416142c1887e0ee41f385490dee1b94458872a851b146c73a42698b4207940198977043a03d47c18229087e068c134828d0fbe03c445886e70d7a48d42418fe52b8a0a9c07680b6851b08a421f81a3031216844bb821d01ea3e0c1f381b7243e48d41938483054e1f7c0788e69051a1eb4165428d882e11849f384850d0509a60198229087e068c0f280f50b4225dc10e8f8307ce48849f184830d6e22c416742298212042c065957c843b0bbc0c59349087e55f408480ca8353062c8be82c90fbe03c20b6d22d0e99043617782c08067078401982ef243604340b682ef243606a40c5917d049216a410e8327007a18ec1e8939a843b0bbc0c5917d049216a49c081ad807e0f42086c03305de486c086816da56a036c0a9c56516590436019818b01ea06ac0b18b2281eb063427e83d0806700cc0d680f503ca06b422c40f58d22168402684c100bb01748d04033821a06b40f285a101ea054c01981a9064e19a43ed877a806748d419c8b2d0ea606dc2d084591f9600143bd877500624b0c7b280ef0986468c8d290cb231e184428d911f006644b412981d90f5a0b3a0a9c10d01ea0ce40a981a902bf0c9c01e821c82a706b408681e501ea0ce42d0815f043a3fbc19381530fb61c840b6421d845245242e7877682bf03d40af875f07ce06acabe93e281eb04340d686f306560a34596851f0a362bf4050864b04d208741f381b7005e0c74919831f072e03d40d5428d831a0f440af828c865704341958b2d0de6146c65944598b421f6a195c18d07a2057c01f81aa821b04340d681e50b421f641f3832b246a0f443a58459164644dc200958f24a21a6c10f84d50eaa123427c84710a1f03bc2d344f9805602343b644d584b2186a1e8c4bb01fd0cae08681ad06562cb422c83d10a421234206869b096e11c438185a6896f44dc153802b011a51c2238c683017211c2246c55d0abe2ed2238c729118d0f460d6810d1646) (q (ReplayFast.packedGroup 6 0x7bc0b186f9117e51544ce816b24a2120c3ee838305e60bc410f88b1092210941ee436380b2026c01e81e902c6023c11481ab02de0d8c1e49585237a472c443837107020ede23983fd175d0e065d88e0d10a23b821b8d1cb110e56141b884731a690dc65b38d3b10a233da1b1c05903de00f40f4808f011a16843ef84cf0b0e058c3a085a71a0a39441d583631fca03a21b1c6c50df61b9c3c789192396074ca2b83cf1bd21664316408d8b0e23148e591bd03a6017e1e78de480b300f402c808d00be2ad49d7823f8b0e09a411f85a70aba2cda11fcb2d118a472c11f405f80b21684019803d011a036c1838b2d0b0e017c0fa82690b4e0d8c28f84011729017e01985a119d200f404680db0de6058c1b8805f0826139c72943718b4200f404680db060e2cb446291cb064b3ccc570430782c6210c226864b0142496c0d5850d09821182088d31516f902365468059007a0444045865521020234362816f237a20dc48d86b9166d0b062908d3a851b148469a423f9e6610f2046cf570aea058c267808d035602847b94111951a016401e80330b4208fc3ea87df0222195211fc0330b420c1a088c1110d221e142678599022219b400184228223058c1d785cb022208fc92883252b8a087c17988b10eb508fe1f486fb0dce22c42ef82cd235e19ac11e921282231afc373848280b300f402c8705007a2a344ce86f902c6120c02c81111eae0e0c0f59455117e00cc2d087dd06e24fa202cc03d0066168402c805baa7207d202cc03d0b0e00cc2d0805919d2016a02cc08f165a016414684010a42189c2d3405b951a00f437c925102c6120c4ce838305e6087c0478b2d0232515446291cb1e66016c33e85df047e534c707864d15a9016e01e808f165a23148e58f33118e20ac37c8163090626741c1811900b61934151405ba9fa016a146c08f165a1c0c02cc04d0a4219242d3403d807a07a4019805914e509066f48165a62a146c71f40d391a21fdc007862f1679016601e81e900b2054a03dc51b1a4901662d08033007a01ec02c81e901a63a6412040d38976056c1db81650af2023406942418b0e01342d388c712360d4c586421d8a3638e2069d3e5039a0e0c1c580d301c2251c9aa81aa811b12ec0ad83b702ca15e40e680d301c2251c046405982b615ec9e684eb03d21bb443184c92bce120c1c182f30bfa016410e870127a6124210ec59f09b501ee01e81e9007a01ec10e8241151a2c8c0ad935f073a161c59780a1035605bc0cf890106ca2cd2120c1e90581087601e81eb0275044610f9448811707ac578407b811601ec01e81bd03d22a342098111073a11fc0938b34835313ac11a80e1011b02340d54111811600f40f48a8d082607a40ad81eb1c7606a405081ab02de1124988408b807a07a44b0407b807a07a4088403d8066022c5e9807b043a09040458b6300f6087401e808b051a0d3c696837d8a364c54678434f9a56146c698415f8792161c2d088c5118e472c41581d3237e05bc0a281ab03ea026c0af43279a02146c681428d80f6087401e808b051a341469c8cf3073e087403d86ed055207ec41491bf028a0c9c9f3834f278d0dae04d92cc863f01342d3421d863e022e019808b168a00cc045807b043a09041be838106d60f46617851b186d0dae37683d1188a307460c8aff10522f0c491864b06d50f461a78c188703148c617437d811600cc608807b043a0a361ed87d10c6d09762748c10843b00cc0458480826b148461b4113918e20ac57f8c1c815f0f2457f86d515bd022e03d80af04ba022c5d18135007a0e742c38559176611fc31793150b4e2ea422f834f0515022e12e80af00f60aa4045803d022637f410e8ec8822700f42c382a90a36148c089821d051900f61dc8783007a1272146c6ed1c0237bc1a78df515fe3214414864b12464a143bb421d8f02157c1e4839d036207ec41488872ba6570ca438283028a1324170888306ee24bc41e89ad067646f20fdc5870abe18bc2d383c90d9a07ec21b4113929e3b5c1a78ea315fe20ac1ec408b84ba0e74057858700f60ee43c1808b1d8a3b2459289450a4e171c8de8e731bfa05bc04e803d0355022e12e80af00f60ee43c1821d0a4a146c0898ee31da6022c70582ef07c2064c146803d0a624f92045c4bb146a157c1e4839d0b0e0aa431785a70d9a20a4ae98aff0172022c74f425d84ba2e240f78a5c84bb097471c82c383de2c9212ec55f015e161c03d825d0a36148c16181ef1c8238641a780e79c4a2bfc41588c701ce169a1a7d3350dda0ee41c0834f0cfa26e419cc6450eed0b0e59c8af105862cb42158aff0a7614e4a4b42c395e216d4586425d8a4a04ec0f78b3484530f8414640af80f6090409a807b048202bc1e482291d8a148475d935f088637f43018e968453157c03d82410b0e149428d8ed308863a7c57f882b118e1222057c07b045202ba120c3e90f861bb413e833d0ece14e43df93ad0ef502be05781ef1c7102be0578aee8453157c1f4858700f608a40f782410f861bb413e833d0ece3ef429c80e90f7e169c45888c70bfa20ac3608326848301ec11481ef027508a6292851b165a200c59a40af8f8e1c4203dc07b045201ec5b1825d048201ec1618aa31a4a0f241f785870b4202bc29285231a6a34e468989ad0e12032a12ec07b04ba2d8a195c6471e35) (ReplayFast.packedGroup 6 0x155c2af855904fa02ec08f81190b5502ee5af8b6902324c545ac407385fa008428b851b017601cc08c8ba280e702ec17e80210a2e00cc02c80730a36016c08f87731745047e17e802100ca0f4c01985170b02092c06d812502de074c41e892d05ae1a9c5c740bb85fa008428b806500660164039851b0a3e047c05d811902430b5c71c411f8dda0ee43b987c309c609f43b3877b0a724eb43df83832b7651d480282d71c2902ee03983a905fa008428b80650066016428d826b00b60f4c0d88581011e036c4ce812505c205bc0e9883710b61e0416b8e52811f0b5c0b28dde80e72d8c17e80210a2e146c03981191a4901ce17e80210a2e147c019807309c602342008cef262a345a039c2fd0042145c28d80590066341403987731a4901ce02d805900661bb417e80210a2e1604279847d02be169c254808d01b62674092844d01360bc40d0864b00e61182046c4f306fa0d3a02dc2fd00421ba402cc2fd0066008428b84f30856150429c85b50fa21df437687830eea1dec2fa93ad0f1a048434785d90cca08cc3a84033811a0bf4010847d0066019416b805b182100ce17e80210a2e0164290808f091a00ca047c2fd0042145c290805b00ca07a430c8e4e80670bf401085170a42016c02c8065006613cc047811f05ae02ec5c5411f8a420b5c72a40bb8d6209442008e26811f0bf401085170a3e148403280331a2a100468e80d51a45016617e802100ca00cc28b805b00b207a404682d70a42046427986b11bce100429b8f32811b0bf4010828d0a2d017e2908af280b707bc02cc2fd004217ac28b403385fa0084032851709e6016401982d71c6d00ce0f7803280b30bf401082590a2d00ce17e80210a2e13cc59140218066016401080bb00bd00f6382805a804300f404680db24e6087c0b186f32b8a120c01985a1037a023c010813103de049420d814f0342055c226864b1f96496c3ed869108961c9c458866a80430084183408f81b6058c08c808f00b61324092814f1d95023602c803300be07a40468b44817707a45a2408d807a017c02c8033017605ac046811f0452311c61c8251183e147c2008c1a845300f402f808d023e01640198134811b0164019808d1881081625785a6811b05ac05d805f011a0164019855f03d2301442888891056246c356879482d702ec046803d00be01640b1803317ae2f545e7816b023e08120b5c583073e157cab68bc90452526c36d84cf111a1b147f2888504ae2f3205dc08d007a04640479455117e1be41dc85730f06017c1f781630b4205ac05d422997aa08162908bd0826302341f780331211023602c803304b9017e02c803314e5016601e8163006616842c3805903d2017c379927301b604940d3821f083605bc3ab814f011a46f48e588c5004204c40d08157173a11342d3864b09523eb2010c6f303de058c0478843004211343ed8fca811b016401e805f01b6106c939821f024a1bcc0f481ef02c600cc04685570e824744098408d807a016402f80db029e049420d86f303de00cc04681a102ae161c1ee820181d2169a0a7c1630de6120c082823d27e20b2c1c1953c82635154264838305e25044100408d81b604940b78587026202342d34131908603a208fc229023d049604d9470817f246448f91cb0fea104202fc05903d20d8c5a8803d05fa01640f4836305da017c05f81190262561426e814f024a0b420a7cee10a423b52098cb6304be56141e4858705fa058c26e902b0d8a04c43c78125040a2462098c2c11a5d02fe02f82ed06c60bf401e805903d213740989585029e02fc4438889239620ac194847f1e662ea2194c2d11c1a3b842f88ed4829f017c17e803d00b207a4098958507920bb41b1858709ba097c69b8371237a0754092814f16ca14845b0414f8792161c1db85c508e6269a098c2ed06c600f402c81ef02c616843c1857307721be445f9455017702ec3ee40bf96a2331c4288c8481770fa42788bcb0bf6150c2a784d12af60ca445887c12816227c34788fb019e1034082912080bf0bb401e805903d207bc2c3805f02321d0405d803d00b207bc0f4836300be04646828741118e246c72895d50d8a151c5c4405f85da01640f481ef017e157c02f40bf971614845c3405f80b207bc01e82ed07b207a42c3805f0177169c358840101d1017e46291cb00be2dd47998b8680bf231c41588c52396161c26e82fd0752071c0e280bf0176017c0ea81d300ae04c40a788190fc2275c0bb89ec85db0d8c17e803d00b207a426e808f023e0e04ac28c59199204945a882d18aba0f242c383fd040b0edc176412582c620cc49082050d71047e25d816305de0f849a4819312fe26a481581ab0e7a1bec0928091023e0e4c2ef802b05a2199c05b438185fa00f402c81e903de023c3a084cf0b0e058c26e8d051ca20eac1c08919123e472c3fa8de517120f3c208c1d3076f472c3bf81b103aa07f42e24381abaa23043628fe51c490d8e01e805903d207bc0b185a101360d8c0b5841b08220f24ac28443070206ac0b791bd23960eda1c0c381110e472c212444387920dc4212d0152379106e177823b058a4d24aa2802b020609e444e44118b0e0f6435881ab02de104420b89192396074c1e78de10a42379a20bc8c108023892208ce450a4239521eec8c5239637947998e4087b3341c2908d0282d7))))) (q (q (q (ReplayFast.packedGroup 6 0x4403680470ae6078c037808d01863d84085810902c2036c01f909b112e10541628f8281b755f404640c38b3a1e140db82ab0aaa134c2688897081e22c2046c1e3002225941588b2c80df0fac10187c306f603c41ff83691161011e0f2806d0022078402380c312c9011e05a8013008e004403685a101b60f041f5859d0f0a01bc21f8109021605840469199115e0d1a06dc5710b3a3d844bb88af081a02ec278840b09a222c205dc1550346077a023c1e328fe00442ce806d008e10fc085810902c2023437a86e3116211042f3840d112e424c1c5922c808f011c00887850b3a06dc036857111ca062c7c1940b0312060c02c854b11a618ac26888b103b20b3a05ac1e328fd02362b884f109a610340ef406f836e04f41cb8279081a0a9a023c0111ec201b40f1804728fd01662b8855508d2258a023c6a50d460e342f3837b251a102c458401183ca036c036805903c62cb40f0806f173a004c008859b031a4cec38480bb011a247402183cb2b7a249c491891b0f22011c2568a9d158a295c0d7948929ce0a7a046c0db00da01640f18b2d03c201bc2cd818d26761c2405d8b9d28de0cc4575406f80da15cc02c81e3165a133c2cd818d0a224cec314870903c2036c05d85850026578c088806f270a4dc407f83c307ce534402187a509e20fe40468747124d01be2cd818d267606dc26785110ae61e0c9b486290b6201bc05a846d0bb210243a482f500550446af184cf28d20134afa8ae081b7079406d40c3899e030a06dc06d03c6016459680db28fd03fe0c69385078656fa06dc4cf07ce4a24061c4010b6102ee0f18b38815b0e8c3c083cb26da07e202cc1e103ca02b40f1804d0b02578c52e85a700b2231c570882b03160a8cad580bb28de1c24061947e81770b1c58940b3a9823162056c1e303ca51fc03681e3015a2b840c582f5081a225ca608a8c815b078c0f2805980b22ce40398af0811f004c5b9407b8a3e3a0a03acaff1b8901b60f080ad011e078c00980bb03ca2594036852500f601d4579407b83ca259400980b315e501b603d81e30176023c4b2801300da11f403a949f10562224292809595720f1c16b95df154901b603d80bb03c6023c4b2801301660e7c0c68059293e20b4415886d1112018403683f506e609145718095151d01b61b3806d15c502ce0f288030782036a04ac743288501d60c681e507d60d44397884500ea0f0498780b3012a1b0c2a888dc81b70fac3f388230e5e02cc361930e81b3004c67340bb83c6146c596408f811e02b60f18b24811f078c04781e515e1023e03d81af0ab2078c1cf808f08fa527c0a68829105a20ac491886d1112231c030851b165a063405d87810b0a0f2cade81810b4e182c384860f261e131c43f865f09262b6c1f1835905c221ec05682af0d4223cc47a881711760a0439186b5062502ee1f7959c811f01ec0f1808f031602ec02c949f1052248cade87090187510c54640bb8a362cb44b0819d1525023e2ac851b165a023c2c28059293e20a44158923118e56f42d387090a46065c07f8b01080a0132047c013011e20ac44480bb00c22b9a05dc01315a5023ea4f8ad2811b292c16b8a4c80f7078c52e40739306470c030405b86c20d9c5bd405980262b3201ed1d71d6900ce33c8b6e8043260c720401385fa008401e801308fa00ca01ec1ef05fa0084009847d14e500ce1fd80648027004c0f4807300b20bf4009803d0066008428b84f300b60bf428b806505ae0872039c01303d20bf401085170a36004c01e803309e62a8402dcab5047d01660f58013807a0bf401080650066145c009855d0abe2e9412f8b9d02c61bcc2008b95000a016416b874080b31f2c4e38111176d004e009805900b60bf401085170a36147c01e806507a600cc2c0812101b604940b781d3106e246c16b8e51082e386202dc2fd00421ba402cc05b00260bf4010806500b201cc196807b011a0b5c17e8021089e0192046c2fd0042145c28d851f00ca09ac01e83d30b0234240468251017e1e4433a867105ae1dfc01e8d0905fa008403283d3036200cc28b8581011e21bc71680db024a05bc0e993112bd620dc38c8713042204cc42d408f9c7e38ac2008e1e811b0bf4010806505ae0bf4010803d00ca39644378e3280f70bf401080590dd101ce17e80210a2e019401e801300b2146c01984f30b421f6c04781630de6036c3ba8fcb0ef6113432094d91fc9016601e82fd0066008428b83af00b20bbca9e851b03de296c1d782ef2a7a2ca406c8b2a80b30bf401085170a360ebc009803d00660194161953d05c207bc13583d3036201643bf83ab10b620dc1924059ab5e3832009c03d05fa008403283d30066145c2c084f30026016424c873102de074c28f8837123601cc03d868d0d72316468986c50aa101ee1938cfb0616036a039c3af09890166009803d05fa0084019851700b2147c28d85a10fb6349437980db1f96344a02cc2ef007a0bf401980210a2e13cc1d7953d0a360d3c69480d916bd004e02c803d05fa008403283d30066145c2c0847d0b42016c28f807b01b634140fa812502de074c8e5868d0cf2004c68984011a35016e061803280b30bf401085171a724c54679403d80660bf4010851708fa01942d0805902b607ac0f493cd093a00f428d808f0119016601982fd0042145c02c805b00e6) (q (ReplayFast.packedGroup 6 0x37bc01bc731081a00da0b2c5bb062210040a4415f8a42175c705414980f63b4c2938e7880f7148403d411b8802046c078815f0236059407885270abe0aa40a4810b02d605b40c9865929823acc257889a82db157c2c38dfb024a38320b5c55f0b0e3b543b882ba8293157c2c38ee51d6e04961528204823710040b280f10552046c73c8e87021637bc0c994c11931046e0b280f10a4e157c154811b1dc63acc769810b095e382c092889a8237157c06782a9002610340b5810b02921964285840b028a0584116874f0236260441441498ee20524700416b873e0f2476b86590a16383c0b08361010e18e20b2c15b01e1057e15483c90b0e3a1c742810b29e637bc2328c9882b7033c200851f0abe0aa41e48e871cd6042c6f7840d006e1c24ade95bf2622338c493849509ee5182078c55f0b0e004c07885a7080236ec0abc4af1b9104f605d804700262dcc09e81571752133c188845317621b645d741578a3e10045c8413d8176004c5b9803f0b0e011c5d98157175210045c88527173e2ebc25785a70aba04f45d841578a42147c98a8baf172211fc04f8b50829f133c2294149806e1c24a37413d881a033c285840b02c208b408d82b88177004405a80470022004c5fb8bd3168a02ec60e8aff105604ee46385608177157c2b8813b1886100460c851f186e133c29380f91882249c22980ba827704ec61b855f0622311409e8c410a4e04ca09ec4010a1619640a287b9180904ee28f813388023062046c7b7186d01be1e980fd095e0af2036c8391ab1011e0368047002238e40098b89182236b46ad949f09ea20a2036c047002201b471c873300262e24037882b118e30442c3820080df01bc046406d808e01b471c4131a396248c4ae945680db011c3998011171230442c385250a360aa40098dad1a0a04ec1d1949f29ee20a44158e512396231c19e85a71ca60f5c854806d28ad04960c994c082230e7c2af83c90b0e527c414882b0862472c49181fb118e46f40ea87a70b4e146c16e80570936044442f412183ee49fa08cc36715bd042e1cf806103f6221a047c39f0792161c8e5892303f607543d3849b011d04061b0816c80db248c02b81b10f021e9c3d2849b0c1e040443d806d086e0b9c9b9410184da09bc080408f8792161c8de811903a901b60d88781086e21ec172817e808f011c036808f020e042c68d8d25293e20ac46382b71a41042e023806d011e041c1e4810b1d2e0b5c56f8cb31b020d9c1b081211d8a37f41108ec882173dfc04781070b0e527c414882b2396222446382d7237a01842d3816f0216135c6be94c11bf5042e15b84d71ae653046fa4107802603c46e282b71b91023e7bf808f0b0e00fc14585a680db01b469280130a4a148c62c8d351a26026c07f406d808e01b4083810b024a0f2416b8d810262472c44383fd00c2577c08f8ec482630b5c6c0839f079246f40b78cb30136530431c83611bf90496023806d020e042c76481251d4904860928a19073e157c1e48587055204844438889239620ac8de81d5038a05240e341258abe0f242c382d71b020484443888d2396248c442896c824301846598dfd229a0e2c44e410b8abe0f242c3949f29ee149428d88291056472c44488c705ae46f403085a702de042c09082e91b1e352c18c8d848243047c66394c11c15047e19e8cc90442383208cc057096622ac088c80f272a1622085c58723960754491810b1afa50b46c8410b8b0e472c0ea892302121e9ca59849b1bf504264a78e0f1996027c77141078026372c2928523002636ec6ea809d18ee03fe325839881e30e7c2af8013118a231c8e5882b237a07140b781450c6631da036c06d1746023c019852501e2222448d8bdd175e0cf45d840f181e22eba036cba3011e146c03640f180c22d4422f809f08fd01b6023806d01db0a245b7406d808e00fc2c385590b4e0f2403688872396248c0ea8bb3285a2e7a036c06116a22ea413d847e807f231446891cb0fee46f4030816f007d011e023801100262fdc02e806d0ac1030e15b8c1c808f004405a8011008e01740618c2f29ee1494620833d1885030e617949f105220ac49180bb911201841998bc3188a119460240b587f62f9204cc06f1a020236a4f8cdc80df2bfc3a78e23029a3692036c8c71056527c617405d80222d12023c01317ed00fe0198b51298211fa01dcf331b3900deab183e1052600aa008c1e5016a0784036803b008e078c00885a1098201343488037134a1f7c02e4037808e078c02685a1098201bc085806d021200ec00883eb165a00dc01f808d0132028411882a721260bd417c838b245a3e8c20388b0811b042c046403f8b02011c5ce801103c616840ec85a709f6231c46887df0fee1f9c28f803e811b04240b0957c80df078c00885a112ca2cb42c0843f0dae068c0c59125008e00ec5ce8013078203b41f5878500da06dc260804d0b4e231c46887f70a3e00fc204840708c20a9c1048279116202dc1cb86bb2b8900fe4158013158614f40308ae08077011c0f180ed002216743c2806d036e16842b984c100de00fc20480bb011a0424061889703b203c47b0909305ea134c17c855508da174c302803b2af9036e0838e20811b167405d83eb12ca449421f86d7054e118413c931d016e571423585e6807f01b4008806f011a00fc26785b0807f) (ReplayFast.packedGroup 6 0x17400880e30abe00ec07982bd0b4e0f3c1e988c71bca356c48d91eb006e393a05ac07500ba006400880e3006600ec07980131b5a38c405a84af1c320364078c4011c710366292949f1c9e20a419e91cb24fe356a05ac55f057a169c1e783d3118e37946ad882b03b6527c7278e390802149c70c408d837e527c6ab407b895e042a03ac05d0032004407180330abe00ec07980131b5a38c472983d7033a0af4a4f84af021638e202ec01900f500ce5c48019802216840fa8033007603cc02e801900ea161c1e481d5106e02d42af808d2ae102d64158aff05ae35ca03ac58701e60f240ea91cb110e20dc2af957100ea023668d84ad1a4101d6415808d15fe0f24009807900ea3a8403095df029e05940ed91ba8033161c07983c903aa20dc8e58887107a02d407880b50792161c07981d52396221c41b80d91142577c07f80191a6903fe3468cda803302d42c380f30792075441b882b237e472c44392a501b20c14184949f028a55dc0088013022e349400c840b0b761bac116811522ca34e433b8cd881e3157c41595ab07920e7c95291bf035e023416b8283037e527caef82ff06ee1e041748d8f1b0216ec6c840b58b0e03cc1e481d5106e20ac8df81452396221cabb8103016a20ac8df81450792004c67388a1293e0184aef8d250ae2103401584d3015a13c467b86eb19e902d61e4858701e607548e58887106e20ac2af883d2ae202342af95ab07920e7c14192a5237e06bc05a949f00c2577c17f83770f0203c47598ec5095e100474140f1823e042475b8401095e3a1a05ac0131b9231dc07884af0136372c6dd852501fe375202ec03300ba00446128bd30226030a056c18505e902362af85d480bb00cc00880b500222f4c2af8011002601745fb80ad011a2224446882b12362214a4f8133184e30848f5852118520c44611408d8026004402e8bf700c202b46208c050a42023424040ad802600445fb855f015a2224446882b110a527c61281338b06027c2d340ad802600445fb801100c230141108bc280bb00440098bf70666017462283cb015a04cc444882b293e027c3da8401184104ceaef8c4080bb0044199801317ee157c02e8889111a20ac442949f0b4e3094008809f895e04cc617405d80c20ccc6128c45180a2f0c056809f094900ce008887700ba161c01d80f30792075441e892d2396221c0098b7300c2577c0198b51034206ee23f8221175d0686019847f176650cc34a8916807700442d0803b03e90676414882b031a5722056c55f035e169c46388d110561fdc8df80ad2b55035671480d51abd011e0238d511c3649fc41a9438808f157c0378046833738cc6af806f1c3903960728e2b069638d20cac1951aa1065e6b08e1f00de38d20c7c3d506bd06368e5892312e10626ab882b52b65060e6b18e6310de396a0b8c4af0a4e3a4a0b6c55b01a9057e2588db682b72fb415b8bee82871b646b6413d8a3e324a073cbef1846018432c8bfe801b157c8df95ab028a02e4006812d010e02440d3802b05ea134c0a1838307161a72059ce250abe0354718408f9c6201bc70c40479aa2149c6ae403b811e161c01d80470166157c68280e70abe137408c8e41080238642938e311c9e12bc2d388c7105611544db874e8233147c085c4011c31041e57f8e24806f033c01b40bb831e06aa059c03b171102be1f4819a811f004401d8c1080f70044608403b808e02ec01d80330abe01ec66c808f1a360354690408f8abe1004690806f1a2501ee02380bb007600cc03d808f015e149c16b855f0b0e06fc6be8d8d095e16ec2d382a51b1d02be20082d71ad501ee03d808f85ae35f46b9834b15fd01ee200807b00aa149c16b81bf1b1a36146c886590216352a03dc51f080201567438e6b10de35aa01fc1bb00b100ee05d83c90b0e011c00982a900f600fc1cf803b19ce268c68d80551a5a023c69c87b719e60d84030819f0b72221c44681710182472c44281d5056e14aa047c01319ce0aa40858cf3032602ca02ac01319ce148428f85d71a6a344c679809f18b100ee1e4803b020e023c02a80af027a053c3db8e9b02323b4a09ec189031a065c04f87b7196d02be21d8527015e06240a487b71c1502be0cb87b702d901561f4839f0792161c1968361033e2b7c0b78e9b099e140c2cc8e9f26a2144c29386290e121ce472f85c9080e08bc4268054811f041c2af82a902be053c0c181932982332c0ce813d02ca056c0c080af1136023c443419d8876149c32c8cc683073a6c2f68ed682bf0f241b0810b15be3a8a01dc0130a42147c01d85d70306057c0c4818d032e027c64f82511991065e6fa82511c19063672f82511d09057e2908e9f02be2bfc4148cc723960fcca60418983b6053a0c1c0130a42147c01d85d7027a05960a7815b1d3e17b4771415b813e327c2f68cca829f37d46fd834b061904f672f8e870bda37ba01dcdc51baa36ec57f882918ee472c04f803a807f01ec05d801316e62e6401f811b856e2e7a03dc0bb0b0e011c009813d0abe01ec673811b1a6e10041528d130b4e12bc690411b8026339c15481651a72056c0858d2d19e6100432c8d130a4e34d203dc13d0176011c078811b02ca01ec0a7840102d5053e1f485a10b32053c3ef95470f7a1a8c205838882db157c2c38ed5024a3aa203dc0f10802175c28f80cf00f6))) (q (ReplayFast.packedGroup 6 0x161c1cd80ed174600fc5d4810101f706ec5a840ed805a157428d86d30a462ea437f8b9110461cbc23f915b03260cfa058c1e3168a032402d8bb1176603b42ae8587073600b405885a705162e7c257818d1722246407bc40117ba2e8a02dc1e3168a032401685a1077a016c2ad85ab173203748ab8689090e47bc12a80fb16dd016e01680f700b62dbc07d80ff173103ee1e484870f862e7c5d7884b24fd03de5d980ed073609cc0118b99023602c6462862f223611fa02dc3c90b0e0e6c13982250126008c02d828b0161032606480fb1732040c06480f7176215745b9802d020e2ebc21a81091765041e0168b73020e04263c283e920fa018c5a84107805a2dcc1ca847f01f62e6406480f717620e845d9862f023503ee06480f7176215745b9802d01f606fc06d81070a422eba083cb9f0aba00b40378b510e162e4207dc0dd07420ed4139802923de0e4414e8bb30cda00bca9b83f7213e11fa07bcb73005a03dc5cc80fb020706fc07fc16d173d03ee016800302962ecc23f931517520cbc23f931517522604462811a81ef0ed406e868913b247bc5d7852101b503260f18b4480071e141f480d720fa03241ef866d0d0a0a1c00191dc807f1e142cc84cf0a06061c0c8803f12c503be258817080670f2401940d781ae1c1a029c4f300a503ae17e85f881cb161c29a40e3836e0f92070c1bf1a79004613f801081b70bf428b40d382820bea032c2fd00c902861e6834081330e8423940458b262512016c02d00222a8a00cd49506fd004600c802d002202642af8587009a169c463882b15fe2c3200cc045080200b458080190022026401680450b0e094458680a10a3e2cb2050c5710abe06e4463850e80330064016836e8033011400c9539005a2cda04cc01903d600b452e4011802200b45394045808a00b45924059a2461452022c045005a51aa022c02d003207ac00c85590022004c5398587159a146c596817914ba2ce4a4f819d163500b60f78019803200b200dc2411c8d006604c8aa300320384071855b0132006c0098acd0792161c59a95df111a221418f4019813203840098019008a2b3402c888d110a0adc58d405985ae018455b8a8d12e610f2022c05901b6038400c804501a6036404c85870036004c59b8827151a57dc32580a081c3006c04c8b0c81b70064131801100320114069858101b6036400d809914ee0c6c41340db8036004404c8a6c81b30efc101404581322cb406985eb01b6011459c931505ae03641a98ab715c252cc48c40d980362c32022c01902ba006c1df928109d617ec02282d70d1e03ac97e866116724c5455b8ae107c2517a069c09902a502d628d8a70812b147c574406bab3e1e3c3698e388083197c350886711f1006e00d802d81322bc200dc01b01322a8a00dc02d003600642bc80130082057405a8599049e096c8408401099e07348cc83790c9e1f0202cc0990ca9010600d809928d900b600d80e30132006400980410aba161c1ce865500b2057420080d3005a169c21a81c909bd01662ae83c90b0e01ac48c891f124222143fb85a7290e01640c685a280d715743c58905086a16f2020c01b01c6161c1ce809900320044035815d016a10040168041110e03644a28b3b151e08d427581a92a6a025206cc3c90b0e004c8de81d502de03cc04a81810a4e2b0a04ac013159e2a3c030809480830574200802d099e42041e485872396248c0cc8b3303aa182c99e85070a1203cc34a8041073a049c1e489230c161a542c391cb03aa03cc16b8527155e47d456b404188024cf459d804109d6110447d85e7286e10bc07040d387920e7446288d101a6472c49187f7237a0b5c02c816f033206ac99e89590ca22aaa04ac013159e2b8ca608094816b026400d865480d7006c0718099002602d4279806b162a149458e406b802601ac07280d9110d03961e4801300b251ac07240d980222c9406c818d12c101ae1e4839d118a232446880d30fee016403580e5964e0604564406b8b0e0f248e581d51246182c24f95bd0c1e06c41ce878103fa03dc07d9487237a156443f84cd099605fc41088250b820a54487820d0e46060403587590eba0a142f740b5965a146c5938b2b092e2b2202ccb3d2bbe2b4a00dc019036a03943c280b50b321cbc00d8503099e255c0c380588037039405a872f0132006c59b855d013200640098acd164a1b4c37f947f151a25bc21e40b581c6004c00c809901ca2b34596851b164a05742bc801128fe2a340778731016a5554ab1837b2ac103be2c3839d087a16941b0819e814302841cc40e58132006c00c80130b421f6c5668b3928fe03940ae8401098603bc5ae8253222a0c148c040e58036038c04c80190d262cdc59286d317ba1bfc48c94b30879006e00c81ff01322c9400c80990026006c54685231602192c7ec40e38132036e0088a7281b315642d38525106102d61f48731235102660f4801880f712bc71840759b5e14846d4405d9c7a149472a403b9cb238fca7b8db2806f369c2928dae80670f5c1e98d60803300cc2af81af003200ec07980110026038c02e803701d20af42d387f906ea0f5c1e788c5118e0394453882b01b602640838cfd19da118c25187b710d213fc681403780322bc405a80330032004c6d68e311ca253dc71c807b003200cc0098dad016a3944a7b8e3900ea) (q (ReplayFast.packedGroup 6 0x48c4e182cc808f07bc0f18c4103c6304404c802d0032078c02d804700c602cc1da802700ce214444491fb2ae9019e2928c00804f0ed41398169005e009c40e406380b60264016801903c609cc01180630126000c0ad806717d5018e023805b013200b400c81e300c60e7c60281270a4a30d2031c1e30205011e04c802d0032078c1398015013a016c05180470f0a0fa407580ef01ae058c83e83df00c64f8c0d540ef97d61004428928302b503ae023802d03c61edc075852117e5011e02d802d03c6157c02383b501d603bc4288c0b086a3022077c8871112248c8fd80ef230a3022075c0d7015a0f7c40e816881470264016801903c6028c0018bf6814716843ee88bf17ed02660f18c1103c6016c2af85a106ce149404c80eb0fbe047c0518c33131a3002051c09901d616843ef811f03c6005420080a281d7026402d81e30abe044c6224099805a00640f182730046026404980a3984a301405180c2813316843ee802d077a016c2928367074a0bf400c81e304e600542af8c45185e0f2c093857326ae301490e80b9081204e49ec40339d3e3b8420094f71d89006604c80191d6603ac06d8033003200540b68e9f0a3603fa04cc0191baa026400c8eb300b600cc00c801524fe05b441b8e9f1056527c07fc4011d89026600c8d8c80af0e944638f4911a100ce07f801983de00cc29080db1b5a00cc0df80570a42036c1e98587002a027401680ed1b8a037425c812d01e600640ea91cb0132375a00cc015097200b406e8057006606fc00c81250d12455c01190f127a2516c1c288470d561f02092c0ed08023712076c16d1b9102ce2928bf080af00cc0f1852100ad00ce0f7803301da005402d8525013a030471c840100b6027406080b281db07bc00a803300b602740608d5a81ab035471940c187920302019c1ef002a078c5f28c110a4a30bc1e395df111a22142008560803307bc0768019037e148406d8dd910de372200cc0ed0066049472980ed00661484092805b0b421f7401680330abe0064243812981d235c43548d5a824b016c00a809d018103b607681070a42005a083c1e317ed03b6076810703c63042083c10700b616fc08dc1e31885041e08380ed824a03b41ea811a824b078c09441078b421f74016848700b6157c083835701d2169c462892301da1e9c354811b83c62f62083d5df111a22140f1856081db078c60a401981da21bc4f380191c6503b64d580191abd03061b3865a808f2fec21a8bfc802b030474180c1008e005408d81ef020e03b470c858700b6157c1cf83c91d0a149404c80bf2396223c8de87650c020eda076c1071c32016c29283a5005a0fa413983c906ce03b4092865b01e60daa08dc0150182011c0838587005a09cc02d855f0126000c01180790b4e23443fb81ef0a5a4a9470c40ed8b0e0f2430e404781823a0c076805b018200540a481ef029e0bf408d81430a5a05940238e1c82cb0f4c1d285870db255bc07e8172829307bc0608149029f148406d8dba829303046b58e1901da0f4c02d8525074a00b42c380c1002a157c21983670a4222340cf956f110a05bc07e85a71cce166473284bf00f1051e1cf83d30b0e49fc07e8837291255ba023c0471c25050e29281251c2a14843db8e16824b1b642908e770f6e39f208dc1431aa103de7328d6702da3972076c107018307bc02d80f70236078c00a8527106203047278125005a078c418805b0abe3754770802901be03b2092c55f1dc2049475940c18a4e03dc0a3814100b600b408d81e3002a20c41f482730abe16841de80030046030425e80ed057a231c079882b28320b2c3528149017256ac4408dae829309cc3b4829c828f00b408d80150b42024c3ef91ed029105061e783c91bcd03de0f78015005a046c0f18527184e12bc418805b0abe169c463814117f2000c07b41418236149c01681e31062016c2af8c27095e169c46887f7182601846038139178504d66d688511b3904ce71284ef1c61047e0f191ed0269046e02d811b0a4e157c6c6806f1d65046e29380ff83c6310200ac1ef01fe3a1c07f8e830b421f7407f811b005a078c02d855f1c3230641cf8127086a0f2c6f78e850296005208dc1ef01fe3a1c07f8e8301fe48242d087dd00b600b408d852101b600562908a051c3236ec00c80151d0a121c72f411b81fe041e0f18c1881ff041c0f780fe821716142af876281ff03fc293805b005a078c2c2855f1c9e31041cf811b0216169a08dc8c50c5e446c7054113982210d4621410382962fda07fc1ef01fd01262b9804909e103fe083810300b6149c0f18e4f0abe310407f81bf031e3aca07fc0ff021712bc7594109a3d63942081c103020f149c7714103805a16843ee848700b6149c0f180c10abe310472781891b1903062588e9e80af145c5fb40158b8e157c290839f0b0a1e040d7836703024d5c19a819f2ade221c05e80c1028e015c9c481fd002903fe2c2855f0312169c1528d9281ef311c87b8bf881df312487b8bfc81db03bc2d340c98a9a38aa058c3d50f02181a02dc1ef03d22e2406481e3168a016c5d886d9016203b45cc80f701fe2dba07dc55d0efe0f242c381b1073655c42d382ad118e234442d891b0fee4a74180948681ef2e7c15b88d10fee018407d40ed81da2dbc5cf855d24fe01bc41b8b91123603da076c6d9175e) (ReplayFast.packedGroup 6 0xd406381ab1276201c4068087012204ac000800711e2007c2e185b70422134c211867b20cd009e00b8003004e0034254807909ae027404c40a38146370c2578db4814712b40af400d805a09cc001858700b6157cab885a701e6231446391cb105646f4ad591bf02de02e40a281ab1276024409580a3016e0032051c4032b89009e00b809f00c612a4001802d0b421f6c03c8699013a011c04c8026808f06fc0768dc4804f027c03183c900b6009c04e865b193e12b46568ca5195e04c40234027804e060c256813d1ccd018e2c3805b0abe169c46288c7239620ac8de91bf02de05140d5893b0136018c64e8cad00de31b204fc003005a0ef494086890126016c2af85870b4e01e404e84a90006135c04cc64b04ce4f042304093805a000c1de92810d12016c46288c7239620ac8de91bf02de05140d5893b084d01d62578e1880e33a946c091d71d9101761da953c808f20a448c93fd237d005e0f18c11005a005c0f1827300b6011c011811b00e2017461094f717de090c5df405d80e200b413980230236037402d81e300ea027425c812d00ba0f445fb80d709760f7a03ac58300b600b40f1855f08b6169c46391fb076a2fdc02d81e329ee30ba038c02d04e6008c08d805b03c6000c2af840108b6019c44488c70b4e16042c185450052039a033c571019e03748fd8d1f01f20a6426988b527e2494a023c05b005a005c0f18003008e019c61280c3118e47ec1da8c2f29ee2fda033c06702761e2c01682730b4220ac48d91fb1a3e46fc44782970532051436295c5080e22d43258fcb0eee1f6c22587ab0cd5019e2af8079089a018c44488c70186169c2c080e680c700b4025d2471a3d011e02381e3184a00b402d81e3018630bc463882b293e2f0c1218bf6808f011c0f18c4303c63094001802d077a4a043368573023a1bac04e805b03c609cc2af80c3118e234441588a30fee56ac8df80b9028a0a74278804b09a613441ef8491003a04b41c18c05095254f4030847517d9011e0f1802d04e6310c022c3bd00e1005e00b81e31822000c02d802d008a18d402385810b06098406d8c29007e2fbca7b8c20808f00b400180450c6a016c5f2804708b601745fb840100a60f4202ecc4329ee100461740478abe169c0238c4301be2fda023c3c70abe169c02b8c42808b016c001855f005a2f941e38c250186231c4158bc32b5646fc05c81450c2e2fdc02b949f188630bc3e18910806f38642918e38802f078c60881e30a8a00b401b800300b6157c1cf8be509b23114ad9915d184a011408380170a36027a022c55f17ca13646228045022a1dac0668c4306c2008c2009157180a2f0c1c5838507a2556420e404588b656ca01bc05b03c630442af8be509b23114ad983ed183900ce717851b1c59009e257851f09623a3a00cc8d100ae1fdc0308c88802b0bfc058400383de00dc001802d0032005402d8027008a11bc0148032808b000c8dd80031c9e016c023855f0b0e169c463882b118a472c00a803ba37a0b648df4027806e000c02d802d0032078c00a809d007611bc06e84b9019e100409681050066035c013802b0976043476940338066375201dc003008e00b400c827300b600ec8dd83e102163b8a01bc1ef006e00b400c8273004600ee00180470282161c02d855f2376169c7278047118a472c02d858703a605bc463882b002a027496c91be806f00b400c82730046000c023805b0abe024c1f0801d237603cc08595711cad000e0f780470b0e016c01680190abe000c01b803b008a0ed401480e90b4e231c8fd8e50808b000c022803b008e016c00a8e510a4a03c42c3855f01d2169c46388d112361fdc8f58134808b00ec00c802d006e000c023805b002a168401387df23da01142008e36808b36b42af858701d2169c463891b021100ee023805b005a006400a809d0792196c1b2803b00ba016c00a809d008a011a01dc05b002a0274023802d00320f2406080030b0e04e4013808909da31ea01bc003006e00ec729804700b6157c01b8003007637941e7802d002a02743878ce32b7e03cc25486d101d100ee02d8047005a006400a809d0abe0f24060865b06ca00ec02ec243190900ee6cf84351b4100de001805b008e00b400c8273002a02741f08139004e00dc01d840101d2161c2af85a70216231c6d991f71cb100ee01d805d0a4a369a02ec55f071e017201bc55f018231f421a8c7a8007016c023802d003209cc2af83bd004600dc1f480030126018c07480671b2a01d41e782df0b320bac36181d70579019e02d80470abe161c00c802d04e6008c03180e90b4e231c451882b077a220405c813323dd018e0168019006e024c00a8003008e016c04e80458792030432d83651b3900de016801904e6008c01b80470b0e016c2af804501d2169c46289231bca4614729404580b6005404e80470792196c1b2803700c60c7201bc06300ce011c2c3805b005a006409c814b003a03cc01b839f0792075402281ac80c7019c01683bd00b6011c00c80150b4215cc42787dd243a19fc46680631bb236b42e38d9c80cf016c0238015013a14940608e3900b6005404e802d0032011c060827300460ef42d085730fba48743cd867f0d8a233403183a50b0e157c07485a7118e20ac43581c701720a74103830f1bc9018e139809d07c204e400e8249246e)))) (q (q (ReplayFast.packedGroup 6 0xf242c391bd03aa05bc079801d2831004675a84af1d09001e2c3805b0abe00b400895710b4e03cc46288c711a200f48e5882b0fee46f4ad591bf254a00d40528fa9100e001c4e883610112278200cc01100b6005c000800d08de00b40018635003212a406e83c90b0e009c017809d0cb604b407981d5106e20ac8df803b2912083c8678dca807705147638cc9029a185c6eb402f803e011c01784f30076036c75294f71b91007e0df8d8f003e53dc6bb4027802e004402d8001001a11bc01680030c6a006401f80270802011e017803b1cd6147c754403b8abe01bc0a3927f1b76433c41b402f9d6a157c0378e84804f10046be801f895e35aa00cc3c9073e161c2af81af2ae2169c46288c7239620ac8de95ab237e00d40528fa9100e001c108877f137649fc509400d800600b4006801f095201e404e84d70c962c64a628019047a118421c872f104622bc3bb401f805a000c00683e904e6161c02d855f0b4255c42d380f3118a231ca0c91cb105646f4ad591bf02de02e40a2893b097a0076096809b010e0cfc966400d801a016c00f8027003a014c01780a301b6146c28f80f6805f00bca7b814701ee12c4746402f837e53dc07b84af1aed009e00f84a9000601e404e84d70c96531423093c10f6e456200fc063001b000c01683bd049a1f0c101800d003b161c02d855f0076009c2d3400d805a0ef42c3805b0abe168425e80792ae2169c07988c710564604ad591bf017204b404d80912aa654fc0234001802e0f2402d8587039e00b400885a100020034139801d08de037401187db003e12a402a809d0cb604b407981d5106e20ac8df8145127600bc02c804f2912372a017c0dd013a04b40828391019e09cc1da80d704720a740158947005e04fc2cf842280b306f42f28ec70222375a02ac02d0022016c23782730046007c254800301ba015402c809b01221abc42e40598792161c02d8003025a0d54079888f03aa1b1402780051ce50156016801100b611bc1398023003e000c06780dd00ca0ed406b8239053a0c5c3408ebd02f6251c1a489b900b20152032c02d04e6000c75e817b0cb2015404d8087012221744a3893101ea0a741bc92bc80ab12a409680f3020a338c3848779247a261c742401f87920e7c2c3855f035e55c42d388c5118e00f48e5882b237a56ac8df80a5006a3ea44038175000d00760168001002e161c02d80030abe007404e803b003e169a01dc8c5118e472c415803a803b003400080170b0e016c001855f0b42007425e80792ae2169c07988c5118e00f441595ab017204b404d8ebd02f619644c0405386da39842578e94807b231c41591bf118a472c8de891b07920e7c2c3855f00ae223c27283b6803b00b4139858700b6000c2af85a1077a12f403c95710b4e03cc463801d105656ac8df80b9028a47bc14e812d0136021c048869d0ffa4f2a006c001002e003404184a900a6027402a800d010612a401680dd0792016c2c3812d01e6075441e892d00ca363c01e8ee480cb20f44968071106d015604e802d01ba073c00184870d1215dc8ab848f023a1b743b7846708d2177c230842d022e04b2029c0170002003404184a9005a037402d85a1022a024c3ed805505fa0194029809901e6000c09681370136021c73694910ef1015602a84af1d4a0d346e440998792161c0ea8837107a3af44968071841e01c2049c003005a1a248ab89d903961aba041c46f0792016c1cf85870abe06bc00895710b4e231446391cb105646f4ad591bf014a00d47d48807000e08443c08a3e801b0034013c00300f20274016801f89ae0066132863f04321062006c05b0b0e157c2d388c5118e472c41591bd237e05bc0a2893b00b6157c2c385a7118e20acad580b911a21fdc95291bf118a472cab880f30b4212f4096809b001a06fc0c4829a801b0e7c0d7814d05fe32d40588c668003005c001802d0b42000400f8273001a037442180cf00461f6c2008659003212a4013809b010e024442e896302c224c44a3943706f60a72013c0cf025a04144b181610d1500660168273004611bc1e4858700b6157c00895710b4e231446391cb1056019c8de95ab237e05bc0528145006a06ac7d4809b100e00644e88006801b007c0008003002e168400684a9004e1f6c26b80791f96026c325823708c21e1c3bc401f8002005c001802d0b42007c2b881150ed6270404184a9004e1f6c25487790eea1b7c46186450c3e015428a81a7130d020e02d85870abe169c46380930372363c0c48ee4803f005c0008099013a10ec00f84a9004e13cc00184dd0ea6168429788b9116e201447487db09ae020c31e864b2199026603c801e804f0f242c3805b000600b41de92810a161e8c342867f028a055404e89b9237e456c41488752396184a00fc58700b6157c2d3809300c5000600b809f0b42009c04c87db080216840e7859f005a03741c8801f0952000c34c809f03ba000404d8139130e3a1c73c93151bdd0006000802d01ba0e4400f84a90006217437780b301ba0e442b8809104560a8423d81a48167261c64c4099804e100400b85a1039e167c013802d01ba0e4400f8017013e000c01685a101321f6c02a869902ad026602d80550a3e05aa00fc02d08de0f2402d839f0b0e157c0d780112ae2169c07988c5118e472c41591bd2b5646fc0b780a5028a) (q (ReplayFast.packedGroup 6 0x29dc85688950aba299c38e831b2b7d005e000802f262a010c00b843c808700bc0009315002a06d401681eb0066010c44a851b15b9010e28d8ac880772b045348895262a2b52000c035002a00b40f58033005e07840da800115a62cfc53c90ad112a1574573817700fa0b7a01ac02d03d600cc4838acc806707840178033007600d400b80730879005e01683bb002e03440ae8575002a09cc0214035805e02d40178073005a005428d8add2a122a1a019c03b005a07840178033006a29a201dc03b005e160400a802d03c209cc1dd8001167e29e41d3851b165615d40f5815d002e2bdc068810115ce010e1f080ad02b24d5405d403b802a00b41dd802f0af60d74013808b00e600ec375815d002e059c94080d11b624d34269823102b202ec21e403b83c229cc016801506ba569c017802700e6160402685a7118a52cc570403780060082017c02d0006086a00ac003156e00ec01b803d008600bc23e803d005a000c10d8015008a146c024804b019a147c34f840115f5012eaf18a59031e100452a404994b62c5434f80cc808b00bc23e803d002a000c016821b092e011200ac0032bc616140248015063d012652c827514ad010e1ea8003007e578c576869f031e35c457484010085011e0c5835a808b086c59b8b350a3653e45924015835e0e6c1ea88c5118e234441587f72bba00541fa403f800600b4019821a807b000c013403b83ca00ba01bc1e1005f000c0174035a62a0eec00b80d102ba2b54056820b017608c404a402f94e62adc013802b90de2c6a013c0011671008e52e88511669007602680508003000c0168001043617440104001959a008c000802d0056009c17e802f003a00d401d87e7166e00b410d851b0abe16045928ae1078a00da01dc03505fa009c01680230002007459b802d0436146c2af8581164a2adc1e3803784d2015c2d340358046000401a8a5c803b0fac3e192b9077a089444c8727003900ae001802b006b000c0f0802d005200bc0058563165a160401a8a73009a15742d388d10fee0e6c463891b0f221e3c3bf827f03620f2407d9571290e0c0442d80a90cba205c4308864806b00a401380d9166d00a60148152805f000c01740338a362bba017c02315e100ae01188768053002c0164027805a008c00085fe8047000c01683b12a2200862ff802c803f086c016401d8b3a09da00dc62106b500664458778802f15d4aad4011964a1b3c57040079e6605dc0d8839b06c20b8c050400383de0006008802d000e09cc000805b002e000c06e80230032027425c812d01e6006c0148e511c7253dc6d6401b9ca2394c854804f1c71000e008802d000e000400b858700b6157c07485a7118e246c0018e51075a47ec1da806b1b59000e0018019013a005c2c3805b0abe000407485a7118e20ac008802d000e09cc0de83bd044a00742f480d7072a379400d82df266a12ec0b783df035605140e180b9062e47bc4e788bd085201da00ec0170b0e016c2af800101d2169c463882b118a248c008802d000e446c71c8de5293e00844c082431b5900660008037002300442008011013a000c016800704e6000400b858700b6157c00c80e90b4e231c415891b23f6347c99b888f06f20ed414c81450d8a042cae28e53080e522c32594c5012e1ddc164866b089500660008e51002e161c02d855f000203a42d388c71146001c001802d077a0894940866d003238ac23a8e348033000c01683bd2502001c00b858700b6157c2d388c51246472c008827300020f5cadf810b2236515c38483831bca05bca5a80210a2a10a445e4011805a001c00080170b0e016c2af80110032019c46385a700ea38c200cc02d000e09cc008802300023942008c02d0002005c2c3805b0abe043c2d388c70096000401680071ca209cc022400d9c72146c72040078022001c000801700b6000c006809d097200647288e311ab6115c71c4019805a18d4243857722ae047472981150ede1b743b584610bbe10a4019886f1ab5003600880070002005c2c3805b0006157c0168019001a169c047801e8033161c2af8635032e386400c88c5118e248c41594330d520232008c0070802000c00b80070002016c2af8011032e00fc00081191c8100462af802d29f2066c2b885870b421e840ca81150fb61dac0028de5262a004400cc07b0b4d004646288c7239606e40364005800a1b1437788c3111e222c48c87790c42207a003c001000e03a402d8001002e161c2af85a7001b231446391cb105615f40464007800e000402d80170006157c016800d00220354074805b0006027400080170b0e157c01685a7118a231c8e5882b12364cdc2a9888f028a02e436295c50812394c00c8de505be3ccc0b7850300d9006605681ab017605bc01592df03a203cc05b4011877a080c729400d8002005c02d855f07ae04a2003c001002e161c02d855f021e169c46288c7239620ac003808d24fe384c2918e2c800f005c2c3805b0abe000408785a7118e246c4158003005a001c0cd83ad0f22154c33680b910e5001e2c3855f021e169c4628923118e0ef437582030092065c06484c72866518435484631aa9000600b805b0006157c0168001001a11bc06e8635003200a400384a9003a20dc8e5882b110e46fc952801100ce52241078dca802300442008ec7029a375a00ec3e904e6) (ReplayFast.packedGroup 6 0x12a4a3d8053801a1f142cb84870cfe2c341c48151163500d60108b368067003401981f315e100ce006802f006a00cc59b40358ade0a42019c0330019008e017800d010a2cdc0118af1006707b40108a5c805700ac55b402995e2008e0f9800c804300841e483ef006a0034a7b85bf164a2cd402b8b390b2e4ed457080610bae222430a8b2c804315ac1d6802f00ba00bc1e483ef006a06f40068837111200cc9528b2500a6074c0ea816f01e6008c59c80290b4a084c59a91d3151a051415f8020804720dc1e481bd1112014c0e9816f124e0fbc02d84a10f4a008c55b8709025e2b82014c16f001a47b45708023066e0cec397877922ea1454014933c806700cc029c591163500ce01783c9037a00340e9816f00a62cb4019896716721cbc9af802315c1014e1e481d302de0754006856d09ba00bc01a856b075a254c27985a5017e17140b1888f1052014c0d586c500b216bc9288b3908ba05f4aca40358ad60eb4006803516721f243e68b3515e214cc017805f106e22240078ae105de2a343598b2d0b1a02bca3f8055057e058c592405f801a00d459c87c9166a15ac3e68af10a6600bc1d6805d9056246c2a98791051e433c55140358f16003401a87d300b7015c59294f7005e2bc402d8aa3151a51fc228841315c1016e1da805b129a0d0c4438915156d016e1eb8593219e249c41b84a10f4a515c55b833b072a2b8202bcaf10ad600340198b2d262a2b8402b802f00b220a444389192bba4ff49524059922a52cc55b4057801a00cc596931515c20bbc939805d1796104ca3f40358f422cdc2b583ad001a1f5c59a8057164a00cc596883b094e4c54362803513962b8202bc3ad29ee1b2c01789191236248c034940515c10156a7b802f001a1f243e68b3515e2474c1e49573028a0d9454682bf15c1014e2b584dd0a8615fc27880bf284101461bd821511f5013e027802f0486007a027c061007604e400f404d802a49fc01f404b83d200da00bc025002d01260f18042808f133c2b787830b2a029c06284210aaa198c1598389119a205431283f0806b07cc01a400180024b72012c001004901160008ece8087000461e4041800234ca01fc0011d5900f60008ec080770004702403980023b6a019c3d70b2618544938837135a074c384858e805f00bc56640318ade1f3c2d7402d806252a494e40298c9607c4546402787d227f200ec0011c92001600081f1004a3b74000800503e200a40f18bab1d9e30f40008dcf0bae3814000801d00023ab46e781211b1100761108cbe800b00040f880251dba000400281f11756373ca7b8ec0800b00040f880251dba00040f881e32a3600740148025187a2eac7678dcf1d3a1f6c76f80e5262a1004a798e051d021e9c00286950ed634cc16b8038803b000401481f1004a00cc76e800103c6546c00e8027190633143bf8569073e06bca7d8251007a53cc9ab833507ea457403f81b3283e02f418188870c1e00ec339866f0d9221ec0fe8270804f009c0008cc4804f00040f1951b073e53ec01694f30f4e00ec01f800103c6546c1288c3d073e009c040403f800231a201dc0010d3e329a016c00104a253ec056856909ba37345fa8dc719ca02fc0168f9701c219b41f092bd048e21d445a82a0803b00042b4839f004a026c01d803f1ba63b4461f801d1c1100fe000951b29f600f4a79941f0e1226fc000888f0dfe0d54601403d800237345fa93151b3500ee0008edf0002546ca7d803529e61e9ca0f86950e12243496e40278002522441b8c57011203cc01340398b161e040d7856b07fa09448e5892328ae42a44d694330e32140443f80ab093e0102016c5670efe16340d8846323ae249c495892d10d21fcc41e802c806f00045d540358002373a014c001005207c476d4029800200a401a81f11db900d6017803303e2078c000836723d624843fb92a5187900ce00081f1175500be00081f11b9d00b62c582d50d3e03f423b4029800207c4012402788f23d1a010d4c128fd007e0008cbe803b1634080401780023b7200ac0011b11004e0f6800d80022cc2005c0011dbd000e7248001803e005c2af803d0002004c00a8273000600bc0058983124e20acad580b923ca2a32005c001002600541398003001600341f3801d15c1005e0018016803f00040098015000600e4578401d876a178c79b818b0b521834990400d8002000c0098015007200ca000c003159a000c000802f0a3e146c5928401160100060068017004e2cdc01680150002392c0f28a728003003400b8027166e00bc2c0800115e20f2c02b801c802f000452e400d800600341d9801507b653b4010400d8006005c01e800d005e01cc570400d806a00f400b801f074a157c2c28015005a00bc005800d0ae61baca7c802901c6034c2788145038a0134a2c402995aa4c54534401f8002294a00bc003003e157c00a83e1007a00b401783bd04e6147c0108037005215cca7c92810dd6047433f888b221a0ce445e95f70492005c0238c18806f00b4017851f077a00fc2b992810dd6047433f888b221a0ce470c403580be00ba00fc003003e147c28d8001005a00d45d183bd0ae61bac940811d0cfe222c8868339172100d62908001175d00ce0008876802f0054ad991d52ae100060018037036a0054016802f03c207ac0198035000200ec1e5801714ca))) (q (ReplayFast.packedGroup 5 0x1041fe91cb1e660114411933511610016010804b00060bf400b8001037a15ac00281e3008614cca7b8039007a140c0b7800900760d8400b83a1004500060058001002a001c01280210fb607a400b800303c6010c004803b006e171c01c845100220104a268887009d0006003800103c6010c07e803e80030aa4000800700924c6400540098042009c009804b002e009401380430042000c1e48009005e06f4a7b85bf003a00f401c88110a521cdc3db933d08f2032a004c0070096008400182ef004e010c1e48029001a0024005859328ae42a44d687a702de1c2409782b5002900360038017124e248c0064029800e00a400b4009800e0084001801705de078c9af81e90086011401b83c9001212640b78f31005320dc8e5800d933e0ff41da80408013001c00b81e9006e15ac0f1804326be01142c6802100060f241d082ef05fa00e400684dd017e223c00f86c508363354004402783c6001a011c19f0b2200fa010c1ef000d006e41b804c8027004c0fa4019876a0bcc3708322802315ac1e5881303662224362891b005a1dea006c1f10a3a00f2004c01505ae0102003c00714e6079c0064007801a07cc011800d15e20e6c0038b390b26004c52e8009166a0d9c24b819f0c12107c596816f0e12259c5924009801a004459b87cf00222cdc0098a5d000e2ce43c08af10792008c006800915c20d842f08b2d0032088c59282db0d8a006ca008aa280370d8417187608033004459b8023000e2ce40048ae115e20d842f08b2d002629742c983c902de068c0e9850b11fe20da004c011166e004c52e80071672008c0d88019164a002448884ab06f60de45518b0d05ee0c544148a8d156e472c29f8998803300340088b370ade004c52e80071672008ca4f88292396515c854816f01e600645518a8d00362adca21823b00a2266200dc2d715e10066113811d0ba61cd400d80188023004c52e802115e1001e011800d0b2e001c5968011166a1f242d985ad0e5e07b41698a5d070e51fc0138b3729ee2c942b684cf07e2519c3294027801a1f2416983790b662adc2cb856f0062487408e84a900a500460038b2d15e20f24011800d002629742df8b370f8a47b40238010800f003457883c90046004c52e8007166a16fc1b383450a3a2cdc5708b250f8a214c551947f06422b7c58640078026297400685970046084c3e48ae1088a559c3848b250f7a009c1bc8ab70012001c3bf8b36804700a40198b3900462cd40098a5d0b8e2b840178a8d082600aa019c00d03e607b45788a5d006a003401781f315e200cc2cb8023166a15bc3e283b912aa487437c86f7156e2c9428e8b2d0b5e) (q (ReplayFast.packedGroup 2 0x7a40218037000a00bc04d832b0015004601081e9008600dc002802f002e00940018015003e0b5c04d8041065607041da82171de6013400c8641106e1fb44158ff30a09003601081e9008600dc002802f002e000c000800900760d9401c801f01360cac005801505ae0104867801a8017005c004803b0486) (ReplayFast.packedGroup 1 0x703e2001c0f1801703d200dc2b58005005e008400183a1001200ec1e2800d000200e4007807f26ae222414790cf0081000600f80010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41643 : (runProg 6 (evenMask 217) (s41643,get4 s41643 0) p41643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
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
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h56 h64 h76 h80 h92 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s41643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,Z6414,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4565,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 Z1749 98),Z5251,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2557 113),(R (R Z5694 u56 56) u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3595,Z6658,(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 Z1096 24),(R (R Z4788 u8 8) u20 20),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u98 Z1961 98),(R Z5357 u20 20),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2770,(R (R Z5779 u56 56) u120 120),Z2770,Z2770⟩⟩,⟨⟨(R Z323 u8 8),Z3843,Z7093,(R Z323 u8 8)⟩,⟨Z1311,(R (R (R Z4864 u8 8) u56 56) u120 120),Z1311,Z1311⟩,⟨Z2205,Z5457,Z2205,Z2205⟩,⟨Z2995,Z5980,Z2995,Z2995⟩⟩,⟨⟨(R Z537 u12 12),(R Z4263 u20 20),(R (R Z7711 u64 64) u92 92),(R Z537 u12 12)⟩,⟨(R u93 Z1488 93),Z5138,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),(R (R Z5568 u56 56) u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6156,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3424,(R Z6500 u92 92),(R u65 Z25 65)⟩,⟨Z925,(R (R Z4677 u56 56) u120 120),Z925,Z925⟩,⟨Z1787,(R Z5285 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2605 113),(R Z5717 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3668,Z6684,(R u76 Z187 76)⟩,⟨(R Z1144 u88 88),(R Z4806 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1996,(R Z5388 u20 20),Z1996,Z1996⟩,⟨(R Z2810 u56 56),(R (R Z5812 u56 56) u120 120),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z386,Z3879,Z7312,Z386⟩,⟨(R Z1354 u92 92),(R (R Z4882 u8 8) u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2248 44),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3022,Z6020,Z3022,Z3022⟩⟩,⟨⟨Z564,Z4343,(R Z7811 u64 64),Z564⟩,⟨(R u29 Z1504 29),(R Z5171 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,Z5597,Z2435,Z2435⟩,⟨Z3211,Z6214,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,Z6570,(R u65 Z66 65)⟩,⟨Z970,(R (R Z4719 u56 56) u120 120),Z970,Z970⟩,⟨(R u44 Z1826 44),(R (R Z5307 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2663,(R (R Z5739 u56 56) u120 120),Z2663,Z2663⟩⟩,⟨⟨Z265,Z3741,Z6798,Z265⟩,⟨Z1186,(R Z4827 u8 8),Z1186,Z1186⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5409 u20 20),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u113 Z2939 113),(R (R Z5843 u56 56) u120 120),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4003 u8 8),(R (R Z7521 u64 64) u92 92),(R u65 Z452 65)⟩,⟨Z1381,(R Z5057 u20 20),Z1381,Z1381⟩,⟨(R u109 Z2317 109),Z5521,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3043,(R Z6060 u92 92),Z3043,Z3043⟩⟩,⟨⟨Z689,Z4423,Z689,Z689⟩,⟨Z1552,(R Z5202 u20 20),Z1552,Z1552⟩,⟨(R u49 Z2500 49),Z5616,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3263,Z6274,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3546,Z6606,(R u1 Z104 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4766 u8 8),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z1869 u108 108),(R Z5328 u20 20),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2708 113),Z5759,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,Z3793,(R Z6970 u64 64),Z291⟩,⟨Z1254,(R (R (R Z4845 u8 8) u56 56) u120 120),Z1254,Z1254⟩,⟨(R u44 Z2140 44),Z5434,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2976,(R (R Z5869 u56 56) u120 120),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z500 76),(R Z4047 u8 8),Z7559,(R u76 Z500 76)⟩,⟨Z1414,Z5096,Z1414,Z1414⟩,⟨(R u45 Z2334 45),Z5541,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u44 Z3066 44),Z6106,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4505,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1590 93),Z5229,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z5657,Z2522,Z2522⟩,⟨Z3317,Z6370,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3373,Z6426,(R u1 Z8 1)⟩,⟨Z900,Z4583,Z900,Z900⟩,⟨(R u98 Z1753 98),Z5256,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2577 49),Z5701,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z173,Z3615,Z6666,Z173⟩,⟨(R u24 Z1107 24),(R (R Z4793 u8 8) u20 20),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u98 Z1967 98),(R Z5361 u20 20),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2780,Z5787,Z2780,Z2780⟩⟩,⟨⟨Z340,Z3850,Z7165,Z340⟩,⟨Z1323,(R (R Z4868 u8 8) u103 103),Z1323,Z1323⟩,⟨Z2233,Z5462,Z2233,Z2233⟩,⟨Z2999,Z5995,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z543 76),(R Z4273 u20 20),(R (R Z7729 u64 64) u92 92),(R u76 Z543 76)⟩,⟨(R u93 Z1492 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2393 45),(R (R Z5577 u56 56) u120 120),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6168 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,(R Z6512 u92 92),(R u65 Z31 65)⟩,⟨Z932,Z4691,Z932,Z932⟩,⟨Z1799,(R Z5290 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2615 113),Z5723,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3684,Z6694,(R u1 Z206 1)⟩,⟨Z1148,(R Z4812 u8 8),Z1148,Z1148⟩,⟨Z2030,(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),Z2030,Z2030⟩,⟨(R Z2835 u120 120),(R (R (R Z5824 u56 56) u103 103) u120 120),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 Z394 80),Z3883,(R (R Z7352 u64 64) u92 92),(R u80 Z394 80)⟩,⟨Z1358,(R Z4887 u8 8),Z1358,Z1358⟩,⟨(R u44 Z2263 44),Z5492,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3028,(R Z6025 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4374,Z7835,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1508 29),(R (R Z5179 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2469,Z5602,Z2469,Z2469⟩,⟨Z3237,(R Z6230 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3495,Z6582,(R u98 (R u65 Z70 65) 98)⟩,⟨Z980,(R Z4751 u8 8),Z980,Z980⟩,⟨(R u44 Z1836 44),Z5312,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2670,(R (R Z5743 u56 56) u120 120),Z2670,Z2670⟩⟩,⟨⟨Z272,Z3760,(R Z6855 u64 64),Z272⟩,⟨Z1193,(R Z4831 u8 8),Z1193,Z1193⟩,⟨(R u45 Z2084 45),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2953,(R (R Z5849 u56 56) u120 120),Z2953,Z2953⟩⟩,⟨⟨Z476,(R (R Z4018 u8 8) u103 103),Z7535,Z476⟩,⟨Z1400,(R Z5075 u20 20),Z1400,Z1400⟩,⟨(R u109 Z2321 109),Z5527,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3047,Z6078,Z3047,Z3047⟩⟩,⟨⟨(R u80 Z708 80),Z4447,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1556 29),Z5210,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3296,Z6284,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3559,Z6612,(R u65 Z118 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4773 u8 8),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z1906 109),(R Z5335 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),(R Z5763 u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z295,Z3799,Z7029,Z295⟩,⟨(R u29 Z1266 29),(R Z4849 u8 8),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u98 Z2171 98),Z5441,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2983,Z5938,Z2983,Z2983⟩⟩,⟨⟨Z504,Z4211,(R Z7604 u64 64),Z504⟩,⟨(R (R Z1437 u12 12) u20 20),Z5101,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2338 45),Z5545,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3079,Z6115,Z3079,Z3079⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4523 u103 103),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1594 93),Z5234,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),Z5662,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3321,Z6380,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3384,Z6434,(R u1 Z14 1)⟩,⟨(R Z905 u20 20),Z4619,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z5264 u56 56) u120 120),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2587 49),Z5708,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3620,(R Z6672 u64 64),(R u76 Z178 76)⟩,⟨Z1114,(R (R Z4797 u8 8) u20 20),Z1114,Z1114⟩,⟨Z1978,(R Z5370 u20 20),Z1978,Z1978⟩,⟨(R Z2784 u120 120),(R (R (R Z5792 u56 56) u103 103) u120 120),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z349 u103 103),Z3857,(R (R Z7247 u64 64) u92 92),(R Z349 u103 103)⟩,⟨Z1330,(R Z4874 u8 8),Z1330,Z1330⟩,⟨(R Z2237 u108 108),Z5467,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3009,Z6006,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z547 76),(R Z4302 u20 20),Z7789,(R u76 Z547 76)⟩,⟨(R u93 Z1496 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2397 45),(R (R Z5583 u56 56) u120 120),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3182 u64 64),Z6182,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R Z6520 u92 92),(R u1 Z37 1)⟩,⟨(R Z957 u20 20),Z4702,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5295,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2628,(R (R (R Z5728 u56 56) u103 103) u120 120),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3725,(R Z6707 u64 64),(R u65 Z227 65)⟩,⟨(R u24 Z1154 24),(R (R Z4818 u8 8) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2041,(R Z5397 u20 20),Z2041,Z2041⟩,⟨(R Z2839 u103 103),(R Z5831 u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3985 u8 8) u20 20),(R Z7396 u64 64),(R u1 Z408 1)⟩,⟨Z1363,(R (R (R Z4894 u8 8) u56 56) u120 120),Z1363,Z1363⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5498,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3032,Z6030,Z3032,Z3032⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4401,Z7846,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z5188 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),Z5606,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3245,Z6242,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3503,Z6590,(R u1 Z90 1)⟩,⟨Z985,(R Z4756 u8 8),Z985,Z985⟩,⟨(R u98 Z1847 98),(R Z5317 u20 20),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2677 u120 120),(R (R Z5748 u56 56) u120 120),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z281,Z3764,(R Z6877 u64 64),Z281⟩,⟨(R Z1198 u88 88),(R Z4836 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5417 u20 20),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2964,Z5856,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z486 76),(R Z4030 u8 8),Z7540,(R u76 Z486 76)⟩,⟨Z1404,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1404,Z1404⟩,⟨(R u109 Z2325 109),Z5532,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3051,Z6086,Z3051,Z3051⟩⟩,⟨⟨(R Z746 u16 16),Z4461,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1566 29),Z5216,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),Z5644,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3303,(R Z6292 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,Z6623,(R u65 Z128 65)⟩,⟨Z1065,(R Z4777 u8 8),Z1065,Z1065⟩,⟨Z1927,(R Z5340 u20 20),Z1927,Z1927⟩,⟨Z2743,(R Z5767 u103 103),Z2743,Z2743⟩⟩,⟨⟨Z299,Z3816,Z7054,Z299⟩,⟨(R u93 Z1286 93),(R (R (R Z4855 u8 8) u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2185 u108 108),Z5447,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2987,Z5960,Z2987,Z2987⟩⟩,⟨⟨Z524,Z4246,(R Z7629 u64 64),Z524⟩,⟨(R u29 Z1469 29),Z5113,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2360 109),(R Z5551 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3099 u108 108),(R Z6128 u92 92),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4538 u56 56) u120 120),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u24 Z1611 24),Z5240,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2549 113),Z5669,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3327,Z6388,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,(R Z6446 u64 64),(R u65 Z20 65)⟩,⟨Z921,(R (R Z4657 u56 56) u120 120),Z921,Z921⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z5273 u56 56) u120 120),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2591 49),(R (R Z5713 u56 56) u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3647,Z6680,(R u76 Z182 76)⟩,⟨Z1139,(R Z4802 u8 8),Z1139,Z1139⟩,⟨Z1984,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1984,Z1984⟩,⟨Z2803,Z5800,Z2803,Z2803⟩⟩,⟨⟨Z380,Z3873,(R Z7291 u64 64),Z380⟩,⟨Z1343,(R (R Z4878 u8 8) u103 103),Z1343,Z1343⟩,⟨Z2241,Z5474,Z2241,Z2241⟩,⟨Z3016,Z6012,Z3016,Z3016⟩⟩,⟨⟨Z554,Z4319,Z7805,Z554⟩,⟨Z1500,(R (R Z5161 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2420 109),Z5592,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3206,Z6200,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R Z6528 u92 92),(R u1 Z43 1)⟩,⟨Z962,(R (R Z4713 u56 56) u120 120),Z962,Z962⟩,⟨(R (R Z1817 u97 97) u103 103),Z5300,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2652 u20 20),(R (R Z5734 u56 56) u120 120),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z247,Z3732,(R Z6730 u64 64),Z247⟩,⟨Z1161,(R Z4823 u8 8),Z1161,Z1161⟩,⟨Z2069,(R Z5405 u20 20),Z2069,Z2069⟩,⟨(R u113 Z2927 113),(R Z5835 u103 103),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3991 u8 8),(R Z7500 u64 64),(R u65 Z434 65)⟩,⟨Z1369,(R (R (R Z4900 u8 8) u56 56) u120 120),Z1369,Z1369⟩,⟨(R u109 Z2313 109),(R (R Z5505 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3037,Z6048,Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4410,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5193 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2496 49),Z5611,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3258,Z6260,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3519,Z6596,(R u1 Z100 1)⟩,⟨Z1019,(R (R Z4760 u8 8) u103 103),Z1019,Z1019⟩,⟨Z1854,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1854,Z1854⟩,⟨(R u49 Z2682 49),Z5752,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z3771,Z6950,Z286⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R Z4840 u8 8),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R u109 Z2128 109),(R (R Z5427 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2970,Z5861,Z2970,Z2970⟩⟩,⟨⟨(R u76 Z496 76),(R Z4038 u8 8),Z7544,(R u76 Z496 76)⟩,⟨(R Z1409 u92 92),Z5090,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2330 45),Z5536,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3056,Z6095,Z3056,Z3056⟩⟩,⟨⟨(R u80 Z755 80),Z4474,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1580 93),Z5224,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R (R Z5649 u56 56) u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3313,Z6366,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z141,Z3586,(R Z6627 u64 64),Z141⟩,⟨(R u93 Z1082 93),(R Z4783 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1951 98),(R Z5349 u20 20),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2756 u56 56),(R (R Z5775 u56 56) u120 120),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z317,Z3824,Z7087,Z317⟩,⟨(R u93 Z1299 93),(R Z4859 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2197 44),Z5453,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2991,Z5968,Z2991,Z2991⟩⟩,⟨⟨(R Z533 u12 12),(R Z4257 u20 20),(R Z7706 u92 92),(R Z533 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),(R Z5560 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3103 u92 92) u108 108),Z6146,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4551,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5244,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2553 113),(R Z5682 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3341,Z6396,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,Z6416,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4567,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 Z1750 98),Z5253,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z5695,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3596,Z6660,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1098 24),(R (R Z4789 u8 8) u20 20),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u98 Z1962 98),(R Z5358 u20 20),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2777,(R (R Z5783 u56 56) u120 120),Z2777,Z2777⟩⟩,⟨⟨Z329,Z3845,(R Z7106 u64 64),Z329⟩,⟨Z1317,(R Z4865 u8 8),Z1317,Z1317⟩,⟨Z2209,Z5458,Z2209,Z2209⟩,⟨Z2996,(R Z5986 u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z539 76),(R Z4265 u20 20),(R (R Z7722 u64 64) u92 92),(R u76 Z539 76)⟩,⟨(R u93 Z1489 93),(R Z5140 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2384 45),Z5572,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6162,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3427,(R Z6502 u92 92),(R u65 Z26 65)⟩,⟨Z926,(R (R Z4679 u56 56) u120 120),Z926,Z926⟩,⟨Z1788,(R Z5286 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2612 113),Z5718,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z190,Z3672,(R Z6686 u64 64),Z190⟩,⟨(R Z1145 u88 88),(R (R (R Z4809 u8 8) u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1999,(R Z5389 u20 20),Z1999,Z1999⟩,⟨Z2828,(R (R Z5813 u56 56) u120 120),Z2828,Z2828⟩⟩,⟨⟨(R u80 Z388 80),Z3880,Z7314,(R u80 Z388 80)⟩,⟨(R Z1355 u92 92),(R Z4883 u8 8),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2253 44),(R Z5485 u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3023,Z6022,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4353 u56 56) u120 120),(R Z7814 u64 64),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1505 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u44 Z2440 44),Z5598,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3232 u64 64),Z6218,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,Z6572,(R u65 Z67 65)⟩,⟨Z971,Z4727,Z971,Z971⟩,⟨(R u44 Z1827 44),(R (R Z5308 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2664,Z5740,Z2664,Z2664⟩⟩,⟨⟨Z267,Z3756,(R Z6805 u64 64),Z267⟩,⟨Z1187,(R Z4828 u8 8),Z1187,Z1187⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5410 u20 20),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2942,Z5846,Z2942,Z2942⟩⟩,⟨⟨Z455,(R Z4009 u8 8),Z7531,Z455⟩,⟨Z1382,Z5059,Z1382,Z1382⟩,⟨(R u109 Z2318 109),Z5522,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3044,Z6066,Z3044,Z3044⟩⟩,⟨⟨(R Z693 u16 16),Z4427,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1553,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2501 49),(R Z5617 u103 103),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3291,Z6276,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,Z6608,(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),(R Z4767 u8 8),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5330 u20 20),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),Z5760,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z3794,(R (R Z6991 u64 64) u92 92),Z292⟩,⟨(R u29 Z1255 29),(R Z4846 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2149 44),Z5436,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2978,(R (R Z5870 u56 56) u120 120),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4174 u56 56) u120 120),(R Z7560 u64 64),(R u76 Z501 76)⟩,⟨Z1417,(R (R Z5098 u56 56) u120 120),Z1417,Z1417⟩,⟨(R u45 Z2335 45),Z5542,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3067,Z6108,Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4507,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1591 93),Z5230,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),Z5658,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3318,Z6371,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,Z6428,(R u1 Z9 1)⟩,⟨Z901,Z4587,Z901,Z901⟩,⟨(R u98 Z1755 98),Z5257,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2578 49),(R (R Z5702 u56 56) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z174,Z3616,Z6667,Z174⟩,⟨(R u24 Z1108 24),(R (R Z4794 u8 8) u20 20),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u98 Z1968 98),(R Z5362 u20 20),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2781 u120 120),Z5788,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z343,Z3854,(R Z7169 u64 64),Z343⟩,⟨Z1327,(R Z4869 u8 8),Z1327,Z1327⟩,⟨Z2234,Z5463,Z2234,Z2234⟩,⟨Z3000,Z5996,Z3000,Z3000⟩⟩,⟨⟨(R u76 Z544 76),(R Z4275 u20 20),(R (R Z7731 u64 64) u92 92),(R u76 Z544 76)⟩,⟨(R u93 Z1493 93),Z5145,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z5578,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3158,Z6172,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3452,(R Z6514 u92 92),(R (R u65 Z34 65) u97 97)⟩,⟨Z933,(R (R Z4693 u56 56) u120 120),Z933,Z933⟩,⟨Z1800,(R Z5291 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2616 113),Z5724,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3689,Z6696,(R u1 Z207 1)⟩,⟨(R u24 Z1149 24),(R Z4814 u8 8),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2031,(R (R Z5394 u20 20) u103 103),Z2031,Z2031⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z5827 u103 103),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z397 80),Z3884,(R Z7369 u64 64),(R u80 Z397 80)⟩,⟨(R Z1359 u92 92),(R Z4888 u8 8),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5493,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3029,(R Z6026 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4377,(R Z7841 u64 64),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1509 29),(R (R Z5183 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2471 80),Z5603,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3242,(R Z6232 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3498,Z6584,(R u98 (R u65 Z71 65) 98)⟩,⟨Z981,(R Z4753 u8 8),Z981,Z981⟩,⟨Z1837,(R Z5313 u20 20),Z1837,Z1837⟩,⟨Z2674,Z5744,Z2674,Z2674⟩⟩,⟨⟨(R Z273 u8 8),Z3761,(R Z6862 u64 64),(R Z273 u8 8)⟩,⟨(R Z1195 u88 88),(R Z4833 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2089 45),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2958,Z5851,Z2958,Z2958⟩⟩,⟨⟨Z477,(R Z4023 u8 8),Z7536,Z477⟩,⟨Z1401,(R Z5076 u20 20),Z1401,Z1401⟩,⟨(R u109 Z2322 109),(R (R Z5528 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3048,Z6080,Z3048,Z3048⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4454 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1557 29),Z5212,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),(R (R Z5634 u56 56) u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3297,Z6286,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,Z6614,(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),(R Z4774 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,(R (R (R Z5764 u56 56) u103 103) u120 120),Z2731,Z2731⟩⟩,⟨⟨Z296,Z3800,(R Z7030 u64 64),Z296⟩,⟨(R u29 Z1267 29),(R Z4850 u8 8),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u98 Z2179 98),Z5442,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2984,Z5954,Z2984,Z2984⟩⟩,⟨⟨Z505,(R Z4222 u103 103),(R Z7611 u64 64),Z505⟩,⟨(R (R Z1438 u12 12) u20 20),Z5104,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2339 45),(R (R Z5547 u56 56) u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3080,Z6118,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4527,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1595 93),Z5235,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),(R Z5664 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3323,Z6382,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,Z6436,(R u1 Z16 1)⟩,⟨(R Z906 u20 20),(R Z4641 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5265,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2588 49),(R Z5709 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z179,Z3642,Z6674,Z179⟩,⟨Z1127,(R (R Z4798 u8 8) u20 20),Z1127,Z1127⟩,⟨Z1980,(R (R Z5374 u20 20) u103 103),Z1980,Z1980⟩,⟨(R Z2786 u120 120),(R Z5793 u103 103),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z350 u103 103),Z3861,(R Z7264 u64 64),(R Z350 u103 103)⟩,⟨Z1332,(R Z4875 u8 8),Z1332,Z1332⟩,⟨(R Z2238 u108 108),(R (R Z5469 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3011,Z6007,Z3011,Z3011⟩⟩,⟨⟨(R u76 Z548 76),(R Z4306 u20 20),(R Z7790 u64 64),(R u76 Z548 76)⟩,⟨(R u93 Z1497 93),Z5154,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),Z5584,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3195,Z6184,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,(R Z6522 u92 92),(R u1 Z38 1)⟩,⟨(R Z958 u20 20),Z4706,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5296,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R Z2649 u56 56),(R Z5730 u103 103),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3726,(R Z6708 u64 64),(R u65 Z232 65)⟩,⟨(R u24 Z1155 24),(R Z4819 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R (R Z5399 u20 20) u56 56) u120 120),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2893,(R (R (R Z5832 u56 56) u103 103) u120 120),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3986 u8 8) u20 20),(R Z7490 u92 92),(R u1 Z414 1)⟩,⟨Z1365,(R Z4895 u8 8),Z1365,Z1365⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z5499 u56 56) u120 120),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3033,Z6034,Z3033,Z3033⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4402,(R Z7847 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1530 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2492 49),Z5607,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3254,Z6244,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,Z6592,(R u1 Z91 1)⟩,⟨Z986,(R Z4757 u8 8),Z986,Z986⟩,⟨(R u98 Z1848 98),(R Z5318 u20 20),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2678,(R (R Z5749 u56 56) u120 120),Z2678,Z2678⟩⟩,⟨⟨Z282,Z3765,(R Z6882 u64 64),Z282⟩,⟨(R Z1199 u88 88),(R Z4837 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2116 109),Z5418,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,(R (R Z5857 u56 56) u120 120),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4033 u8 8) u56 56) u120 120),Z7541,(R u76 Z488 76)⟩,⟨Z1406,(R Z5085 u20 20),Z1406,Z1406⟩,⟨(R u109 Z2326 109),Z5533,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3052,Z6088,Z3052,Z3052⟩⟩,⟨⟨(R Z747 u16 16),Z4463,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z5646,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3309,Z6350,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3581,Z6624,(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4780 u8 8) u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R Z5342 u20 20),Z1940,Z1940⟩,⟨Z2751,(R (R Z5770 u56 56) u120 120),Z2751,Z2751⟩⟩,⟨⟨Z300,Z3820,Z7082,Z300⟩,⟨(R u93 Z1287 93),(R Z4856 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,(R (R Z5450 u56 56) u120 120),Z2189,Z2189⟩,⟨Z2988,Z5962,Z2988,Z2988⟩⟩,⟨⟨Z525,Z4250,(R Z7631 u64 64),Z525⟩,⟨(R u29 Z1473 29),(R (R Z5123 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),(R (R Z5555 u56 56) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3100 u92 92),Z6134,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4539 u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u24 Z1617 24),Z5241,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2550 113),Z5671,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3335,Z6390,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R Z6447 u64 64),(R u65 Z21 65)⟩,⟨Z922,(R (R Z4659 u56 56) u120 120),Z922,Z922⟩,⟨Z1765,Z5274,Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z5714,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3649,Z6681,(R u76 Z184 76)⟩,⟨Z1140,(R Z4803 u8 8),Z1140,Z1140⟩,⟨Z1987,(R Z5379 u20 20),Z1987,Z1987⟩,⟨Z2804,(R (R Z5803 u56 56) u120 120),Z2804,Z2804⟩⟩,⟨⟨(R u80 Z381 80),Z3874,Z7307,(R u80 Z381 80)⟩,⟨Z1350,(R (R (R (R Z4879 u8 8) u56 56) u103 103) u120 120),Z1350,Z1350⟩,⟨(R u44 Z2243 44),(R (R Z5477 u56 56) u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3017,Z6014,Z3017,Z3017⟩⟩,⟨⟨Z555,Z4331,Z7806,Z555⟩,⟨(R u29 Z1501 29),Z5162,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z5593,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3207,Z6202,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R (R Z6530 u64 64) u92 92),(R u65 Z62 65)⟩,⟨Z967,(R (R Z4714 u56 56) u120 120),Z967,Z967⟩,⟨Z1818,Z5302,Z1818,Z1818⟩,⟨(R (R Z2653 u20 20) u56 56),Z5735,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z255,Z3733,(R Z6747 u64 64),Z255⟩,⟨Z1164,(R Z4824 u8 8),Z1164,Z1164⟩,⟨Z2071,(R Z5406 u20 20),Z2071,Z2071⟩,⟨(R u113 Z2928 113),(R (R Z5839 u56 56) u120 120),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3994 u8 8),(R Z7513 u92 92),(R u65 Z440 65)⟩,⟨Z1370,(R Z4901 u8 8),Z1370,Z1370⟩,⟨(R u109 Z2314 109),Z5506,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3038,Z6050,Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4413,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),(R Z5194 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2497 49),(R (R Z5613 u56 56) u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3259,Z6262,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,(R Z6598 u64 64),(R u1 Z101 1)⟩,⟨Z1025,(R Z4761 u8 8),Z1025,Z1025⟩,⟨(R u98 Z1856 98),(R Z5324 u20 20),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2687 49),(R Z5753 u103 103),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z287,Z3773,Z6951,Z287⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R Z4841 u8 8) u103 103),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R Z2133 u97 97),Z5429,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2972,(R (R Z5863 u56 56) u120 120),Z2972,Z2972⟩⟩,⟨⟨(R u76 Z497 76),(R Z4039 u8 8),(R Z7545 u64 64),(R u76 Z497 76)⟩,⟨(R Z1410 u92 92),Z5092,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2331 45),(R (R Z5538 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u44 Z3060 44),Z6096,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 Z758 80),Z4487,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1581 93),Z5225,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z5652,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3314 u120 120),Z6367,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3589,(R Z6628 u64 64),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1083 93),(R (R Z4784 u8 8) u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1956 98),(R Z5350 u20 20),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2757 u56 56),Z5776,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z318,Z3825,Z7089,Z318⟩,⟨Z1304,(R (R Z4860 u8 8) u103 103),Z1304,Z1304⟩,⟨(R u44 Z2198 44),Z5454,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2992,Z5974,Z2992,Z2992⟩⟩,⟨⟨(R Z534 u12 12),(R Z4258 u20 20),(R Z7708 u92 92),(R Z534 u12 12)⟩,⟨(R u93 Z1485 93),Z5135,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),(R Z5561 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3104 u92 92) u108 108),Z6148,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4557 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5245,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3351,(R Z6398 u64 64),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,Z6418,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4573 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1751 98),(R (R Z5254 u56 56) u120 120),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2575,(R (R Z5698 u56 56) u120 120),Z2575,Z2575⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3613,Z6662,(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1099 24),(R (R (R Z4791 u8 8) u20 20) u103 103),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u98 Z1963 98),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2778,(R (R Z5784 u56 56) u120 120),Z2778,Z2778⟩⟩,⟨⟨Z332,Z3847,(R (R Z7127 u64 64) u92 92),Z332⟩,⟨Z1321,(R Z4866 u8 8),Z1321,Z1321⟩,⟨Z2229,(R (R Z5460 u56 56) u120 120),Z2229,Z2229⟩,⟨Z2997,(R Z5988 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z541 76),(R Z4266 u20 20),(R Z7725 u92 92),(R u76 Z541 76)⟩,⟨(R u93 Z1490 93),Z5141,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R (R Z5573 u56 56) u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6164,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3428,(R Z6504 u92 92),(R u65 Z28 65)⟩,⟨Z927,Z4683,Z927,Z927⟩,⟨Z1789,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2613 113),(R (R Z5721 u56 56) u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3675,(R Z6688 u64 64),(R u1 Z195 1)⟩,⟨Z1146,(R Z4810 u8 8),Z1146,Z1146⟩,⟨Z2001,(R (R Z5391 u20 20) u103 103),Z2001,Z2001⟩,⟨Z2831,(R (R (R Z5819 u56 56) u103 103) u120 120),Z2831,Z2831⟩⟩,⟨⟨(R u80 Z390 80),Z3881,Z7318,(R u80 Z390 80)⟩,⟨(R Z1356 u92 92),(R (R (R Z4885 u8 8) u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2254 44),(R (R Z5490 u56 56) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3024,Z6023,Z3024,Z3024⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4354 u56 56) u120 120),(R Z7816 u64 64),(R u76 Z593 76)⟩,⟨(R u29 Z1506 29),Z5176,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u44 Z2446 44),Z5599,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R Z3234 u64 64),Z6224,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3491,Z6578,(R u98 (R u65 Z68 65) 98)⟩,⟨Z972,Z4729,Z972,Z972⟩,⟨Z1828,(R (R Z5309 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2668,Z5741,Z2668,Z2668⟩⟩,⟨⟨(R Z269 u8 8),Z3758,(R Z6817 u64 64),(R Z269 u8 8)⟩,⟨Z1190,(R Z4829 u8 8),Z1190,Z1190⟩,⟨(R Z2082 u120 120),(R Z5411 u20 20),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2946,(R (R Z5847 u56 56) u120 120),Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z4011 u8 8),Z7533,Z459⟩,⟨Z1383,(R (R Z5069 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u109 Z2319 109),(R Z5524 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3045,Z6068,Z3045,Z3045⟩⟩,⟨⟨(R Z694 u16 16),Z4429,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5207 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2502 49),(R (R Z5621 u56 56) u120 120),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3293,Z6278,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,Z6610,(R u65 Z116 65)⟩,⟨(R Z1039 u92 92),(R Z4771 u8 8),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1894,(R (R Z5332 u20 20) u103 103),Z1894,Z1894⟩,⟨(R u113 Z2714 113),(R Z5761 u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z293,Z3795,(R Z7008 u64 64),Z293⟩,⟨(R u29 Z1260 29),(R Z4847 u8 8),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u44 Z2152 44),Z5438,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2979,(R (R Z5871 u56 56) u120 120),Z2979,Z2979⟩⟩,⟨⟨Z502,(R (R Z4175 u56 56) u120 120),Z7561,Z502⟩,⟨Z1420,Z5099,Z1420,Z1420⟩,⟨(R u45 Z2336 45),(R Z5543 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u44 Z3068 44),Z6113,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4519,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),(R (R Z5659 u56 56) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,Z6372,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3378,Z6430,(R u1 Z11 1)⟩,⟨Z902,Z4602,Z902,Z902⟩,⟨(R u98 Z1756 98),Z5258,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2579 49),(R (R Z5703 u56 56) u120 120),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3618,Z6668,(R u76 Z175 76)⟩,⟨(R u24 Z1109 24),(R (R (R (R Z4795 u8 8) u20 20) u56 56) u120 120),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u98 Z1969 98),(R Z5368 u20 20),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2782 u120 120),(R Z5789 u103 103),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z347,Z3855,Z7206,Z347⟩,⟨Z1328,(R (R (R Z4872 u8 8) u56 56) u120 120),Z1328,Z1328⟩,⟨Z2235,Z5464,Z2235,Z2235⟩,⟨Z3005,Z5998,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z545 76),(R Z4278 u20 20),(R (R Z7732 u64 64) u92 92),(R u76 Z545 76)⟩,⟨(R u93 Z1494 93),Z5146,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),(R (R Z5581 u56 56) u120 120),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3179 u64 64),Z6178,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3454,(R Z6516 u92 92),Z35⟩,⟨Z934,(R (R Z4694 u56 56) u120 120),Z934,Z934⟩,⟨Z1801,Z5292,Z1801,Z1801⟩,⟨(R u113 Z2617 113),(R Z5725 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3690,(R Z6698 u64 64),(R u1 Z213 1)⟩,⟨(R u24 Z1151 24),(R Z4815 u8 8),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2032,(R (R Z5395 u20 20) u103 103),Z2032,Z2032⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R (R Z5828 u56 56) u103 103) u120 120),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z402 u88 88),Z3885,(R Z7376 u64 64),(R Z402 u88 88)⟩,⟨Z1360,(R (R (R Z4890 u8 8) u56 56) u120 120),Z1360,Z1360⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z5495 u56 56) u120 120),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3030,(R Z6027 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z618,Z4381,(R Z7842 u64 64),Z618⟩,⟨(R u29 Z1510 29),Z5186,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2481 80),(R (R Z5604 u56 56) u120 120),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3243,Z6238,Z3243,Z3243⟩⟩⟩,⟨⟨⟨Z88,Z3500,Z6586,Z88⟩,⟨Z983,(R Z4754 u8 8),Z983,Z983⟩,⟨(R u44 Z1838 44),(R Z5314 u20 20),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2675 u120 120),Z5746,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z276,Z3762,(R Z6873 u64 64),Z276⟩,⟨(R Z1196 u88 88),(R (R (R Z4834 u8 8) u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2090 45),(R Z5415 u20 20),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2959,Z5852,Z2959,Z2959⟩⟩,⟨⟨Z478,(R Z4026 u8 8),Z7537,Z478⟩,⟨Z1402,(R Z5082 u20 20),Z1402,Z1402⟩,⟨(R u109 Z2323 109),Z5529,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3049,Z6082,Z3049,Z3049⟩⟩,⟨⟨Z722,(R (R Z4455 u56 56) u120 120),Z722,Z722⟩,⟨(R u29 Z1564 29),Z5213,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z5638,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3300,Z6288,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,Z6616,(R u65 Z126 65)⟩,⟨(R u29 Z1050 29),(R Z4775 u8 8),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z5338 u20 20),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2734,(R Z5765 u103 103),Z2734,Z2734⟩⟩,⟨⟨Z297,Z3811,(R Z7035 u64 64),Z297⟩,⟨Z1278,(R (R Z4851 u8 8) u103 103),Z1278,Z1278⟩,⟨(R u98 Z2180 98),Z5443,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2985,Z5956,Z2985,Z2985⟩⟩,⟨⟨Z510,(R (R Z4238 u56 56) u120 120),Z7625,Z510⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5107 u103 103),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2356 109),Z5549,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3083,Z6120,Z3083,Z3083⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4529,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1604,Z5238,Z1604,Z1604⟩,⟨(R u49 Z2531 49),Z5666,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3324,Z6384,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3390,Z6442,(R u1 Z18 1)⟩,⟨(R Z907 u20 20),(R Z4643 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5267,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2589 49),Z5710,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z180,Z3644,Z6676,Z180⟩,⟨Z1128,(R Z4799 u8 8),Z1128,Z1128⟩,⟨Z1981,(R Z5375 u20 20),Z1981,Z1981⟩,⟨Z2787,(R Z5794 u103 103),Z2787,Z2787⟩⟩,⟨⟨(R Z351 u103 103),Z3866,(R Z7271 u64 64),(R Z351 u103 103)⟩,⟨Z1341,(R (R Z4876 u8 8) u103 103),Z1341,Z1341⟩,⟨(R Z2239 u108 108),Z5470,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3012,Z6008,Z3012,Z3012⟩⟩,⟨⟨Z550,(R Z4310 u20 20),(R Z7793 u64 64),Z550⟩,⟨(R u93 Z1498 93),Z5155,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z5587,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3196,(R Z6192 u92 92),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R Z6524 u92 92),(R u1 Z40 1)⟩,⟨(R Z959 u20 20),(R (R Z4709 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5297,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z5731 u103 103),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3729,(R Z6711 u64 64),(R u65 Z233 65)⟩,⟨(R u24 Z1158 24),(R Z4820 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5402 u20 20),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u49 Z2895 49),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z3987 u8 8) u20 20),Z7492,(R u1 Z420 1)⟩,⟨Z1366,(R (R (R Z4898 u8 8) u56 56) u120 120),Z1366,Z1366⟩,⟨(R u45 Z2297 45),(R (R Z5503 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3034,Z6038,Z3034,Z3034⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4405 u56 56) u120 120),(R Z7848 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),Z5190,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2493 49),Z5608,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3255,(R Z6252 u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,Z6594,(R u1 Z92 1)⟩,⟨Z988,(R Z4758 u8 8),Z988,Z988⟩,⟨Z1850,(R Z5321 u20 20),Z1850,Z1850⟩,⟨(R Z2679 u120 120),Z5750,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z283,Z3767,Z6887,Z283⟩,⟨Z1200,(R Z4838 u8 8),Z1200,Z1200⟩,⟨(R u109 Z2121 109),(R Z5423 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2967,(R (R Z5858 u56 56) u120 120),Z2967,Z2967⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4034 u8 8) u56 56) u120 120),Z7542,(R u76 Z489 76)⟩,⟨(R Z1407 u92 92),(R Z5086 u20 20),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2328 109),(R Z5534 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3054,Z6090,Z3054,Z3054⟩⟩,⟨⟨(R Z748 u16 16),Z4467,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1568 29),Z5219,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),(R (R Z5647 u56 56) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3311 u120 120),(R Z6358 u92 92),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3582,(R Z6625 u64 64),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R Z4781 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1945 u34 34),(R Z5347 u20 20),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2752,Z5771,Z2752,Z2752⟩⟩,⟨⟨Z314,Z3822,(R Z7084 u92 92),Z314⟩,⟨(R u93 Z1292 93),(R Z4857 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2191 44),Z5451,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2989,Z5964,Z2989,Z2989⟩⟩,⟨⟨Z529,(R Z4254 u20 20),(R Z7632 u64 64),Z529⟩,⟨(R u29 Z1476 29),Z5127,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),Z5557,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z6136,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u80 Z827 80),Z4543,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5242,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R Z5676 u56 56) u120 120),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3337,Z6392,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R Z6448 u64 64),(R u65 Z22 65)⟩,⟨Z923,Z4663,Z923,Z923⟩,⟨Z1770,(R (R Z5281 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2603 113),Z5715,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3651,Z6682,(R u76 Z185 76)⟩,⟨(R Z1142 u88 88),(R Z4804 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1990,(R Z5380 u20 20),Z1990,Z1990⟩,⟨Z2805,(R (R Z5807 u56 56) u120 120),Z2805,Z2805⟩⟩,⟨⟨Z383,Z3875,(R Z7309 u92 92),Z383⟩,⟨Z1351,(R (R Z4880 u8 8) u103 103),Z1351,Z1351⟩,⟨(R u44 Z2245 44),Z5478,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3018,Z6016,Z3018,Z3018⟩⟩,⟨⟨Z557,Z4334,(R Z7807 u64 64),Z557⟩,⟨(R u29 Z1502 29),Z5163,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),(R (R Z5594 u56 56) u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3208,Z6210,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3465,(R (R Z6531 u64 64) u92 92),(R u65 Z64 65)⟩,⟨Z968,(R (R Z4715 u56 56) u120 120),Z968,Z968⟩,⟨(R u44 Z1823 44),(R (R Z5303 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2654 u20 20) u56 56),Z5736,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z256,Z3735,(R Z6763 u64 64),Z256⟩,⟨Z1165,(R Z4825 u8 8),Z1165,Z1165⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5407 u20 20),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2933 113),Z5841,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3998 u8 8),(R Z7514 u92 92),(R u65 Z446 65)⟩,⟨Z1376,(R Z4902 u8 8),Z1376,Z1376⟩,⟨(R u109 Z2315 109),Z5516,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3041,Z6052,Z3041,Z3041⟩⟩,⟨⟨Z671,Z4414,Z671,Z671⟩,⟨(R u93 Z1535 93),(R Z5196 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2498 49),Z5614,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3260,Z6270,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3525,(R Z6599 u64 64),(R u1 Z102 1)⟩,⟨Z1031,(R (R (R Z4764 u8 8) u56 56) u120 120),Z1031,Z1031⟩,⟨(R u98 Z1857 98),(R Z5325 u20 20),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u49 Z2688 49),Z5754,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z289,Z3774,Z6953,Z289⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R Z4842 u8 8),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z2136,Z5432,Z2136,Z2136⟩,⟨Z2973,(R (R Z5864 u56 56) u120 120),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z498 76),(R Z4042 u8 8),Z7553,(R u76 Z498 76)⟩,⟨(R Z1411 u92 92),Z5093,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2332 45),Z5539,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3061,(R Z6098 u64 64),Z3061,Z3061⟩⟩,⟨⟨Z767,Z4491,Z767,Z767⟩,⟨(R u93 Z1582 93),(R Z5227 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),Z5653,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3315 u120 120),Z6368,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3591,Z6654,(R (R Z163 u8 8) u12 12)⟩,⟨Z1091,(R (R Z4785 u8 8) u20 20),Z1091,Z1091⟩,⟨(R u98 Z1957 98),(R Z5351 u20 20),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2768,Z5777,Z2768,Z2768⟩⟩,⟨⟨Z320,Z3830,Z7091,Z320⟩,⟨Z1307,(R Z4861 u8 8),Z1307,Z1307⟩,⟨(R u44 Z2199 44),Z5455,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2993,Z5976,Z2993,Z2993⟩⟩,⟨⟨(R Z535 u12 12),(R Z4261 u20 20),(R Z7709 u92 92),(R Z535 u12 12)⟩,⟨(R u93 Z1486 93),Z5136,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2381,(R (R (R Z5562 u56 56) u103 103) u120 120),Z2381,Z2381⟩,⟨Z3105,Z6150,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4559 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5246,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z5689 u56 56) u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3352,(R Z6400 u64 64),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3372,Z6420,(R u1 Z7 1)⟩,⟨Z883,Z4579,Z883,Z883⟩,⟨(R u98 Z1752 98),Z5255,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2576 49),Z5699,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3614,Z6664,(R u76 Z172 76)⟩,⟨Z1105,(R (R Z4792 u8 8) u20 20),Z1105,Z1105⟩,⟨Z1966,(R Z5360 u20 20),Z1966,Z1966⟩,⟨Z2779,(R (R Z5785 u56 56) u120 120),Z2779,Z2779⟩⟩,⟨⟨Z334,Z3849,(R Z7151 u64 64),Z334⟩,⟨Z1322,(R Z4867 u8 8),Z1322,Z1322⟩,⟨Z2232,Z5461,Z2232,Z2232⟩,⟨Z2998,Z5994,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z542 76),(R Z4270 u20 20),(R (R Z7726 u64 64) u92 92),(R u76 Z542 76)⟩,⟨(R u93 Z1491 93),Z5142,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z5575,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6166 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3430,(R Z6510 u92 92),(R u65 Z29 65)⟩,⟨Z930,Z4687,Z930,Z930⟩,⟨Z1791,(R Z5289 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2614 113),Z5722,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,Z6692,(R u1 Z201 1)⟩,⟨(R Z1147 u88 88),(R Z4811 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2003,(R (R Z5392 u20 20) u103 103),Z2003,Z2003⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z5823 u103 103),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z392,Z3882,(R Z7319 u64 64),Z392⟩,⟨(R Z1357 u92 92),(R Z4886 u8 8),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2259 44),Z5491,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3026,Z6024,Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4357,(R Z7817 u64 64),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1507 29),Z5177,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5601,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),Z6228,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3493,Z6580,(R u65 Z69 65)⟩,⟨Z979,Z4731,Z979,Z979⟩,⟨(R u44 Z1835 44),Z5310,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2669,Z5742,Z2669,Z2669⟩⟩,⟨⟨(R Z270 u8 8),Z3759,(R (R Z6838 u64 64) u92 92),(R Z270 u8 8)⟩,⟨Z1191,(R (R Z4830 u8 8) u103 103),Z1191,Z1191⟩,⟨Z2083,(R (R (R Z5412 u20 20) u56 56) u120 120),Z2083,Z2083⟩,⟨Z2952,(R (R Z5848 u56 56) u120 120),Z2952,Z2952⟩⟩,⟨⟨Z465,(R Z4015 u8 8),Z7534,Z465⟩,⟨Z1386,(R Z5073 u20 20),Z1386,Z1386⟩,⟨(R u109 Z2320 109),Z5526,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3046,Z6070,Z3046,Z3046⟩⟩,⟨⟨(R Z695 u16 16),Z4430,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z5208,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2504 49),(R Z5627 u103 103),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3294,Z6280,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,Z6611,(R u65 Z117 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4772 u8 8),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z1905 109),(R Z5333 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R Z5762 u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z294,Z3797,(R Z7015 u64 64),Z294⟩,⟨(R u29 Z1261 29),(R Z4848 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u98 Z2170 98),(R (R Z5439 u56 56) u120 120),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2982,Z5935,Z2982,Z2982⟩⟩,⟨⟨Z503,Z4206,(R (R Z7587 u64 64) u92 92),Z503⟩,⟨Z1426,Z5100,Z1426,Z1426⟩,⟨(R u45 Z2337 45),Z5544,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u44 Z3072 44),Z6114,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4521 u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1593 93),Z5233,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z5660,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3320,Z6378,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3382,Z6432,(R u1 Z12 1)⟩,⟨(R Z904 u20 20),Z4615,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u98 Z1758 98),(R Z5260 u103 103),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u49 Z2586 49),(R (R Z5704 u56 56) u120 120),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3619,(R Z6671 u64 64),(R u76 Z176 76)⟩,⟨(R u24 Z1111 24),(R (R Z4796 u8 8) u20 20),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1974,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1974,Z1974⟩,⟨(R Z2783 u120 120),(R Z5790 u103 103),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z348 u103 103),Z3856,Z7207,(R Z348 u103 103)⟩,⟨Z1329,(R Z4873 u8 8),Z1329,Z1329⟩,⟨(R Z2236 u108 108),Z5466,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3006,Z6000,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z546 76),(R (R (R Z4298 u20 20) u56 56) u120 120),(R Z7775 u64 64),(R u76 Z546 76)⟩,⟨(R u93 Z1495 93),Z5147,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2396 45),(R (R Z5582 u56 56) u120 120),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3181 u64 64),Z6180,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R Z6518 u92 92),(R u1 Z36 1)⟩,⟨Z936,(R (R Z4695 u56 56) u120 120),Z936,Z936⟩,⟨Z1811,(R (R Z5294 u56 56) u120 120),Z1811,Z1811⟩,⟨Z2626,(R Z5726 u103 103),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),Z3691,(R Z6700 u64 64),(R u65 Z221 65)⟩,⟨(R u24 Z1152 24),(R Z4816 u8 8),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2035,(R (R Z5396 u20 20) u103 103),Z2035,Z2035⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z5829 u103 103),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z3886,Z7390,Z406⟩,⟨Z1362,(R Z4891 u8 8),Z1362,Z1362⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5497,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3031,(R Z6028 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4390 u103 103),Z7844,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),(R (R Z5187 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2482 u108 108),Z5605,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3244,Z6240,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3501,Z6588,(R u1 Z89 1)⟩,⟨Z984,(R Z4755 u8 8),Z984,Z984⟩,⟨(R u98 Z1845 98),(R Z5315 u20 20),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2676 u120 120),(R (R Z5747 u56 56) u120 120),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z277,Z3763,Z6876,Z277⟩,⟨(R Z1197 u88 88),(R Z4835 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5416 u20 20),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2962,(R (R Z5853 u56 56) u120 120),Z2962,Z2962⟩⟩,⟨⟨(R Z483 u12 12),(R Z4027 u8 8),(R Z7538 u64 64),(R Z483 u12 12)⟩,⟨Z1403,(R Z5083 u20 20),Z1403,Z1403⟩,⟨(R u109 Z2324 109),Z5531,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3050,Z6084,Z3050,Z3050⟩⟩,⟨⟨Z724,Z4458,Z724,Z724⟩,⟨(R u29 Z1565 29),(R Z5214 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),(R (R Z5643 u56 56) u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3302,(R Z6290 u64 64),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,Z6620,(R u65 Z127 65)⟩,⟨(R u29 Z1051 29),(R (R Z4776 u8 8) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1924,(R Z5339 u20 20),Z1924,Z1924⟩,⟨Z2742,(R Z5766 u103 103),Z2742,Z2742⟩⟩,⟨⟨Z298,Z3813,Z7039,Z298⟩,⟨(R u93 Z1281 93),(R Z4852 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u98 Z2182 98),Z5444,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2986,Z5958,Z2986,Z2986⟩⟩,⟨⟨Z512,(R (R Z4239 u56 56) u120 120),(R Z7626 u64 64),Z512⟩,⟨(R u29 Z1468 29),(R (R Z5111 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),Z5550,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3089,(R Z6126 u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4531,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1606,(R Z5239 u103 103),Z1606,Z1606⟩,⟨(R Z2548 u34 34),(R (R Z5668 u56 56) u120 120),(R Z2548 u34 34),(R Z2548 u34 34)⟩,⟨Z3325,Z6386,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3405,Z6444,(R u65 Z19 65)⟩,⟨Z920,Z4651,Z920,Z920⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5269 u103 103),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2590 49),Z5711,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3645,Z6678,(R u76 Z181 76)⟩,⟨Z1138,(R Z4800 u8 8),Z1138,Z1138⟩,⟨Z1983,(R Z5376 u20 20),Z1983,Z1983⟩,⟨Z2801,(R (R Z5798 u56 56) u120 120),Z2801,Z2801⟩⟩,⟨⟨(R Z352 u103 103),Z3868,Z7285,(R Z352 u103 103)⟩,⟨Z1342,(R (R Z4877 u8 8) u103 103),Z1342,Z1342⟩,⟨(R Z2240 u108 108),Z5472,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3015,Z6010,Z3015,Z3015⟩⟩,⟨⟨Z551,Z4314,(R Z7795 u64 64),Z551⟩,⟨(R u93 Z1499 93),Z5158,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),Z5588,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3205,Z6198,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,(R Z6526 u92 92),(R u1 Z41 1)⟩,⟨(R Z960 u20 20),(R (R Z4711 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1815 u97 97),(R (R Z5299 u56 56) u120 120),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2651 u20 20) u56 56),Z5732,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z244,Z3730,(R Z6712 u64 64),Z244⟩,⟨Z1160,(R (R (R Z4822 u8 8) u56 56) u120 120),Z1160,Z1160⟩,⟨Z2067,(R (R (R Z5404 u20 20) u56 56) u120 120),Z2067,Z2067⟩,⟨(R u113 Z2921 113),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z429,(R Z3990 u8 8),Z7493,Z429⟩,⟨Z1368,(R (R (R Z4899 u8 8) u56 56) u120 120),Z1368,Z1368⟩,⟨(R u45 Z2312 45),(R (R Z5504 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3035,Z6046,Z3035,Z3035⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4406 u56 56) u120 120),(R Z7852 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z5192,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2494 49),(R Z5609 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3256,Z6258,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3517,Z6595,(R u1 Z99 1)⟩,⟨Z1018,(R Z4759 u8 8),Z1018,Z1018⟩,⟨Z1851,(R Z5322 u20 20),Z1851,Z1851⟩,⟨(R Z2680 u120 120),Z5751,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z285,Z3769,(R Z6931 u64 64),Z285⟩,⟨(R u24 Z1203 24),(R Z4839 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2122 109),Z5425,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2969,(R (R Z5859 u56 56) u120 120),Z2969,Z2969⟩⟩,⟨⟨Z495,(R (R (R Z4035 u8 8) u56 56) u120 120),Z7543,Z495⟩,⟨(R Z1408 u92 92),(R Z5087 u20 20),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2329,Z5535,Z2329,Z2329⟩,⟨(R u44 Z3055 44),Z6094,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z750,Z4469,Z750,Z750⟩,⟨(R u29 Z1569 29),Z5220,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),(R (R Z5648 u56 56) u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3312 u120 120),(R Z6360 u92 92),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨Z139,Z3585,(R Z6626 u64 64),Z139⟩,⟨(R u93 Z1077 93),(R Z4782 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1946 u34 34),(R (R (R Z5348 u20 20) u56 56) u120 120),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2754,Z5772,Z2754,Z2754⟩⟩,⟨⟨Z315,Z3823,Z7086,Z315⟩,⟨(R u93 Z1293 93),(R Z4858 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2193 44),Z5452,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2990,Z5966,Z2990,Z2990⟩⟩,⟨⟨Z531,(R Z4255 u20 20),(R (R Z7704 u64 64) u92 92),Z531⟩,⟨(R u29 Z1483 29),Z5131,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),(R Z5559 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6138,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4547,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1642 80),(R (R Z5243 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2552 113),Z5679,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3339,Z6394,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,(R Z6498 u92 92),(R u65 Z24 65)⟩,⟨Z924,Z4671,Z924,Z924⟩,⟨Z1786,Z5282,Z1786,Z1786⟩,⟨(R u113 Z2604 113),Z5716,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z186,Z3661,Z6683,Z186⟩,⟨(R Z1143 u88 88),(R (R Z4805 u8 8) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1993,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1993,Z1993⟩,⟨Z2807,(R (R Z5811 u56 56) u120 120),Z2807,Z2807⟩⟩,⟨⟨(R u80 Z384 80),Z3878,Z7311,(R u80 Z384 80)⟩,⟨Z1353,(R (R Z4881 u8 8) u103 103),Z1353,Z1353⟩,⟨(R u44 Z2247 44),(R Z5482 u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3020,Z6018,Z3020,Z3020⟩⟩,⟨⟨Z558,(R Z4338 u103 103),Z7810,Z558⟩,⟨(R u29 Z1503 29),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2433 u103 103),Z5596,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3209,Z6212,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3467,(R (R Z6532 u64 64) u92 92),(R u98 (R u65 Z65 65) 98)⟩,⟨Z969,(R (R Z4717 u56 56) u120 120),Z969,Z969⟩,⟨Z1825,Z5306,Z1825,Z1825⟩,⟨Z2662,Z5737,Z2662,Z2662⟩⟩,⟨⟨Z264,Z3739,(R Z6778 u64 64),Z264⟩,⟨Z1167,(R Z4826 u8 8),Z1167,Z1167⟩,⟨(R Z2078 u103 103),(R (R (R Z5408 u20 20) u56 56) u120 120),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u113 Z2934 113),Z5842,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4002 u8 8),(R Z7520 u92 92),(R u65 Z447 65)⟩,⟨Z1380,(R Z4903 u8 8),Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R (R Z5517 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3042,(R Z6058 u92 92),Z3042,Z3042⟩⟩,⟨⟨Z688,Z4422,Z688,Z688⟩,⟨(R u93 Z1536 93),(R (R Z5200 u20 20) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2499 49),Z5615,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3261,Z6272,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3545,(R Z6600 u64 64),(R u1 Z103 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4765 u8 8),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u98 Z1860 98),(R Z5326 u20 20),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2693 49),(R (R Z5757 u56 56) u120 120),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z290,Z3778,(R Z6958 u64 64),Z290⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R Z4843 u8 8),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R u44 Z2139 44),Z5433,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2975,(R (R Z5865 u56 56) u120 120),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z499 76),(R Z4046 u8 8),Z7555,(R u76 Z499 76)⟩,⟨Z1412,Z5095,Z1412,Z1412⟩,⟨(R u45 Z2333 45),Z5540,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u44 Z3062 44),(R Z6100 u64 64),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z776,(R (R Z4498 u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1583 93),Z5228,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5656,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨(R Z3316 u120 120),Z6369,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3593,Z6656,(R (R Z164 u8 8) u20 20)⟩,⟨Z1095,(R (R Z4787 u8 8) u20 20),Z1095,Z1095⟩,⟨Z1960,(R Z5353 u20 20),Z1960,Z1960⟩,⟨Z2769,Z5778,Z2769,Z2769⟩⟩,⟨⟨(R Z321 u8 8),Z3842,Z7092,(R Z321 u8 8)⟩,⟨Z1310,(R Z4862 u8 8),Z1310,Z1310⟩,⟨Z2204,(R Z5456 u103 103),Z2204,Z2204⟩,⟨Z2994,Z5978,Z2994,Z2994⟩⟩,⟨⟨(R Z536 u12 12),(R Z4262 u20 20),(R Z7710 u92 92),(R Z536 u12 12)⟩,⟨(R u93 Z1487 93),Z5137,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z5567,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6154,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4563,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5250 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z5690,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3353,(R Z6408 u92 92),Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41643 ok41643)
