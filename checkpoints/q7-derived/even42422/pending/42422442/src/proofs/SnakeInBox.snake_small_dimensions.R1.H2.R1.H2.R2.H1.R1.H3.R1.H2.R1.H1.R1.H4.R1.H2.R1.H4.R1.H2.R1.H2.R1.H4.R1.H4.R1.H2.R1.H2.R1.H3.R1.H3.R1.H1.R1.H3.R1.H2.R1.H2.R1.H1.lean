import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s35181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1729451533659799616) (lf 6493920524759159963662) (lf 57349)) (node (lf 12416508069) (lf 136352529481772) (lf 12416508069) (lf 12416508069)) (node (lf 4362575921) (lf 8855401012569777553438) (lf 4362575921) (lf 4362575921)) (node (lf 14832738461) (lf 1130522263255973902) (lf 14832738461) (lf 14832738461))) (node (node (lf 109960357789828) (lf 3457325) (lf 7969669061156398088212) (lf 109960357789828)) (node (lf 61027123585063) (lf 131954482593904) (lf 61027123585063) (lf 61027123585063)) (node (lf 118761216090248) (lf 7822320302841473335342) (lf 118761216090248) (lf 118761216090248)) (node (lf 134156258156708) (lf 828753601303609382) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 3422724115) (lf 3473755) (lf 9076770944255903072278) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 11677974574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353737) (lf 136352327778368) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826572574799) (lf 1062968269717995608) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12684861589) (lf 13691805772) (lf 891813888269008952) (lf 12684861589)) (node (lf 1116998273120780468) (lf 123159664394326) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1777753) (lf 936833943771676680) (lf 1777753) (lf 1777753)) (node (lf 139104664330421) (lf 6124958620587021942796) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1335435) (lf 3260681) (lf 7674584203072756809742) (lf 1335435)) (node (lf 3020251147) (lf 95668451393582) (lf 3020251147) (lf 3020251147)) (node (lf 1459212463857270788) (lf 783720901618548780) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 123160269340830) (lf 792718756500865044) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 95118293049483) (lf 3211577) (lf 7969786154746709934100) (lf 95118293049483)) (node (lf 8781505959783715651750) (lf 116558702215196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323595) (lf 1117015864567922734) (lf 130306155323595) (lf 130306155323595)) (node (lf 15503777959) (lf 891809493645049904) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182981046450943836164) (lf 3260777) (lf 9002803831672416895012) (lf 10182981046450943836164)) (node (lf 9002857885867424759972) (lf 12214452278) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385299) (lf 8855446073854818779212) (lf 5973385299) (lf 5973385299)) (node (lf 62129856946257) (lf 6493884492663606050824) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 8191210140077751713934) (lf 1335422) (lf 972891875701358672) (lf 8191210140077751713934)) (node (lf 1564827) (lf 8264852999531353325596) (lf 1564827) (lf 1564827)) (node (lf 136903762026697) (lf 666609718919331852) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905775538359) (lf 8781316788803793485836) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 10000343173) (lf 3195157) (lf 6789194530728616263694) (lf 10000343173)) (node (lf 59926672416781) (lf 105564056043584) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035937878814244998) (lf 900814491930394668) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 876647) (lf 828747553654112278) (lf 876647) (lf 876647))) (node (node (lf 5301723147) (lf 3293509) (lf 738672809240461334) (lf 5301723147)) (node (lf 106114751783085) (lf 117658348077086) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523106831) (lf 1116998272918487094) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792478765) (lf 1130512370469748792) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10256632915856606773254) (lf 3309943) (lf 9076734923155465437220) (lf 10256632915856606773254)) (node (lf 93696104730989123407855654) (lf 138551351017536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269854716052) (lf 1135023662786642004) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 132507057660081) (lf 6124994647185017716744) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1400995) (lf 1080971123422527516) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 1117004868243521564) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 936833944040112140) (lf 1810635) (lf 1810635)) (node (lf 1121531563521802424) (lf 7305658327697637818380) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 8781541969884674048014) (lf 4765048839)) (node (lf 130303739076749) (lf 112163273293900) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416009) (lf 136350985601068) (lf 5436416009) (lf 5436416009)) (node (lf 1990819) (lf 1130504672546062372) (lf 1990819) (lf 1990819))) (node (node (lf 3288457229) (lf 3539279) (lf 8707655918795945803798) (lf 3288457229)) (node (lf 16308936883) (lf 131952938975276) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412361) (lf 136351656689718) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823949) (lf 108862053875782) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1269787) (lf 3506559) (lf 8707800042780114944038) (lf 1269787)) (node (lf 1515577) (lf 16644669516) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 1130480481410842632) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 7969930263337716285448) (lf 2007157) (lf 2007157))) (node (node (lf 30239724199943) (lf 89620801896478) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592287) (lf 8264925058224903012382) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 698140415144149006) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054703804) (lf 828739304229896204) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 286727) (lf 3219847) (lf 6124994650483552600078) (lf 286727)) (node (lf 12416508041) (lf 878307492130979886) (lf 12416508041) (lf 12416508041)) (node (lf 12953575601) (lf 1117015863494180894) (lf 12953575601) (lf 12953575601)) (node (lf 6510338127) (lf 1130533258372415502) (lf 6510338127) (lf 6510338127))) (node (node (lf 9597722763) (lf 3408175) (lf 6125057704176870785044) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 16644595838) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12175328513094859710474) (lf 7822338317239982850094) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7047274567) (lf 936839992360697894) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013707411) (lf 3375457) (lf 7305658340891777351716) (lf 12013707411)) (node (lf 101716973740181) (lf 112162266251316) (lf 101716973740181) (lf 101716973740181)) (node (lf 131956429430984) (lf 1135017065582280776) (lf 131956429430984) (lf 131956429430984)) (node (lf 69826438094895) (lf 138004682096744) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 8117414155484147122316) (lf 14228676692) (lf 7969930297422576746566) (lf 8117414155484147122316)) (node (lf 1007677) (lf 14362329174) (lf 1007677) (lf 1007677)) (node (lf 53332287332425) (lf 85221278810120) (lf 53332287332425) (lf 53332287332425)) (node (lf 9150688575524852891828) (lf 7969633027961332547596) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 7158066364012550996100) (lf 3457291) (lf 8781388847497343172622) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 900827140743299136) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 1116992774689177644) (lf 1630279) (lf 1630279)) (node (lf 6510321745) (lf 1130512368053829652) (lf 6510321745) (lf 6510321745))) (node (node (lf 112710479093893) (lf 3473723) (lf 7969885233938512265236) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 16644276252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301325) (lf 1135002772065714222) (lf 121510062301325) (lf 121510062301325)) (node (lf 13282160193960349040712) (lf 972874286937866288) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525670533) (lf 3244397) (lf 7969822192339821985828) (lf 117108525670533)) (node (lf 1499191) (lf 131953610063926) (lf 1499191) (lf 1499191)) (node (lf 6241820693) (lf 1135023662652096590) (lf 6241820693) (lf 6241820693)) (node (lf 62129856913457) (lf 630578721601978376) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15101075613) (lf 774708756574732316) (lf 1098992666073170000) (lf 15101075613)) (node (lf 1400987) (lf 9297933718055750565916) (lf 1400987) (lf 1400987)) (node (lf 1117012018962530504) (lf 738675560435449868) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 1117028513516142806) (lf 6493929530858903093260) (lf 1117028513516142806) (lf 1117028513516142806)))) (node (node (node (lf 11074183301) (lf 3277079) (lf 792711606722494478) (lf 11074183301)) (node (lf 90673421184014633310388236) (lf 109964249645128) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436416071) (lf 94566456344620) (lf 5436416071) (lf 5436416071)) (node (lf 1925349) (lf 1130522263792844822) (lf 1925349) (lf 1925349))) (node (node (lf 5301985295) (lf 3260743) (lf 7305658333195195957270) (lf 5301985295)) (node (lf 132504104607919) (lf 138549069316126) (lf 132504104607919) (lf 132504104607919)) (node (lf 61029271330887) (lf 8855355989767643299894) (lf 61029271330887) (lf 61029271330887)) (node (lf 68726792429613) (lf 138001058168888) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10256777044239291965446) (lf 3219847) (lf 1062939679261524004) (lf 10256777044239291965446)) (node (lf 105015777091751) (lf 116561655005256) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 1135043459901522006) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919390896) (lf 7674584199774221926408) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10773348927598900822020) (lf 89620667678748) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559213) (lf 9298113862040845713436) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 76972793487372) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 8707610877302113878028) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 8781587005880947834894) (lf 13355786375)) (node (lf 8707709976289488486540) (lf 13087260750) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333810761) (lf 7379517380278345973806) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852597349) (lf 936838892849070116) (lf 7852597349) (lf 7852597349))) (node (node (lf 5436219407) (lf 3539285) (lf 7305739397988488773654) (lf 5436219407)) (node (lf 8929043885775664726162) (lf 98967723868206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583965263) (lf 8265060184905422045248) (lf 7583965263) (lf 7583965263)) (node (lf 132507057627309) (lf 1071965573368102982) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 221195) (lf 13087506460) (lf 7674737344151785357360) (lf 221195)) (node (lf 171528109367350) (lf 14362001486) (lf 171528109367350) (lf 171528109367350)) (node (lf 135804116164807) (lf 1130484879457419272) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101521842143284) (lf 9002947931467330224136) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10847144912192639614982) (lf 864785697394393132) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523341879) (lf 1116991674238009374) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 738675560569667598) (lf 6241820701) (lf 6241820701)) (node (lf 8523800687) (lf 8707754992490189996044) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 7674521152677973508110) (lf 1204357)) (node (lf 12416589961) (lf 1008901980485435427) (lf 12416589961) (lf 12416589961)) (node (lf 869299194305118384) (lf 7084333445201925619756) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8523604055) (lf 1130537656418992142) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624500363) (lf 3178801) (lf 7674584206371291693076) (lf 13624500363)) (node (lf 131403519221927) (lf 94568469331996) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 1080959575597367342) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 137999850209318) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161436819) (lf 3514795) (lf 8707610890496253411364) (lf 14161436819)) (node (lf 101716973625493) (lf 123157382692916) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718232147) (lf 963882476215320652) (lf 7718232147) (lf 7718232147)) (node (lf 1080995317913796782) (lf 1130534364192292972) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551960982613777399830) (lf 15033983072) (lf 9076734941847163109446) (lf 10551960982613777399830)) (node (lf 94905178124558540946620442) (lf 15033417824) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509781) (lf 1071941932593037320) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975260727) (lf 6124985642184786214924) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2483101701) (lf 3375377) (lf 6789149494732342476814) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 107215269249088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504854519879) (lf 8265006130714777223212) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15101321425) (lf 1071941933398343700) (lf 15101321425) (lf 15101321425))) (node (node (lf 918820095354028164) (lf 3375425) (lf 8781623037976501747732) (lf 918820095354028164)) (node (lf 62125695688749) (lf 95668115193886) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062963875027697804) (lf 8855355988668131672116) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449976939) (lf 1062946279485440048) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087519248530) (lf 3424627) (lf 7969885242734605287460) (lf 954862087519248530)) (node (lf 31339772698647) (lf 109964048269376) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319253) (lf 1135039055815114830) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584194609) (lf 6493893499862860808200) (lf 7584194609) (lf 7584194609))) (node (node (lf 123158188507292) (lf 810737553593761820) (lf 1071975465952804952) (lf 123158188507292)) (node (lf 1548349) (lf 9297969746852769595420) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 792718755963994124) (lf 1007709) (lf 1007709)) (node (lf 1117028512710705334) (lf 6493992581253686394892) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 7305739393590442262542) (lf 1543577607)) (node (lf 97318390292621) (lf 112163272900684) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933703852103) (lf 8855446056262632734764) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925351) (lf 1130534358420930582) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911367) (lf 3375437) (lf 8707610882799672016918) (lf 96217938911367)) (node (lf 16174817457) (lf 100067101294636) (lf 16174817457) (lf 16174817457)) (node (lf 100948774286038799349235726) (lf 100064014483510) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016382146554406048989228) (lf 1098979474550980664) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171532423) (lf 3473789) (lf 7674638259462424887334) (lf 118208171532423)) (node (lf 135801968418983) (lf 16644636744) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151174) (lf 1135043460572610656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395719213236274) (lf 7674638242969750470664) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12148056197) (lf 864780749256523806) (lf 12148056197) (lf 12148056197)) (node (lf 12685058205) (lf 1008892086894460956) (lf 12685058205) (lf 12685058205)) (node (lf 2056403) (lf 1062926485121359884) (lf 2056403) (lf 2056403)) (node (lf 1007723) (lf 7969786150348663422988) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 1071934784022577166) (lf 11208417415)) (node (lf 26941189349415) (lf 1135030262339436640) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013063) (lf 1116992774823395374) (lf 119311039013063) (lf 119311039013063)) (node (lf 893029) (lf 90170356203556) (lf 893029) (lf 893029))) (node (node (lf 5436219401) (lf 3178841) (lf 7674737329858134196246) (lf 5436219401)) (node (lf 29140480991253) (lf 112161863598126) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965261) (lf 7896161332227578953792) (lf 7583965261) (lf 7583965261)) (node (lf 139104127393965) (lf 114359612014672) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269899) (lf 11678277678) (lf 936845486496284720) (lf 1269899)) (node (lf 136901614297269) (lf 16912449614) (lf 136901614297269) (lf 136901614297269)) (node (lf 122609976533143) (lf 747682759421771784) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664576213) (lf 8781623031379431981064) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282290311) (lf 918841537910636588) (lf 12282290311) (lf 12282290311)) (node (lf 12953575607) (lf 7896125284738862252062) (lf 12953575607) (lf 12953575607)) (node (lf 15101305045) (lf 792718756098211854) (lf 15101305045) (lf 15101305045)) (node (lf 8523849793) (lf 9076734909961325903884) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 6125057700878335901710) (lf 1204359)) (node (lf 101166882275464) (lf 136351120121902) (lf 101166882275464) (lf 101166882275464)) (node (lf 5704884297) (lf 7895990184446622285868) (lf 5704884297) (lf 5704884297)) (node (lf 8523603999) (lf 1130485979774369812) (lf 8523603999) (lf 8523603999))) (node (node (lf 3020136461) (lf 3359031) (lf 9076536755975767752724) (lf 3020136461)) (node (lf 131403384971431) (lf 105563585773596) (lf 131403384971431) (lf 131403384971431)) (node (lf 7315529805) (lf 1117009267498057774) (lf 7315529805) (lf 7315529805)) (node (lf 16040911047) (lf 1130534359494672422) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801122323) (lf 3342691) (lf 7674638258362913259556) (lf 46732801122323)) (node (lf 134702859460773) (lf 12080627764) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309215443) (lf 1117009269511323724) (lf 16309215443) (lf 16309215443)) (node (lf 131407344877742) (lf 5239505895649074839560) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12819095703) (lf 2031779) (lf 1062958370959196230) (lf 12819095703)) (node (lf 1548443) (lf 16913465468) (lf 1548443) (lf 1548443)) (node (lf 136904298930391) (lf 1107970729612066824) (lf 136904298930391) (lf 136904298930391)) (node (lf 13798732086116386390102) (lf 7674512144379207122956) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 2483200005) (lf 3522833) (lf 747675610448707598) (lf 2483200005)) (node (lf 24741897609229) (lf 1080971125838446656) (lf 24741897609229) (lf 24741897609229)) (node (lf 127007083520135) (lf 900814488709169196) (lf 127007083520135) (lf 127007083520135)) (node (lf 15101272273) (lf 747682760361295894) (lf 15101272273) (lf 15101272273))) (node (node (lf 918828892453707908) (lf 3547567) (lf 6789140491931134230550) (lf 918828892453707908)) (node (lf 7583703085) (lf 109961766567966) (lf 7583703085) (lf 7583703085)) (node (lf 44535523139655) (lf 1117010367412355124) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 1098975076504469552) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 3309941) (lf 936838889426518052) (lf 1237015)) (node (lf 65424633258023) (lf 117660629778496) (lf 65424633258023) (lf 65424633258023)) (node (lf 990910679573217428) (lf 1117015867118059604) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129454063665) (lf 8781289765007005958152) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 319523) (lf 918841536836894748) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 7822320292945868685340) (lf 8389140541) (lf 8389140541)) (node (lf 680011) (lf 1130504670935449612) (lf 680011) (lf 680011)) (node (lf 136905775325369) (lf 738667311682322444) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 7674737325460087685134) (lf 2617368583)) (node (lf 103915728511117) (lf 136353133387852) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166964745) (lf 1117024660526858284) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990891) (lf 1130494776941264932) (lf 1990891) (lf 1990891))) (node (node (lf 95668115988618) (lf 3539277) (lf 7305703369191469744150) (lf 95668115988618)) (node (lf 3691405331) (lf 11543363628) (lf 3691405331) (lf 3691405331)) (node (lf 1712209) (lf 1008906380545622070) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 936857584546742342) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 963870386419851410) (lf 3383707) (lf 7969885243834116915238) (lf 963870386419851410)) (node (lf 9076653869361651925142) (lf 116561923440716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 85221681618958) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880275) (lf 828737105206640648) (lf 16577880275) (lf 16577880275))) (node (node (lf 125906229502117) (lf 136350381883422) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091037) (lf 7379472335485979164702) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956932425629850) (lf 1130534357749841932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 9002803818478277361676) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4899020807) (lf 3309863) (lf 6124994653782087483412) (lf 4899020807)) (node (lf 61026184060943) (lf 136355549569136) (lf 61026184060943) (lf 61026184060943)) (node (lf 118761216090310) (lf 864786791201767470) (lf 118761216090310) (lf 118761216090310)) (node (lf 827429) (lf 1130533259848810532) (lf 827429) (lf 827429))) (node (node (lf 1225023082331226120) (lf 3342681) (lf 8781541974282720559126) (lf 1225023082331226120)) (node (lf 64325255864357) (lf 123156980039726) (lf 64325255864357) (lf 64325255864357)) (node (lf 101553901350691461298487368) (lf 1117010368217661504) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9298240007368015970476) (lf 1071971070926241872) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10478164998020038606868) (lf 13087801408) (lf 8781623053369664536624) (lf 10478164998020038606868)) (node (lf 12953526453) (lf 131955623329876) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061571222) (lf 828747552714588168) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641205973) (lf 1107960283043528712) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 127005875364007) (lf 1008913530458210348) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292319) (lf 1080950779504345118) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 1130512367651176462) (lf 14832804045) (lf 14832804045)) (node (lf 8389533793) (lf 1098955282677825548) (lf 8389533793) (lf 8389533793)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 666610817155891214) (lf 155653)) (node (lf 11208532105) (lf 1135001675037114412) (lf 11208532105) (lf 11208532105)) (node (lf 4362543153) (lf 1117010365935960094) (lf 4362543153) (lf 4362543153)) (node (lf 16980353181) (lf 85221681463310) (lf 16980353181) (lf 16980353181))) (node (node (lf 1138699) (lf 3506477) (lf 675621314945531924) (lf 1138699)) (node (lf 61026049777679) (lf 138555109433468) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 7896107279136445759534) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1130504672680280102) (lf 1892455) (lf 1892455))) (node (node (lf 5570207763) (lf 3490139) (lf 1107967979624923158) (lf 5570207763)) (node (lf 93091568025196665124454420) (lf 100067638165556) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123159329734856) (lf 918844280381472840) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826572574767) (lf 1130538760896692312) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14832345237) (lf 1335374) (lf 936849884542795832) (lf 14832345237)) (node (lf 499763) (lf 131955757547606) (lf 499763) (lf 499763)) (node (lf 53332287348821) (lf 1130517864806744072) (lf 53332287348821) (lf 53332287348821)) (node (lf 9298276040563618513108) (lf 6493893502061884063756) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1597579) (lf 3293449) (lf 7969732108252646506510) (lf 1597579)) (node (lf 7181017131) (lf 107214061682734) (lf 7181017131) (lf 7181017131)) (node (lf 1459221259950292996) (lf 7527082324569524437036) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1843297) (lf 1130500273425743892) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093899) (lf 3277113) (lf 792714905257377812) (lf 112710479093899)) (node (lf 8781442908838841073806) (lf 117658213859356) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 9298167915131978907694) (lf 114912724082829) (lf 114912724082829)) (node (lf 1108016365720617126) (lf 1130512369932877872) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 99516339626131) (lf 3309929) (lf 9076590807967389319204) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 116560447045686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933397) (lf 1008918475173527628) (lf 5704933397) (lf 5704933397)) (node (lf 62129856946225) (lf 7305541231908302716936) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12953313437) (lf 1597566) (lf 9076770976141740277840) (lf 12953313437)) (node (lf 2056383) (lf 7379472334386467536924) (lf 2056383) (lf 2056383)) (node (lf 136904298930377) (lf 1130484879725854732) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775440087) (lf 9002677717688710758412) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 7305703364793423233038) (lf 11074084997)) (node (lf 59926403915789) (lf 107215269642304) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 7896125292435443646508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942183) (lf 1130504671606538262) (lf 942183) (lf 942183))) (node (node (lf 5301723143) (lf 3342661) (lf 8707601875600417259542) (lf 5301723143)) (node (lf 132503030849709) (lf 123155906297886) (lf 132503030849709) (lf 132503030849709)) (node (lf 61028331806735) (lf 9298059833138968330294) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 1130517868027969592) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256777031044682629126) (lf 3342711) (lf 972867686445547556) (lf 10256777031044682629126)) (node (lf 93696104730989123407855638) (lf 12885934144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (node (lf 132507124990160) (lf 7305586267904576503816) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1466531) (lf 136350381867036) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 9298077833243826683932) (lf 8389107757) (lf 8389107757)) (node (lf 2056413) (lf 1130517865075179532) (lf 2056413) (lf 2056413)) (node (lf 1121531563521802424) (lf 7674593209172499939340) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 9076689875064563744782) (lf 9597689991)) (node (lf 6936768500368374268044) (lf 131954482479182) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047159881) (lf 1135001672554086444) (lf 7047159881) (lf 7047159881)) (node (lf 8929278100447367282850) (lf 891802896575283236) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5435940877) (lf 3178833) (lf 8781442895090918227990) (lf 5435940877)) (node (lf 12282388627) (lf 16644407340) (lf 12282388627) (lf 12282388627)) (node (lf 5436465225) (lf 1135007170112225334) (lf 5436465225) (lf 5436465225)) (node (lf 132507057823917) (lf 138001997692998) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 237595) (lf 3539327) (lf 972868785957175334) (lf 237595)) (node (lf 35737953558581) (lf 138552156323916) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 698136016694919176) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329169461) (lf 936823496263729160) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10846928735012479320070) (lf 783720904101576748) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8523358271) (lf 8855220868584682405918) (lf 8523358271) (lf 8523358271)) (node (lf 6510321693) (lf 675618017685717006) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054572732) (lf 7674737324360576057356) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 9518673074317735018500) (lf 3285391) (lf 6493929531958414721038) (lf 9518673074317735018500)) (node (lf 12416589989) (lf 900827139535339566) (lf 12416589989) (lf 12416589989)) (node (lf 12953559225) (lf 1008893186406088734) (lf 12953559225) (lf 12953559225)) (node (lf 8523620447) (lf 1071934784021946382) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476770955) (lf 3457327) (lf 6493992585651732906004) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 138549404876924) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772262603) (lf 8265060175009817395246) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 1130517866820010022) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161191059) (lf 3408225) (lf 7674593222366639472676) (lf 14161191059)) (node (lf 134702322573477) (lf 12080234548) (lf 134702322573477) (lf 134702322573477)) (node (lf 1080987069898653896) (lf 109959619133512) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192090799) (lf 138005084799080) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302559) (lf 14362632278) (lf 936857581124190278) (lf 1302559)) (node (lf 516147) (lf 131956428636256) (lf 516147) (lf 516147)) (node (lf 1549287205854937160) (lf 137997836943368) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 9298262528114529304756) (lf 639588119879991308) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1089541) (lf 3162383) (lf 9002749776382260445198) (lf 1089541)) (node (lf 15772000427) (lf 918839888039215168) (lf 15772000427) (lf 15772000427)) (node (lf 47834058006599) (lf 7379562415175108132908) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510288977) (lf 85222084116500) (lf 6510288977) (lf 6510288977))) (node (node (lf 112711552835717) (lf 3506491) (lf 891794097059708948) (lf 112711552835717)) (node (lf 1450033) (lf 138548935098396) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 8264961099116549947444) (lf 130306155323533) (lf 130306155323533)) (node (lf 1621353597059760200) (lf 1130522265537675312) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117110136348821) (lf 3309933) (lf 828752498369429540) (lf 117110136348821)) (node (lf 31339772796967) (lf 16644489270) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433429) (lf 136353803845710) (lf 7852433429) (lf 7852433429)) (node (lf 7584194665) (lf 8707493781512778776584) (lf 7584194665) (lf 7584194665))) (node (node (lf 12886196380) (lf 878296495806578716) (lf 1107999865462128720) (lf 12886196380)) (node (lf 2056363) (lf 8264925057125391384604) (lf 2056363) (lf 2056363)) (node (lf 1117015867454554312) (lf 1130493675819008012) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1117028513516142774) (lf 7674521151578461880332) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 738671712145571973) (lf 3326231) (lf 8781442890692871716878) (lf 738671712145571973)) (node (lf 90673421238059478307651596) (lf 1080973874818842696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286983) (lf 9298113870836938735660) (lf 5973286983) (lf 5973286983)) (node (lf 1990885) (lf 137998776467478) (lf 1990885) (lf 1990885))) (node (node (lf 43433863667727) (lf 3293511) (lf 7674593214670058078230) (lf 43433863667727)) (node (lf 12953460909) (lf 10604232734) (lf 12953460909) (lf 12953460909)) (node (lf 52232104501263) (lf 918834387998048310) (lf 52232104501263) (lf 52232104501263)) (node (lf 59930162339885) (lf 1062950677531951160) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 100615985488019) (lf 3375485) (lf 1071946878650482724) (lf 100615985488019)) (node (lf 101717107859607) (lf 117661166649416) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 136353804173398) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507124760752) (lf 7305658325498614562824) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12148121765) (lf 107212853723164) (lf 12148121765) (lf 12148121765)) (node (lf 12953559197) (lf 963856090620674076) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 85221547245580) (lf 2056415) (lf 2056415)) (node (lf 1024123) (lf 6789194529629104635916) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134610055) (lf 3260709) (lf 9076734911060837531662) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 1080987066810892384) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852041) (lf 7527091332868290822190) (lf 48933703852041) (lf 48933703852041)) (node (lf 860261) (lf 936838890701586468) (lf 860261) (lf 860261))) (node (node (lf 3288440841) (lf 3359063) (lf 7674674279463350894614) (lf 3288440841)) (node (lf 1482805) (lf 100067235512366) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 963875879145553984) (lf 5436448841) (lf 5436448841)) (node (lf 139104127590605) (lf 1130534361642156102) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1286299) (lf 10940039198) (lf 7969885249331675054128) (lf 1286299)) (node (lf 171528109367348) (lf 15033172046) (lf 171528109367348) (lf 171528109367348)) (node (lf 118211661586583) (lf 698140414741495816) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028083) (lf 9076734907762302648328) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282355879) (lf 900814488306286627) (lf 12282355879) (lf 12282355879)) (node (lf 4228243487) (lf 8264961087021922041886) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 738668412469018638) (lf 8389369933) (lf 8389369933)) (node (lf 115457101795695841518534718) (lf 936825695286984716) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 675618016410648590) (lf 1335429)) (node (lf 101166882275492) (lf 1008901984982138926) (lf 101166882275492) (lf 101166882275492)) (node (lf 1630403) (lf 7379481350381815316524) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 1107970730014720014) (lf 6376054815) (lf 6376054815))) (node (node (lf 7453250302387237781643) (lf 3244337) (lf 7969732111551181389844) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 95667980976156) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436448843) (lf 1135002771931119662) (lf 5436448843) (lf 5436448843)) (node (lf 7986798631) (lf 1062940781927301158) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 3162467) (lf 8781397866791225835556) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 131953475846196) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 1008918473160114252) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913796782) (lf 1099008061853302892) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551960982613777399822) (lf 16107462768) (lf 972886378143219782) (lf 10551960982613777399822)) (node (lf 1564861) (lf 16644964464) (lf 1564861) (lf 1564861)) (node (lf 119311441764553) (lf 1130534357481406472) (lf 119311441764553) (lf 119311441764553)) (node (lf 65428660084791) (lf 6493920523659648335884) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 73733) (lf 3408145) (lf 7305658328797149446158) (lf 73733)) (node (lf 1417261) (lf 1008911880586788928) (lf 1417261) (lf 1417261)) (node (lf 12027736546106405347334) (lf 8855301941074556616748) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 123709890961617) (lf 1130537656821645332) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 918828891447050372) (lf 3408193) (lf 1071938082557460500) (lf 918828891447050372)) (node (lf 4362477615) (lf 98966650126366) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132620) (lf 1008905279020580916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 1130533260654116912) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087049461892) (lf 3473779) (lf 891802893152731172) (lf 954862087049461892)) (node (lf 65424767508519) (lf 112163071557696) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007239381) (lf 131949851967566) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129722499121) (lf 7305550239107557474312) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 15033958558) (lf 864780749122306076) (lf 1108004263508639832) (lf 15033958558)) (node (lf 4362575925) (lf 810733703289798684) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 792710508485935116) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 7305649320498383061004) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 7969822180245194080270) (lf 2617319431)) (node (lf 130303739125901) (lf 1008918477656555596) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874311) (lf 1117015864433705004) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990887) (lf 1130537656955863062) (lf 1990887) (lf 1990887))) (node (node (lf 783713206178758790) (lf 3391821) (lf 8781397859094644441110) (lf 783713206178758790)) (node (lf 1080969475564880044) (lf 105564659515436) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100949364581849158054887438) (lf 1117010367546572854) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104396091627) (lf 1130537659237564472) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118209782210711) (lf 3506557) (lf 7969786164642314584102) (lf 118209782210711)) (node (lf 135801968320663) (lf 138551887888456) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 136354475262048) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896691) (lf 7969786148149640167432) (lf 16577896691) (lf 16577896691))) (node (node (lf 15369412773) (lf 900827138461597726) (lf 15369412773) (lf 15369412773)) (node (lf 16980091061) (lf 1135043456009207836) (lf 16980091061) (lf 16980091061)) (node (lf 1728667) (lf 1062934733606715404) (lf 1728667) (lf 1728667)) (node (lf 2072827) (lf 792710507210866700) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 8781713106670514438158) (lf 13355901063)) (node (lf 61026184060971) (lf 1135030264486920288) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455614601) (lf 9297978763947629002798) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 90168208719908) (lf 7315693605) (lf 7315693605))) (node (node (lf 1225005487863463944) (lf 3211609) (lf 7969885235038023893014) (lf 1225005487863463944)) (node (lf 64324987412517) (lf 11677581358) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 1117009268706017344) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007368016167116) (lf 138002668781648) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1286173) (lf 12080930868) (lf 8707800048277673082928) (lf 1286173)) (node (lf 12953526455) (lf 1032270) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 1130494775062216712) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028069) (lf 1062924286098735112) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15503646887) (lf 94568939372588) (lf 15503646887) (lf 15503646887)) (node (lf 12953575599) (lf 1117004868377739294) (lf 12953575599) (lf 12953575599)) (node (lf 15101305037) (lf 1130500273023090702) (lf 15101305037) (lf 15101305037)) (node (lf 8523751521) (lf 972854492306014220) (lf 8523751521) (lf 8523751521))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 6493992582353198022670) (lf 1335431)) (node (lf 101166882259080) (lf 136352529498158) (lf 101166882259080) (lf 101166882259080)) (node (lf 6778691657) (lf 8264925065921484406828) (lf 6778691657) (lf 6778691657)) (node (lf 15101321431) (lf 1130493676355878932) (lf 15101321431) (lf 15101321431))) (node (node (lf 5167620109) (lf 3408183) (lf 6494001592850987663380) (lf 5167620109)) (node (lf 105015105872015) (lf 109961632350236) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448781) (lf 1117010367009701934) (lf 5436448781) (lf 5436448781)) (node (lf 16040911015) (lf 1130537658029604902) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465157) (lf 3178857) (lf 7969786163542802956324) (lf 29139004465157)) (node (lf 134702859460757) (lf 105565330604086) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 954875279644983372) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 5460866824533992112136) (lf 1974385) (lf 1974385))) (node (node (lf 14966579351) (lf 2031811) (lf 1071965570348154950) (lf 14966579351)) (node (lf 2056381) (lf 2031742) (lf 2056381) (lf 2056381)) (node (lf 136903762043081) (lf 1130538755527983112) (lf 136903762043081) (lf 136903762043081)) (node (lf 13798732086116386390070) (lf 7969660049559096819724) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 172037) (lf 3358995) (lf 8707610878401625505806) (lf 172037)) (node (lf 59926403964965) (lf 136352328081472) (lf 59926403964965) (lf 59926403964965)) (node (lf 127008023044231) (lf 7822320301741961707564) (lf 127008023044231) (lf 127008023044231)) (node (lf 1013431976714764496) (lf 1130494776001740822) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1171471) (lf 3178821) (lf 7305649325995941199894) (lf 1171471)) (node (lf 7583834161) (lf 112160789856286) (lf 7583834161) (lf 7583834161)) (node (lf 61028331806795) (lf 8855446060660679245876) (lf 61028331806795) (lf 61028331806795)) (node (lf 9224444023324234301610) (lf 1130537658700693552) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 30238650327059) (lf 3162487) (lf 8707800041680603316260) (lf 30238650327059)) (node (lf 65424633258007) (lf 123158187999296) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834406036) (lf 1008922873220038740) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107217) (lf 7305577260705321746440) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 352291) (lf 107212853329948) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 7822338307344378200092) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608356753915930) (lf 891797947766325260) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641107641) (lf 8707601870102859120652) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 7969885230639977381902) (lf 4764852231)) (node (lf 130304007577741) (lf 136353133649996) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 9298239971626505338924) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 792723704772952100) (lf 1925315) (lf 1925315))) (node (node (lf 95668115988614) (lf 3359055) (lf 7674638250666331865110) (lf 95668115988614)) (node (lf 7717969971) (lf 116559775957036) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412365) (lf 1117024661197946934) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639725) (lf 1130517868967493702) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 963870385950048390) (lf 3408255) (lf 891803992664358950) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 117661435084876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 96767426125872) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880243) (lf 7674737322161552801800) (lf 16577880243) (lf 16577880243))) (node (node (lf 125906229436549) (lf 136352529367070) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564735) (lf 7895981169550786134046) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1130537656284774412) (lf 1810525) (lf 1810525)) (node (lf 8389566573) (lf 9076590794773249785868) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1188989884648439812) (lf 3326247) (lf 6493929535256949604372) (lf 1188989884648439812)) (node (lf 25841409253391) (lf 1135039058432458864) (lf 25841409253391) (lf 25841409253391)) (node (lf 114362699792520) (lf 7896071250339426730030) (lf 114362699792520) (lf 114362699792520)) (node (lf 16443613413) (lf 1130537657895387172) (lf 16443613413) (lf 16443613413))) (node (node (lf 1225023082331209736) (lf 3359067) (lf 936831192845123606) (lf 1225023082331209736)) (node (lf 64325255864341) (lf 131953073193006) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556937) (lf 963875881829974080) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298226494919463764140) (lf 1130534362313244752) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10478164998020038606860) (lf 13423108168) (lf 9076770958549554233392) (lf 10478164998020038606860)) (node (lf 136902151184565) (lf 16644735060) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076770979996205891734) (lf 1130504670667014152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641205941) (lf 5460875833932270125068) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 127005338427527) (lf 1080958479508570156) (lf 127005338427527) (lf 127005338427527)) (node (lf 12819226783) (lf 1134993975838097438) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 936833944174329870) (lf 16980353237) (lf 16980353237)) (node (lf 8389533761) (lf 9003074034455920082956) (lf 8389533761) (lf 8389533761)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 8781316789903305113614) (lf 286725)) (node (lf 12416589991) (lf 94568939765804) (lf 12416589991) (lf 12416589991)) (node (lf 11806208975238779568176) (lf 963857190132301854) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9298167940976408625308) (lf 137998239596558) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 5033287691) (lf 3522861) (lf 8781325800401094754324) (lf 5033287691)) (node (lf 91276186993368266130636814) (lf 138555109695612) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5302231115) (lf 8855337970971087274030) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 891803996086911014) (lf 7449944167) (lf 7449944167))) (node (node (lf 82814444134824463330082835) (lf 3539291) (lf 6494001601647080685604) (lf 82814444134824463330082835)) (node (lf 93091568025198314593222676) (lf 105565196386356) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131955422757064) (lf 7822338331533634011208) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856700463) (lf 129752774836328) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12684861581) (lf 1597518) (lf 972878681561825336) (lf 12684861581)) (node (lf 499755) (lf 16644751446) (lf 499755) (lf 499755)) (node (lf 48934106603593) (lf 972862740790706184) (lf 48934106603593) (lf 48934106603593)) (node (lf 9298276040563618513076) (lf 7305550241306580729868) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1335443) (lf 3326217) (lf 738668411193950222) (lf 1335443)) (node (lf 7181000715) (lf 1008905283517022260) (lf 7181000715) (lf 7181000715)) (node (lf 1459221260487163908) (lf 9297969755648862617644) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 53332690018385) (lf 828747553519894548) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552835723) (lf 3359035) (lf 8781442893991406600212) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 123155772080156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871693) (lf 1008901982499110958) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282160193960349040712) (lf 936845489918836784) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525670547) (lf 3342697) (lf 7305739405685070168100) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 117659958689846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852466261) (lf 9298239989218691383372) (lf 7852466261) (lf 7852466261)) (node (lf 7584211049) (lf 7674476113383164837896) (lf 7584211049) (lf 7584211049))) (node (node (lf 15100797085) (lf 734173611149213724) (lf 1062963868517335120) (lf 15100797085)) (node (lf 1466539) (lf 7527046286976412385308) (lf 1466539) (lf 1466539)) (node (lf 1008925627905638600) (lf 698140415009931276) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 136905775440055) (lf 6051207673089068548108) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 10000375941) (lf 3293461) (lf 7674638246268285353998) (lf 10000375941)) (node (lf 90671650296583557193433100) (lf 918844288233209928) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575395639430) (lf 1117004869317263404) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13060808272824844976162) (lf 1130512368188047382) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 3154370575) (lf 3162439) (lf 9076536757075279380502) (lf 3154370575)) (node (lf 12953460911) (lf 131951999451166) (lf 12953460911) (lf 12953460911)) (node (lf 61028197556295) (lf 900819989488533558) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930605) (lf 972878684984377400) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10256777044239291965458) (lf 3449251) (lf 8781623046772594769956) (lf 10256777044239291965458)) (node (lf 93696104730988573316399126) (lf 112163608428616) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587207) (lf 1008923972731666518) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507124990128) (lf 7674521149379438624776) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1351717) (lf 1134996726765027356) (lf 1351717) (lf 1351717)) (node (lf 8389107741) (lf 1134992876326469660) (lf 8389107741) (lf 8389107741)) (node (lf 1810587) (lf 972862741059141644) (lf 1810587) (lf 1810587)) (node (lf 136905708208312) (lf 7969741114352389636108) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 7969930266636251168782) (lf 10134560903)) (node (lf 8707709976289488486564) (lf 16644595790) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973286921) (lf 8264952088618760306734) (lf 5973286921) (lf 5973286921)) (node (lf 1876069) (lf 1130512369127571492) (lf 1876069) (lf 1876069))) (node (node (lf 3288457225) (lf 3244369) (lf 9002803823975835500566) (lf 3288457225)) (node (lf 16308953267) (lf 138550008840236) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192783) (lf 7896107289032050409536) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091597) (lf 1062958374113345606) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 253979) (lf 3244417) (lf 8781623047872106397734) (lf 253979)) (node (lf 1405158271937331252) (lf 13691240524) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 119311441649815) (lf 1130481580922486792) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936101522781798484) (lf 8707800026287440527368) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10847144912193109418018) (lf 878297596391964716) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4228309039) (lf 9297942726354516951070) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 1130485979371716622) (lf 6241820749) (lf 6241820749)) (node (lf 1139548160517701820) (lf 7969885229540465754124) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 6789077437138304417806) (lf 1106053)) (node (lf 11879620745) (lf 918841538044854318) (lf 11879620745) (lf 11879620745)) (node (lf 12953559217) (lf 1135043456143425566) (lf 12953559217) (lf 12953559217)) (node (lf 6510338079) (lf 1071941932995690510) (lf 6510338079) (lf 6510338079))) (node (node (lf 11476787339) (lf 3506479) (lf 6789140490831622602772) (lf 11476787339)) (node (lf 131403519221931) (lf 138551552360572) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980235) (lf 918829989951537198) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 1130522264866586662) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013723795) (lf 3473761) (lf 7969741127546529169444) (lf 12013723795)) (node (lf 134702322573461) (lf 116560312827956) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 8855392028460266979400) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 138005219033192) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10551816850382935736334) (lf 15033172003) (lf 8707800060372300988486) (lf 10551816850382935736334)) (node (lf 516139) (lf 16644833376) (lf 516139) (lf 516139)) (node (lf 1549291054346977352) (lf 1062934733338279944) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9298276040562678857908) (lf 8707502790911056789516) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 872488965) (lf 3211535) (lf 9076536752677232869390) (lf 872488965)) (node (lf 11745452171) (lf 918841539252813888) (lf 11745452171) (lf 11745452171)) (node (lf 56630687899719) (lf 7822284272944942678060) (lf 56630687899719) (lf 56630687899719)) (node (lf 12986944728738600517712) (lf 137998642249748) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552966797) (lf 3522875) (lf 936830093333495828) (lf 112711552966797)) (node (lf 35737416622125) (lf 10470015004) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472298815690) (lf 7822338320538517733428) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1621357445551800392) (lf 96767425970224) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 810733704834072708) (lf 3285391) (lf 9076626836764408348708) (lf 810733704834072708)) (node (lf 65424767508531) (lf 138550679928886) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400632852) (lf 117656200593486) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 9076428662987640897544) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15033680028) (lf 783715955829489692) (lf 8781713142954398154832) (lf 15033680028)) (node (lf 2056347) (lf 9297942725255005323292) (lf 2056347) (lf 2056347)) (node (lf 778333) (lf 747682759690207244) (lf 778333) (lf 778333)) (node (lf 1117028513516011702) (lf 675616916899020812) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 1105927) (lf 3375389) (lf 9002803819577788989454) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 1135017070347386952) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028807) (lf 1117010366875484204) (lf 7047028807) (lf 7047028807)) (node (lf 1876163) (lf 1062934734277804054) (lf 1876163) (lf 1876163))) (node (node (lf 81605370723245044522893318) (lf 3342663) (lf 7969741119849947774998) (lf 81605370723245044522893318)) (node (lf 16174686381) (lf 95669054717996) (lf 16174686381) (lf 16174686381)) (node (lf 61028197523471) (lf 1008906378532208694) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 1130533261190987832) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171532435) (lf 3391869) (lf 1098968476817358884) (lf 118208171532435)) (node (lf 135802102669479) (lf 123158724870216) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907527) (lf 1117024664016519264) (lf 65427317907527) (lf 65427317907527)) (node (lf 132506990543024) (lf 7674593206973476683784) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 11611185285) (lf 774708756708950046) (lf 11611185285) (lf 11611185285)) (node (lf 16980123837) (lf 1117015863359963164) (lf 16980123837) (lf 16980123837)) (node (lf 1826971) (lf 76974069186572) (lf 1826971) (lf 1826971)) (node (lf 1040507) (lf 7305703363693911605260) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 972855591817641998) (lf 11208351879)) (node (lf 8707709976289488437388) (lf 1080987068958376032) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874249) (lf 8264961095818015064110) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 1130517866685792292) (lf 7047258149) (lf 7047258149))) (node (node (lf 5435924489) (lf 3408215) (lf 7969822184643240591382) (lf 5435924489)) (node (lf 31339638579237) (lf 105564793733166) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192781) (lf 1008911876090347584) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 1130537660177088582) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1302683) (lf 11544059948) (lf 891809490222497840) (lf 1302683)) (node (lf 106115288719541) (lf 16107044942) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 1130485978969063432) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641320661) (lf 972852293282758664) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745419399) (lf 900827139401121836) (lf 11745419399) (lf 11745419399)) (node (lf 8523341871) (lf 864777995108745246) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 747682759824424974) (lf 6241755165) (lf 6241755165)) (node (lf 8523849841) (lf 8707800028486463782924) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 8707538820807587446798) (lf 1597573)) (node (lf 96768164659336) (lf 1008913530592428078) (lf 96768164659336) (lf 96768164659336)) (node (lf 1663171) (lf 7527055302971760164908) (lf 1663171) (lf 1663171)) (node (lf 8523604047) (lf 1130538755930636302) (lf 8523604047) (lf 8523604047))) (node (node (lf 1155085) (lf 3391797) (lf 738671709728833556) (lf 1155085)) (node (lf 131403519221903) (lf 98966515908636) (lf 131403519221903) (lf 131403519221903)) (node (lf 5167996941) (lf 95665967972398) (lf 5167996941) (lf 5167996941)) (node (lf 6912794663) (lf 1130533259983028262) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 3195235) (lf 6789194542823244169252) (lf 1220629)) (node (lf 134702591025301) (lf 16644472884) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 136353132691532) (lf 16309199059) (lf 16309199059)) (node (lf 131957436268718) (lf 1130537662727225452) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 86441664369572064459407374) (lf 16107724912) (lf 8707836089169320017990) (lf 86441664369572064459407374)) (node (lf 1548467) (lf 138554572243056) (lf 1548467) (lf 1548467)) (node (lf 136903762043093) (lf 1098963530357309448) (lf 136903762043093) (lf 136903762043093)) (node (lf 69826975162423) (lf 6789068428839538032652) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 2483134469) (lf 3457297) (lf 7674593210272011567118) (lf 2483134469)) (node (lf 26941055131685) (lf 1008913531800387648) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027736550504451858438) (lf 1116998272247398444) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15101305049) (lf 1130538756333289492) (lf 15101305049) (lf 15101305049))) (node (node (lf 918828892453707914) (lf 3473729) (lf 6125057705276382412822) (lf 918828892453707914)) (node (lf 7583703087) (lf 100066161770526) (lf 7583703087) (lf 7583703087)) (node (lf 1062970472097464460) (lf 1135006070466002996) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726091) (lf 1071953478740197424) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957683957892) (lf 3195253) (lf 9076689887159191650340) (lf 7822230220957683957892)) (node (lf 65424767508503) (lf 12885540928) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771093) (lf 138555109113934) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584161873) (lf 7674485120582419595272) (lf 7584161873) (lf 7584161873))) (node (node (lf 15033958556) (lf 878307490923020316) (lf 15033958556) (lf 15033958556)) (node (lf 4362575917) (lf 7896071240443822080028) (lf 4362575917) (lf 4362575917)) (node (lf 778315) (lf 1130500272888872972) (lf 778315) (lf 778315)) (node (lf 136905775554777) (lf 7674584201973245181964) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 828740403741523982) (lf 4764803079)) (node (lf 97318390243469) (lf 1080976071694614604) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 9298167914032467279916) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892547) (lf 1130538756467507222) (lf 1892547) (lf 1892547))) (node (node (lf 86871016292486) (lf 3457357) (lf 9002758787979561713686) (lf 86871016292486)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 8855446061760190873654) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873101) (lf 1107986673805738040) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 819742003734659206) (lf 3539325) (lf 7305739406784581795878) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 13422805064) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 1135030259856408672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662547) (lf 792708308187611144) (lf 16443662547) (lf 16443662547))) (node (node (lf 15369281669) (lf 107212987547678) (lf 15369281669) (lf 15369281669)) (node (lf 12684992669) (lf 136349911859228) (lf 12684992669) (lf 12684992669)) (node (lf 2056395) (lf 1130533258238197772) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 8707655913298387664908) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13356032135) (lf 3227943) (lf 9076870019049658892302) (lf 13356032135)) (node (lf 26941189316623) (lf 123156242088032) (lf 26941189316623) (lf 26941189316623)) (node (lf 119310502125705) (lf 819750798149206062) (lf 119310502125705) (lf 119310502125705)) (node (lf 958565) (lf 137999715991588) (lf 958565) (lf 958565))) (node (node (lf 1225023080049508360) (lf 3277145) (lf 891795196571336726) (lf 1225023080049508360)) (node (lf 33538930286613) (lf 116559910174766) (lf 33538930286613) (lf 33538930286613)) (node (lf 7583965257) (lf 8265105220901695832128) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368016167084) (lf 1062963871671484496) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10478020865789331144716) (lf 12215148598) (lf 8781587024572645507120) (lf 10478020865789331144716)) (node (lf 136902151184567) (lf 117661971955796) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002144061571270) (lf 792718755695558664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028053) (lf 1071931485487693832) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15503515783) (lf 107213927071788) (lf 15503515783) (lf 15503515783)) (node (lf 12953575583) (lf 963857187447881758) (lf 12953575583) (lf 12953575583)) (node (lf 16980386013) (lf 1130504671069667342) (lf 16980386013) (lf 16980386013)) (node (lf 8523751489) (lf 8707836057283482812428) (lf 8523751489) (lf 8523751489))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 6789140487533087719438) (lf 1597575)) (node (lf 1400875) (lf 1135002774548742190) (lf 1400875) (lf 1400875)) (node (lf 6778691661) (lf 8855220876281263800364) (lf 6778691661) (lf 6778691661)) (node (lf 15101321375) (lf 747682760227078164) (lf 15101321375) (lf 15101321375))) (node (node (lf 5167751181) (lf 3424567) (lf 8781397857995132813332) (lf 5167751181)) (node (lf 131403384938639) (lf 112160655638556) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315496973) (lf 963865986225324078) (lf 7315496973) (lf 7315496973)) (node (lf 16577781959) (lf 1130538757541249062) (lf 16577781959) (lf 16577781959))) (node (node (lf 46732801187861) (lf 3211625) (lf 792723701350400036) (lf 46732801187861)) (node (lf 134702322458773) (lf 109963377180726) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 1117010369022967884) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946281) (lf 5534653800828964536328) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12819095695) (lf 16912769148) (lf 1098987168515031110) (lf 12819095695)) (node (lf 1564851) (lf 16912466044) (lf 1564851) (lf 1564851)) (node (lf 123709622493385) (lf 698136016963354636) (lf 123709622493385) (lf 123709622493385)) (node (lf 13798700558169410289718) (lf 666609717644263436) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 303109) (lf 3522835) (lf 8781397854696597929998) (lf 303109)) (node (lf 26941055082509) (lf 136352529645632) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789314) (lf 1117002670293975084) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 843877) (lf 792718756635082774) (lf 843877) (lf 843877))) (node (node (lf 2080497675) (lf 3195205) (lf 7674584207470803320854) (lf 2080497675)) (node (lf 11216124835161333678124) (lf 10603839518) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 52232238784583) (lf 1117015864970575924) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941613) (lf 1107982275759226928) (lf 1941613) (lf 1941613))) (node (node (lf 47832446984211) (lf 3252619) (lf 8781587017975575740452) (lf 47832446984211)) (node (lf 65424633159703) (lf 131954281152576) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098997070630109332) (lf 1135043459767304276) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507192107185) (lf 7674512142180183867400) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1351843) (lf 1008895937198424092) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 7896125283639350624284) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 1130512367516958732) (lf 1827037) (lf 1827037)) (node (lf 136905708437720) (lf 9076536751577721241612) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 2617434119) (lf 3440927) (lf 891790798524825614) (lf 2617434119)) (node (lf 103915460010125) (lf 1135019269370642508) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973352521) (lf 1080958477025542188) (lf 5973352521) (lf 5973352521)) (node (lf 1925283) (lf 1130500274499485732) (lf 1925283) (lf 1925283))) (node (node (lf 783713206178758790) (lf 3408207) (lf 7969786155846221561878) (lf 783713206178758790)) (node (lf 12282405043) (lf 117659287601196) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 1080963974583681078) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307900154029) (lf 972886381565771846) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963870386419851398) (lf 3441023) (lf 8781541983078813581350) (lf 963870386419851398)) (node (lf 9076653869361651826838) (lf 123158993305676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 129752774959212) (lf 119311441748167) (lf 119311441748167)) (node (lf 16309182643) (lf 7969885227341442498568) (lf 16309182643) (lf 16309182643))) (node (node (lf 8412526040113556504708) (lf 1134996726899245086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 7084333437505344225310) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 1130538755796418572) (lf 6510321749) (lf 6510321749)) (node (lf 114852565098911132447113276) (lf 7305739392490930634764) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13490004103) (lf 3375405) (lf 6789077440436839301140) (lf 13490004103)) (node (lf 61026049810471) (lf 1135039060579942512) (lf 61026049810471) (lf 61026049810471)) (node (lf 118760746303624) (lf 8855301942174068244526) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906676901) (lf 792724804284579878) (lf 15906676901) (lf 15906676901))) (node (node (lf 1204243) (lf 3391835) (lf 9076734915458884042774) (lf 1204243)) (node (lf 64324987297813) (lf 16644423726) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178579145) (lf 1117015865775882304) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007367613317292) (lf 118757658525784) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 85837127663780156267462668) (lf 13423370312) (lf 7674737348549831868472) (lf 85837127663780156267462668)) (node (lf 16711622837) (lf 138552693194836) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 891797947497889800) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641074869) (lf 5534662810227242549260) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8486322024707295297670) (lf 1080971124496269356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 86869874950174) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 1130517865209397262) (lf 14832803997) (lf 14832803997)) (node (lf 8389402689) (lf 6051198666989325418510) (lf 8389402689) (lf 8389402689)))))) (node (node (node (node (node (lf 155655) (lf 3195139) (lf 6051207674188580175886) (lf 155655)) (node (lf 11879637129) (lf 864786796906020910) (lf 11879637129) (lf 11879637129)) (node (lf 12953575609) (lf 8855446048566051340318) (lf 12953575609) (lf 12953575609)) (node (lf 6510338135) (lf 1062934733740933134) (lf 6510338135) (lf 6510338135))) (node (node (lf 80396297311661228071944203) (lf 3359023) (lf 9076473705580984451092) (lf 80396297311661228071944203)) (node (lf 91277957943850287122169894) (lf 16644333694) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7181295691) (lf 1117002670428192814) (lf 7181295691) (lf 7181295691)) (node (lf 7986815079) (lf 1130512369261789222) (lf 7986815079) (lf 7986815079))) (node (node (lf 10134659219) (lf 3318163) (lf 6789149506826970382372) (lf 10134659219)) (node (lf 101716973740197) (lf 109963242962996) (lf 101716973740197) (lf 101716973740197)) (node (lf 131956429430988) (lf 1080973869248528456) (lf 131956429430988) (lf 131956429430988)) (node (lf 61030076637231) (lf 138004547862632) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14832345229) (lf 14228414548) (lf 8781623057767711047736) (lf 14832345229)) (node (lf 499739) (lf 138552827412566) (lf 499739) (lf 499739)) (node (lf 53332287348809) (lf 1130522262853320712) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298276040563618382004) (lf 7674485122781442850828) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1597587) (lf 3358987) (lf 8707601871202370748430) (lf 1597587)) (node (lf 11745468587) (lf 136351522775092) (lf 11745468587) (lf 11745468587)) (node (lf 1459221260487196676) (lf 810742499382820908) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 53332555800657) (lf 1130504671472320532) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 95118293049477) (lf 3391803) (lf 7674737328758622568468) (lf 95118293049477)) (node (lf 8781505959783715618958) (lf 131951865233436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960662733) (lf 136351119818798) (lf 130306960662733) (lf 130306960662733)) (node (lf 1621357445551800420) (lf 1130517867491098672) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 99516339626117) (lf 3195245) (lf 7674674287159932289060) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 123157516910646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973385237) (lf 136353133084748) (lf 5973385237) (lf 5973385237)) (node (lf 62129856913489) (lf 7969624018563054534664) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15101075615) (lf 878288799225069596) (lf 1071971067906293840) (lf 15101075615)) (node (lf 2056371) (lf 7895981168451274506268) (lf 2056371) (lf 2056371)) (node (lf 1117015867454570708) (lf 1130485979237498892) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905775308983) (lf 6124994649384040972300) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 11074117765) (lf 3162391) (lf 7969786151448175050766) (lf 11074117765)) (node (lf 90673421238059478307651620) (lf 109962102161480) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 1135001672419491884) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 1130517865746268182) (lf 1892581) (lf 1892581))) (node (node (lf 5301854223) (lf 3211591) (lf 6494001593950499291158) (lf 5301854223)) (node (lf 16174686383) (lf 16644292638) (lf 16174686383) (lf 16174686383)) (node (lf 43435743043599) (lf 8265060179407863906358) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722466349) (lf 101165472481336) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10256777044238822162438) (lf 3187075) (lf 9076770951952484466724) (lf 10256777044238822162438)) (node (lf 101717107957927) (lf 13422411848) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 1080981566769725526) (lf 65426915254343) (lf 65426915254343)) (node (lf 1085498367919390896) (lf 675614717875765256) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10773348923200854310916) (lf 1135014318951071772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559221) (lf 8265096193911231774748) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 1130522263121756172) (lf 1827027) (lf 1827027)) (node (lf 136905573990584) (lf 747674510937079820) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 936826794798612494) (lf 11208302727)) (node (lf 8707655931444491223180) (lf 138551552344142) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047028745) (lf 7084369475098456277038) (lf 7047028745) (lf 7047028745)) (node (lf 7315726437) (lf 936838887815544859) (lf 7315726437) (lf 7315726437))) (node (node (lf 5435940873) (lf 3424597) (lf 9076590800270807924758) (lf 5435940873)) (node (lf 16308920467) (lf 11543756844) (lf 16308920467) (lf 16308920467)) (node (lf 6510223439) (lf 7822338327135587500096) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091565) (lf 1130533262130511942) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 221203) (lf 10940022812) (lf 8707691961886615994416) (lf 221203)) (node (lf 171527639580724) (lf 14227767374) (lf 171527639580724) (lf 171527639580724)) (node (lf 135804250415255) (lf 698139315229851656) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724904574675183108148) (lf 8781587002582412951560) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10847144907794593103878) (lf 810742501865848876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4228309023) (lf 783713205037154334) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 738668406630473742) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 891789699013197836) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 7305586271203111387150) (lf 1138821)) (node (lf 12416491657) (lf 107214061289518) (lf 12416491657) (lf 12416491657)) (node (lf 12953526449) (lf 136350046076958) (lf 12953526449) (lf 12953526449)) (node (lf 6376054863) (lf 1130534357884059662) (lf 6376054863) (lf 6376054863))) (node (node (lf 13624270987) (lf 3522863) (lf 7305649324896429572116) (lf 13624270987)) (node (lf 97318524477583) (lf 86871887822876) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053954476615417994) (lf 1008901980485697582) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927719) (lf 91269867831334) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161207443) (lf 3490145) (lf 747687705076613156) (lf 14161207443)) (node (lf 103916265447573) (lf 117659824472116) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 1117010368754532424) (lf 5839167571) (lf 5839167571)) (node (lf 131957436268774) (lf 1071986464089030764) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10551960965571011592206) (lf 15033720928) (lf 9002947965552190685254) (lf 10551960965571011592206)) (node (lf 417835) (lf 138553498501216) (lf 417835) (lf 417835)) (node (lf 1549291054346960968) (lf 1130533257969762312) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3244303) (lf 6494001589552452780046) (lf 1409359877)) (node (lf 15772016811) (lf 105564055650368) (lf 15772016811) (lf 15772016811)) (node (lf 47833655336967) (lf 7896071249239915102252) (lf 47833655336967) (lf 47833655336967)) (node (lf 15101321433) (lf 1062934734143586324) (lf 15101321433) (lf 15101321433))) (node (node (lf 774704907278172292) (lf 3350935) (lf 972858890352525332) (lf 774704907278172292)) (node (lf 3288719405) (lf 94568603549726) (lf 3288719405) (lf 3288719405)) (node (lf 990906280989769868) (lf 8265060178308352278580) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1621357445551784008) (lf 138000521297968) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 954848892909928580) (lf 3482023) (lf 7674737337554715590692) (lf 954848892909928580)) (node (lf 65425170178103) (lf 12214845494) (lf 65425170178103) (lf 65425170178103)) (node (lf 134704738771155) (lf 1080987063388209230) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129722695729) (lf 6124958618387998687240) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 123158188507292) (lf 878297595318222876) (lf 1062968266563846232) (lf 123158188507292)) (node (lf 9224227824150015983770) (lf 783712105525526556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761931) (lf 1130494775330652172) (lf 761931) (lf 761931)) (node (lf 9150697582724241866934) (lf 6125057699778824273932) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 9076590795872761413646) (lf 1006706695)) (node (lf 90673421238059478307602444) (lf 109964250038344) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 4899528713) (lf 963864886713696300) (lf 4899528713) (lf 4899528713)) (node (lf 1876131) (lf 1130533258909286422) (lf 1876131) (lf 1876131))) (node (node (lf 96217938911371) (lf 3162443) (lf 747680008495218710) (lf 96217938911371)) (node (lf 132504104607917) (lf 98967589650476) (lf 132504104607917) (lf 132504104607917)) (node (lf 100949364644900102929465414) (lf 1080963973643878454) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824881924623630630988) (lf 1130534360702631992) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 100615985488007) (lf 3416479) (lf 7305703377987562766374) (lf 100615985488007)) (node (lf 135802102669463) (lf 131954818023496) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 1080987064327864416) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 7305703361494888349704) (lf 7986913395) (lf 7986913395))) (node (node (lf 15369347237) (lf 878296495940796446) (lf 15369347237) (lf 15369347237)) (node (lf 12685058221) (lf 9298167905236374257692) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 137998105378828) (lf 1728715) (lf 1728715)) (node (lf 1007731) (lf 7674638245168773726220) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 8781623034677966864398) (lf 13355835527)) (node (lf 1433647) (lf 136354475565152) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 8855256906177794457646) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852630117) (lf 90166933094427) (lf 7852630117) (lf 7852630117))) (node (node (lf 5436219405) (lf 3424599) (lf 828744801788035094) (lf 5436219405)) (node (lf 31339638579221) (lf 109962840309806) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223437) (lf 136352327385152) (lf 6510223437) (lf 6510223437)) (node (lf 130307497500845) (lf 1130538759688732742) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269907) (lf 11677319203) (lf 9076689893756261417008) (lf 1269907)) (node (lf 12416639157) (lf 2031694) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 738675560167014408) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320629) (lf 8707836055084459556872) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15503581351) (lf 918828892922937388) (lf 15503581351) (lf 15503581351)) (node (lf 8523341855) (lf 900806792127774750) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 1130494775464869902) (lf 8389369885) (lf 8389369885)) (node (lf 8523849825) (lf 8781587004781436207116) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 8781325797102559870990) (lf 1138823)) (node (lf 101166211170440) (lf 1080959579020197934) (lf 101166211170440) (lf 101166211170440)) (node (lf 1728707) (lf 783720898397323308) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 698140415546802196) (lf 6375989279) (lf 6375989279))) (node (node (lf 3020005381) (lf 3424565) (lf 8781388850795878055956) (lf 3020005381)) (node (lf 96218744414351) (lf 100066027552796) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241787981) (lf 8265096203806836424750) (lf 6241787981) (lf 6241787981)) (node (lf 16577847527) (lf 1071947981182058534) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004465171) (lf 3309923) (lf 7305703376888051138596) (lf 29139004465171)) (node (lf 103915996881045) (lf 138550545711156) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 8265096220299510841420) (lf 14295916691) (lf 14295916691)) (node (lf 131957436235950) (lf 1130538762775740532) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10671546511) (lf 2031651) (lf 8781623065464292442182) (lf 10671546511)) (node (lf 1548459) (lf 16107159664) (lf 1548459) (lf 1548459)) (node (lf 123709622509769) (lf 1130537656016338952) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975031351) (lf 7305577262904345001996) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 106501) (lf 3490065) (lf 7969741115451901263886) (lf 106501)) (node (lf 59926672416811) (lf 1080969474624847936) (lf 59926672416811) (lf 59926672416811)) (node (lf 127008023060679) (lf 7527172396562072010796) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101305041) (lf 738675561106538518) (lf 15101305041) (lf 15101305041))) (node (node (lf 7527046286980775231620) (lf 3506497) (lf 6493992586751244533782) (lf 7527046286980775231620)) (node (lf 4362477613) (lf 105563719991326) (lf 4362477613) (lf 4362477613)) (node (lf 1062970472298815628) (lf 98964502855732) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15906726059) (lf 1130534360165761072) (lf 15906726059) (lf 15906726059))) (node (node (lf 954862087519248516) (lf 3277173) (lf 7969930278730879074340) (lf 954862087519248516)) (node (lf 30239992635415) (lf 116561118134336) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269854716114) (lf 16644030542) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7584161841) (lf 7969633025762309292040) (lf 7584161841) (lf 7584161841))) (node (node (lf 303139) (lf 918823944650850332) (lf 303139) (lf 303139)) (node (lf 4362575901) (lf 1116998271173656604) (lf 4362575901) (lf 4362575901)) (node (lf 1007711) (lf 828747552983023628) (lf 1007711) (lf 1007711)) (node (lf 136905775554745) (lf 7969732107153134878732) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1543626759) (lf 3522845) (lf 8781478919489890746382) (lf 1543626759)) (node (lf 130304007577765) (lf 1080976073842098252) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745223) (lf 1008900882987483180) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892515) (lf 747687708499165220) (lf 1892515) (lf 1892515))) (node (node (lf 95667109314694) (lf 3490125) (lf 9076545764274534137878) (lf 95667109314694)) (node (lf 3691421747) (lf 112161729380396) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929432590) (lf 9298167919530025418806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 1130538758749208632) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963857191810515078) (lf 3359103) (lf 7674737338654227218470) (lf 963857191810515078)) (node (lf 9076653869361651925158) (lf 13690847308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 137997836312584) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443662515) (lf 7674674271766769500168) (lf 16443662515) (lf 16443662515))) (node (node (lf 99517413499013) (lf 1008913529518686238) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091053) (lf 6420241643651337650206) (lf 16980091053) (lf 16980091053)) (node (lf 1663131) (lf 1071941932861472780) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 8781442889593360089100) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1122313) (lf 3260711) (lf 6051207677487115059220) (lf 1122313)) (node (lf 61026184060967) (lf 123158389571680) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311039013001) (lf 7379562416274619760686) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564517) (lf 1062939682415673380) (lf 7852564517) (lf 7852564517))) (node (node (lf 1225023082331226124) (lf 3293529) (lf 8707754997987748134934) (lf 1225023082331226124)) (node (lf 31339638464533) (lf 117659421818926) (lf 31339638464533) (lf 31339638464533)) (node (lf 7584096337) (lf 8855401031261475225664) (lf 7584096337) (lf 7584096337)) (node (lf 8855504637150434525356) (lf 1130533262801600592) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10478164980977407000588) (lf 12886237248) (lf 972874283515314224) (lf 10478164980977407000588)) (node (lf 16711622839) (lf 123159530176596) (lf 16711622839) (lf 16711622839)) (node (lf 8191327264458147414166) (lf 1130500272620437512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028021) (lf 1098953083654569992) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100617059360903) (lf 1008900885470511148) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292335) (lf 1008893184392675358) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 891797947900542990) (lf 15101304989) (lf 15101304989)) (node (lf 8523620417) (lf 1062926485121990668) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 1204363) (lf 3211529) (lf 7305649321597894688782) (lf 1204363)) (node (lf 3154485291) (lf 1135014320159031342) (lf 3154485291) (lf 3154485291)) (node (lf 1459221260487196744) (lf 9297942734051098345516) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 14967038111) (lf 1130494775867523092) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217805837) (lf 3178809) (lf 7305703368091958116372) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 10469621788) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947084) (lf 8855446057362144362542) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 1130504673351368752) (lf 16577781927) (lf 16577781927))) (node (node (lf 10182836931262867980292) (lf 3228009) (lf 8781442902787499622436) (lf 10182836931262867980292)) (node (lf 6936804533563976614036) (lf 112162400469046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 963882478899740748) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 6124949611188743929864) (lf 7584211053) (lf 7584211053))) (node (node (lf 14966579343) (lf 16913031292) (lf 1107994367903989830) (lf 14966579343)) (node (lf 1564843) (lf 7895918118056491204636) (lf 1564843) (lf 1564843)) (node (lf 136904298930389) (lf 698139315498287116) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775538391) (lf 8707529812508821061644) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 9463472261) (lf 3178773) (lf 9076545759876487626766) (lf 9463472261)) (node (lf 59926672416805) (lf 1135012670153392192) (lf 59926672416805) (lf 59926672416805)) (node (lf 963880284776317062) (lf 9298059827641410191404) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 942181) (lf 1130500273559961622) (lf 942181) (lf 942181))) (node (node (lf 3154239499) (lf 3260741) (lf 7969732112650693017622) (lf 3154239499)) (node (lf 11879702701) (lf 116558836432926) (lf 11879702701) (lf 11879702701)) (node (lf 61028331806791) (lf 1008905281033994292) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792478797) (lf 1130538758212337712) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47832447049751) (lf 3277175) (lf 9002947946860493013028) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 16644571200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364884) (lf 136353669955668) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507191877809) (lf 8781316786604770230280) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1368227) (lf 1080953531236483100) (lf 1368227) (lf 1368227)) (node (lf 8389107765) (lf 8265060165114212745244) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 936825693675937804) (lf 1810643) (lf 1810643)) (node (lf 136905708437688) (lf 6494001588452941152268) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4764917767) (lf 3473695) (lf 8707754993589701623822) (lf 4764917767)) (node (lf 130304812884133) (lf 112161125810252) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047094345) (lf 1135043457082949676) (lf 7047094345) (lf 7047094345)) (node (lf 1990851) (lf 828752501791981604) (lf 1990851) (lf 1990851))) (node (node (lf 1006739465) (lf 3457359) (lf 792716004769005590) (lf 1006739465)) (node (lf 12148170899) (lf 123156845821996) (lf 12148170899) (lf 12148170899)) (node (lf 5436465229) (lf 1135043457754038326) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091621) (lf 1130522267014070342) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7896026205551422750854) (lf 3473791) (lf 9076689888258703278118) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 131955086458956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 698134917183275016) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056519836713138) (lf 891787499989942280) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1368103) (lf 1135014319085289502) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 7895990176750040891422) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 698139315632504846) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703836) (lf 7674674273965792755724) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13490004101) (lf 3391789) (lf 7674521155976508391444) (lf 13490004101)) (node (lf 34637770711055) (lf 131952335110256) (lf 34637770711055) (lf 34637770711055)) (node (lf 972891882211819656) (lf 900815588220796974) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16443547813) (lf 1130500274633703462) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 3440987) (lf 972859989864153110) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 138550143057966) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353741) (lf 9298239982621621616704) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 138003205652568) (lf 1957999) (lf 1957999))) (node (node (lf 10537312397) (lf 13691543628) (lf 7969885253729721565240) (lf 10537312397)) (node (lf 16711688377) (lf 14228111444) (lf 16711688377) (lf 16711688377)) (node (lf 9076798001593970114710) (lf 1130512367248523272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461525) (lf 6051171644292049518604) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11879637157) (lf 136350985904172) (lf 11879637157) (lf 11879637157)) (node (lf 4362592305) (lf 1117009266424315934) (lf 4362592305) (lf 4362592305)) (node (lf 16980353229) (lf 972862741193359374) (lf 16980353229) (lf 16980353229)) (node (lf 7584096321) (lf 6124985643284297842702) (lf 7584096321) (lf 7584096321)))))))
set_option maxRecDepth 524288 in
private def p35181 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4364863900b24860a7414b829b08e2438c86e90df24f641ec93ed27d040221bc85b527d80a2437c02990c7037e38fc03b821b24ea012428f852521ca0c7433f81dd026604dc1ea8109075d49ee2939274a09b03ac076807900a60154027804d247a410c81784130d42494c2228573209e4114800c009000211c482390490cd61a1c930809d0d5624744048867117a071c212901b0a3e149c2929001209a49e6083927780920c74099523d832e48f2437c6850cd6002400092290d56027449281c71027204c437409382e2024a93ac0010cd61a1493852738cd649c6355926fa3ee1092936c58b240623cc4a4809b10820482925c58b23fe1092801d00f051e432240bc29120ea205c82a924b200541d6930922920e949ae49688f4a4cb1d5c1745263811e035292fc413087d4976808828f2195494e2098440a4874364209925ea4831a6491ac6a10541482e209925c92d30b1c2844817851e07fc8124815a41605cc4b4809500f203b4075924324ca026c0d682c502c60fcc137805100aa013c02692412492063442e885f102a205c44e88df24a62b5c5ab83c9044e185c26b86ff054248d41525253858a494c56a83c923c61ba43788b5516a61fb45a74c5b8fe61fbc62d524b85ee4822924d1f51be148b61cb82a482bf007c0af521387e6104242cd24910b1482e932896924860ca407580ed012a01440298055009e0134162920b09221254925816b079606a41f99213044e098c8f19263044e0fcc283922d0e760804150524b858a0fcc5478a9102ca06341e4822710ba476c40a8a95113a0b5c925833ea4c73a9c86d9257075d484e5578adf15b205940c6860d24d1482e93282c512d2490c07580ed00f20254931920b15362b545a283cb0352478c9098b4ca4d31344933d21910bd48b61f9922ca4cb25a4921832901d603b403c809500a2014c02a804d013202741629263241625f454d8b4502d60f2c300818924aa497a905c04d009e014419482c52416411486d923d81aa007c0aa520b809a013c029805106520b1493281a9079605ac1f9923d02ca063442e8815113a482c06a9235003e0554863520b80a20154027804d2016410c905815ca46b0ca40288053009a035414b801f02aa38fc91a523da47a2aec3f984fd1589499654e81ad24a748bc27d9252a397472c46f5263955a0f2c0b5804d009e014c0288329058a0fcc9158b6502ca0634300885d0312205492a889d218e38fc8058297246b437c1d7926105aa0d12905d0490ae64984827496981d603b403c8095241648d44b452138dd21fcc5a74969858a068c0d383f300a2014c02a804f009a25a44b38a9124260f24113849104c6478c0e681cf24c64114821902f054a1a8439d86b30e1d498e113816d032e033c86d90d9218e38fc28380290d420ebc36b82e70cc548d604d9213858a01440298055009e013491a900b208640bc20986a120924984909904ea4c31a1c8fc523580a2014c0cb90c7053a437c91490e2a41703ac07680790132027490581a3058a2a7454d896903160144029804f246a498486d90c7201613f414e8aa70e02438a930c05300aa013c0268197208640bc3508445209215cc827879523f1497e86c90c724bb1a84220525b837e07f292cc3c70821495e0868154a4ab041c0aa5253a08a123406a524f956e069454c524992b22422921d24307ba0fa45a1412582520494014524387ce0f9407580ed00f2013c02692432492490604a81a7247e2abc558809b07920b048f192411576123425080d52089492604c923ea487492404a92430136493a928c5f90a71493e1f283e916020fa45c88ae716ca0f2416091e30dd21bc4926cb970ff22e72925c3610821492604c9242a48f1a74922c4130889490e1f483e7245549060d38abb245e2ae291fc1a703522a3a91ecaa503462b0a91dc41324731a8422252378ff22dc291acabd03462a7a919c1bf0d4207f2918c8bd12922282917c5f309f612ba916c3c9082148ae9058acaa4531a148fc522786fe2e6a46dc95911b548964968842925324f449452238be612ba4b2c93d12c948863e987e4a43f00042c791ff084148764a488bc91d72564475521b906e242a90cc81711bd485e485887f929e21fa90ac81511dd484e2b98444a4230b14208520f959648365a1920b83462ab2904c009000219e421181c9240f2304483886ca40b0b141e491e2a407000421092018b1647fe45e894911e547f644b894510a147ee1bf87c4a3f3000433584230d5647de45e8949123947d60b6817101a947ce11382a0a3e3089c37781cf04c947be32986590e1d47b632386490e1d47ae8de8952a3d31a5c3d551e7874a0aa28f2c1c103860eba8f1c22704d147861cb82a0a3bf01ac06a51dd902e20d407b484f916620de4a7884e9033206441b51db83960f3c1314895929e22528ecc415082e17628ebc4a30bb147561e185ef2375474e2878554a3a31b1412551cf844e0f3c1d751cd82c617bc0bc488f90ca1c5e4a388708e2b1c54328871681b3036400b80da9037206c4474913900a244c32251cb925e257a8e4c28912be222e497888a910f256444351c78a2614ea4a6c94f1299471645891c392b221628e0c96110c32444430495792b2255a8dfc3cf04c946f640c8854a377058c04c817b237303dc8dbc84f129e20ca8dac48b0959) (ReplayFast.packedGroup 6 0x49c4809425f8d42104c2b880eb00a2014c02a804f009a402c921844508e2437c2a190dd04be036c06b808d0ae20144075807921be49ec83d804f2016067471e927c84bf15c4028804f01d6402c03c829705361a1471f8e3d037e47e481c886f24da127429290b720f643848728049063a19ec0ee81eb04be0ebc08492648ae303ac076805300aa013c0268571206e41648b49157032e415281bc57101d6014c02a804f206e453c819904322ba0a54942505f858a06ca821d0430ae2014c02a903720be45541a7915f0fd20ddc5cd505f8ae240dc40a807900a601540279033032e013406a801f02ae150c82f880b1242426c8ad505f914623d41b483fd0366188c31c858d22b1410e2b8805300aa013c81b9291206540de2b880eb00aa013c02681bf206e410c83a906105221a6c0fe905d06a6418c3438055009e03ac821905d102a01e4004800103fe081480f90510cda1aac48e89211012202c43388a3038e0da4119824307fa0b4c3a0905ea0eb15c40758055009e40dc83a9042a2a31a7c3e25037809a40da84dc6850e4a1ab282ac28f01b540fe046829701a540de94281eb247940d61e581ac900b227c4518805101624ec49088df8f3a18fc355457181d603b4029804f009a237c81b9151206a15c481ec19702ae40ee00f80d48ae33a2c744856b0ae2065c94292630bb20b140d985f7035540e60009272a06f237c02780532136013481b903901d640bc2098079088a191c32886830d3247e481e8491093a21bc81d9295203140de84d8053009e237c2b9903f0aca40dc2a180eb205e01e481c86870cd6415284dc8df01d6014c0268197250a47d440b80d524c6007c0ab85710ae615ac94e85d90c6e06cc162909b22a54a7673f8e911d3a0a5474c87e90e4a0b1c5cb509b809a065c06a801f02ae150c94288df01d601e40298637036606b40c186010a0e0b24936909aa4eb0b941d7506b85ba0d5a801c197253a034a46fd275254207fc801835311be03b403c804f00120004942906b20ce4084343866d0d5624744048867038e02748fc52a183d6400a94fd28b1141400e46f9275009a400c919529d803e055a94dc947123549d6076804f01d6237c822928503d6237c07580ed009e013493a48df8d42104c02688df088948c633c80010a4e0bdc212923106cd4006083815a91bf15cc2b2900101da014402a804f009a4a6c919834b02a61f145b78afd158e059430b818f10be24bc46f84d70e122e6a94dc81503d60b141638b29163641363fa8b2ea003013c075904d0d4201e4209804d24a611142b99001209d4a664909297925a228a826d28503d6413240bc413102d4a563a082570ded4a4e3a08506a523013491e528f8a3e162a946c8430d5549d691e9044a1af2d0c3f98b3c908325244204939901e24e2706ce0f1c1a1762421d28b1239205619480eb00f201440298055009a2054421928d01d603b404a805100a6013c02692332196431c80480d7011e435c866863908e2142428182d10e8212d430081b4a1af01349198e38a1a3241c4604e3980a2014c0279009009a03b486580d7011e007c00780d9033e433c71d80eb218e38e420980791ffe41e486a90d30d321cfc22287130a861acc868849d24c2480c86b851f0ad204bc0c185d89fff014c028804d219e104c03c852724da49d42a190d30d321112421c815065203ac03c805300aa013c02692871ffe410c81981bf03fa1a6c0ff884320c13ffe0268329102a4a1c0768053009e48cc7ff9034a50f065c0aa801f01a53ffe0268329102a104c40b804d009e014c075928724663ffc92a8107032e056c2b9903f207201e4029804f00120004335868724c21aac24e809d123a40ec404874110ce22f40e384252032147c0248257025e068c169528da1b243240df81fd0d3607fc87c90f510de42ea936c527000e0004936528b9292219a7ffc04d2466104c03c8053009e01340009285206e3ffc81c85270cd649d4212903d117a1a64944c809088a23cc2a1858aa50f48cc8179285832e0362924c7530f5d400e0768079009e0a44147906903fe419c4379020902b0ca492480ed00f201440298055009e205492e900312d248a480490130522405c0ff927190de401a914c05100a60a5414790d3219e48a486649698c7211c44b4522980a2014c938907921ab01e4028805324ea48a44378525093a42d486a90d1037a012433e8257063a0772938c6850cd601e4000852724e1205619480ed00a601540278077009a48f440a9059206a104c3509253088a1594240481580aa013c0268329247a2054924805320660a44830805300aa013c819907580f207fc421d05d10de407a40ac04d0826205440bc56508e210fa40ac04d065248f440a924900f2014c0278817206e40e433588431ffe041c0ad85430ae640fc3439055a4c2124424e86ab207624843a0880b0a0e23d4311858c902f01342098329247a0a443508817088a495416382bf03fe08142b9921f20ea4094838905524120d8c5a18b350e022cf290fc4910136027428381a51521210e2938079000e00043358425117e202c421812102e6026c0da8623243d205e209804d247a1a8422282c7057e08142b98817013a2b4c57092838fea2b9a940c56508e2110a93fc5271691492607580ed00f201440298055009e0134924904d21b6)) (q (ReplayFast.packedGroup 6 0x1092464c05f089a153c95688c9028d4afe0288147000601ea95ec17f21dd4aee19e92a2a57322bc49286a6a56f111c95ac66b0d554ace20781aaa56300c40168fb491931e3446452af8a922d2a956c6910a9e10d2955d27300aa4aa6491807b254f241c411435d8d3a01a4221435b86b60e741ae52a5807e4552821c1b720854a8e0dc9280a54306e419981e9253b4214356482f927a20ba94ac011001a0552949c00d02ad4a460dc81e7219f433c03d52818d1601740f447af8ea61edc3d7443d882610f293ec1b901fe0cc40f4814710ee1e364968848864f01bc2204325864e0e54192415d8ac610f20acc15d003205623c3c10702591bf63c6864b0f0d1be637e86490df125464a88881925e220293dd27b16da137c5af527b89e213a45ab488591722212939c6890d5549c643888c503ce032486f526d843e0a22932c353069e084a930c089015d497604e8feca4970fe41fd81fca4870fdc1aa5231820e055a90fc4e9243d48a63f98acaa43f032438290689a2713a427b84f11a25482604e8bbea40722bc49241c7836e00d412181c6a3f3041c099515f82560c8a8aec08901a5455604480b28f631d4c3c447ad8f5a194c3d8515389d22daa8a7c1bf12c71a7c0fe486787e6219a456c963072222e4456489d928a2272880c26504da08a405850f98ec62dda87bc6530f1543be04480b0a1db05c40b580b0a1d714543af4935929224d2874c08901a90c26184812ca1cb07041148028a1c70ccc0f450e18036198a86fc6950865436e0308434a1ab21ac49bc92d126d434e0df869b0cc5433e38b881c8abf043c2af851ca19b083c13150cb9292207a863c93d1125430e354908783ce421638b891a9123251c44848e3a0f2238a841c8c5128e207281dc01920754206113829e9c673b4c17b8e3291cf2514473507f8cc61f5483ec7590bb141e64a388c4a0ef06dc0e3507580ca0202831c29f0e2541563ea9054a0c319ac22f8422a0ab1d542ec504385ee19b401c81c8a06f19ac23186aa913f0d9c4388947113d40563c087e28173041c09740b5816a003c05c4fff89de03da71cc5f9095d25a60b283eb0196064a437c4fd0e991dfe3bf87710cc5219e11382c1054921162aa8815a42a2172407cb8b171e1fb45c8480b97162e3c3fd8b3a8fcb17fc3f248098fa61f8c3f287530cf6198a09bc2c90e8904c60988011026d15c60058809100d0c5e35c848e84bf01cc12f42978002492a12fc4130ae61a74222419d8e521a1435640db8cda071a03cc413250100262b8805101b6015402990c901d64364027900f051e43d40ce90f90d3607fc85d866d0002002407690f10e7e1c4c35990f70486071c4338809123a01e439586ae833b15c402880db00aa43d4342857100a2036c02a8053219203ac86c804f201e0a3c87a80ed21e2205403c8009000207fc10290bb21d219b4355891d1242202440588671146071c1b4823304860ff4169874121ed036e2b8881501d603b403c805100a60154027804d0826097c86d901121964974350923321f607fc10290bd21d619b414b80db01ae1114929819d001e007c40785630b260d6416e8317026641fa407c5432022067c0ce90eb21f6415487e90610d0e201481b907e862f0024003800105ee48240e4809b10da047c4078844852f21bc87d425f8ae203ac0288053009e097c8639009052e434c14a8350852f014c12f857100a201340279009219e0a5c06d819d062e0a5c40a8079163a014c2b8825f00a211c471c90cc862f0c5c0298051009a433c07590c708260d7434e84450ac6433486a8fff20f10a5e029825f0ae2014407590c712d20a5a18bc0eb218e01e4105886f21690a5e2b8825f00a2014c027900901d648a4863425f84be15c4028804f052e0c5c80a8351202d405614b804d0d42013c028857104be0c5c10281ff2466104c40a80ed00f20154222925301b6035c2a18471033a067c007801f011a4154830901520fa49b48765015a0c2405486090ff2462420a80ad0610a86405485f91012086420282ac78f0f4e2bf45b78b9b0f9a18541f684d723961faa80ac54306b241841ca9014a0871a1c402903785ee0d9a80ac09524da4214843873f24c2487c38986b304d50d4639f8714862f0a3c1489016852f097c35084130ae203ac03c805100a60154027804d2016490c871844508e20a742a190dd2466036c06b926d033e003c00f907b052e0d341b790550af10a5e2b8805101d601e486e854324da41ec027900b009a0a7406b808d003e003c06d819f033a38fc71e807704360a5c0c0906106a20eba14bd0dd0a8638fc71e903706a20ebc38a83170e7604d4870851f093a480a12fc25f052e08140ff8571102a01e4028804f001200048219013200e4034342866d0d56247449088091016219c45181c706d208cc12183fd05a61d0480a504384be08140ff857100f2014482190ef10de42e2821c04d052e035c00f800f01b6067c0ce86a124a611c4209844504be08140ff92330ae2205403c80512086430487f9231210641843d38b9b15fa1c245b7506186b215e416e90558a2604ca821c5430ae201e4028904310de42fa821d0550d0a40e4821851f034a04ba82ad26d10de41da821c68523f221bc248849d2526430a81bc3590af20b742898134852f097c147825f0ae201e4028804f03fe) (ReplayFast.packedGroup 6 0x15be2b7884b8d0e212a95bc29b22323d2498a92b700a64dd295bd315207e3d2489c9365217a4e0c9bf91410d0e4adc9b59090a60b06e414181e6a56f01cc89c900106520d2c88581b903d221ec45789250d564adc3349305227e1eec2d4537fa07e4d9485e8073262a0a6c88c8f4922721a741a787af040a400489f910b212219a4345802f0d5647dc9bf5383a27220949b988af221624949c0c68b25694dfe0399001212244e434e87af227e19a42958424a6cb4d9498a903f2272209441188af120e249443c937322161a2c95d92a322820ca434e87af227e4df633486aaa6e74ddc98a534d8e4a1aa298ad34d1e92014c8858051217a013414d9119009e40841478009262a3ed29a6d127269a4d969898f48a69b40fc209829b22323d2489c8825269a22bc026805300a2013c492910b217a4084350828f08864ca49b2534da07e104c14d91192272209441188af120e249443c934d00e64dcc8a0868721c64adc88586a108854dce89c869d26be4adc342868b227a4dcc885537b837207a29a6c823120e21e441288af124a40fc2099139217a4cc488580750d424d342219365a6ca4502998c1b90d164cc29a6d34d207d4de6395913aa6ef0a6c1029118a6eb0814885537385224ca2970c1b9268a0a0c970503fa07e44ba9b8c705227a4db634b92f4a6a3037c7da532980e206fc1a98962a07f3d2402a93132272209446fc8af124a19ac939484b924a250c46f456f915e209442592be85373d2414d856f0a860aac10a9351217a40fc897807526514d4689c846f00a24c4c89c846f104a22bc49292390c7a11043575239a2721104356414780a24dac9a88146a07f44e4237868900aa40fa2b7c56f08260aac91c8214a6d700bc03d523980ea48e29a6c69d08264daa2b7cf4905361604155912f08fe4db410a805522721a242379371212200bc03d934d104a1a444579141124a15ba9b8d13908de4abc85e8071069640029b7c54908694db6155821a85370a6c89b52c983724b229b5c075088923be477894511fd4da634592e4a57b1cdc35652578cd249ca81fd34d086915be34f834d08821ebc3548669227d110639b913885373d2489c82ab042a086c2b787b90f76450489f87370d0e19a4353891b128e231414d912f082601d435084412272450434386690e6e1a9c48e8949117a44e43348033084a14ac95e9090853744e422d8055255a0a6c85e456f8556086c2b790bd042a3d2414dc34b00e239b473480e501d640847da8197250e495c81f829b075e061420581aaa57b00cc89c866b123a252445e8423092203ac95e8fb4963b47dc939456f9e92014415582150ade111c58e841300ea1a84019807b104a22bc49293692282158c2225369a2724d9634392b6963b11ec2b7cf490556086c10a856f06524d9458e5203a40620929b2c05122721a2422d934d255a10d48a085430d3e1ebc89f866926ca424401792aaa6cb4d942d4534da272116c9a688c4a6cf199c39786a8a6cb44e422d851f260a00cc98e84248adf15bc58ed2c5225d15be89c845b163a0dcc0f58b3105662bba2b4c56f0ad14d8e43d8645115e24629b0c41308814d7e20980730ae6110a93ec05d24f91106223844091ef014c34988f6a6bb16245bd535b87fa06aa9acc2fb26a9249e4a48926a6af19d42958766a6ab0ccc44f90e29057251c41546d1848219c424e86d0a6a7065c0ab531780c24c5a452c959114a0e429a8c849125a20829a7c26f0e294d364a3881d26254bfe19e92fea19f433c972c1b925c94d2e056812ea693062c06c534782fe3ed29a0c54926814d1634684cd08654d0e1e9831ea6831a5499c930386624b9a4a0c7530f5123de871874f0f3a4c0c43d45418a6a16aa29ec53d0b7e1502479c5270076162c47988f71292241c45e8941084a18fc3ce533fa1224cf60208080a65b0184996533b8792098a965c5430a8e4b2c0ad5339a5b210d298bd2e721c60ca498b9140912322444385337872e0a7a99ac03f01014cce0cb815f82be034a998c33103d14bfe46592ff0f394c1629a9304a65f0c5429a8788a65b1a4496c90e38372438a995c033219d4ca60758fb501ca4c8481046d18d621b420a3c0ff028d4c9e0cb80d4a64b195432b8028a6470cf495692e725b34b644655321832e43a298fc05300f54c7645e89492637207c03d53198a861eb22b4c5690bb14c5e2b3815aa62b065c8ae5313806601ea988c26f01ad4af602280e5257a4082987c17f008a02c2986c949117a4b1a985c19f01a94c2602a8690a60f1d5c1d753058cea44fa981c8af12854c064a489150c894bfe4838940927324e4460493b928e24ea97ec08901ad4bee0dc805321c71a4c87152f98d661bda97bc03308494bd63598712a5e7150c978c32902b54bbe41b885aa5db08bc1d750cba19622f2975c033258d4ba60dc8693067a07a2973c1b90d2a07a2972c27503cd4b8e13780dca5c3232c96c81e6a5bf05fc02280b88d231a442a38434a5bb1cac35352b984224462938c1b924e1096695c887a84a3096412883aea5b70c5409952d9920e21e2968c8cb25a21a9296bc6670d554b5634b87b325a7196438c52d1920e248a967c6ab08664b3683c891aa5970d3c8a052c984ee079a963c6750a4a10922bec19702b115ee2bd85c70af94b1603a920aa587144c2bc52c18a4e))) (q (q (ReplayFast.packedGroup 6 0x115c34484350d22150c8a0882386a6056a196c119227244bc226832c8aab010483a432d865e07f419685552216258c89392b916a2265c89c868903fa0aac355807d1236251c93888712042079c13782af0566035c5718b3f011a022499d455583fa15541049126900f0d1c1d7455583fa201c41190bd065a0cbc89c86890d56246c4908947125a23144518435255a45042aa9318904707f4196832f2272041c40380670d121aac48d8921128e24b446288a3086a150c0ad8555865207ac1b482b315f90cb6196910b12c6449c41185552179258e19781fd22721a24355891b128e21c499890bd00ca041c98b432d83fa08240fe8807224e0cb485e81fd00ce06fc19791390d121aac48e891b123e24844a48947127a24b445e88c51126228c95691410882100c1b5836905d60ca44b1826f057a4cf42d08131268e245601b809d08450cb60fe80670659201e1039118865b0cbc89c8689065a1aaa197c66b22710cb689c810703fa0104344891b1242251c49688c5114610d42a1815b06520d9c17581330b424cf208cd139225e201c22b832d2216046434481fd065e42f42a48915086925be0dc819d04ee421a48ac8cb120e4ae4491887903721ab415a81e6865f07f495c81fd00ca44e422b81b90d124af448d894710e223140f3843504de09d4965832f2041201e8979139089a201a47cc063010123be00780d691bf06e413b87292185232684286a89093232c4838923108f1cdc3544807823244dc196910b2122201c8974823a2721a243dc87bb228244fc3a7854f25fe4ab2403c1fd037244e43448555217a03fc99191410f722d4403e866b007649cc48e891b1292251c403887124e2002c0f3902101064c422aac1fd00ca06e489c86890cd649cc48d894710e2231493881e903ce10d4810832904de150c999432f803e035a196c119061308240fe4119a25e046489b90912272115c3448141807640dc8fb81428233046489c844d225d04662c09127212244e489786891cd6399c0a0866b0232442c1128291a4e600ec48e891b1292251c45e88c50846109421a84330a52148c30784850b7623bc2aa4225a1c606ee84286aa823342440a090bd224e44bc01d91390cd607f43448e6b1cce081c88c829122821aac48e891b124225244a3892d122a22f440388c51146108c21284350866179424285230a9a16ec48189111156100c1b4836b065a0cbc3c982f502320e440dd800b044a191214dc06520790a460fe82070ace499434f82908283449c89781fd0536442c0339127225e07f414d910b040e050214dd1392662237c43d4141a12203fc89391390d124464109829b204219ac01d83092282050434f82910a861e6621a856f9196241c4919272852300ec89c866b0d121aac48e8949117a1094295856e8283424407f91390d120ca40f58291125a21240a080c7017a0314219896f0ae2231a14dd139042606fc88c909101fe449c344866b00760a6c18491410d3e258c14e913d0e521aa448e891b1292251c45e88c5084a10d429585430adf44fc1a6c7b524910c2619a88c8853744e4335832903d60a44496884926920502148d1390d122484147c4410d5108161288185015d07f67a4913908ce000a0aec7250d4d051e34e815c80073d24001910b00a63d242b791370006442c89c868b26fd000e9bb8002828719ac9604003840a0a6c88c8f49207e000c026805300a2013c88590bd204206fc350828f03fa054c004915d1f69000e81f856f226e3d2489c8205000615cc8a0868726fd000e81f800300ea085a001d1390ade44dc893903f1e9242f49b2914106121a740a3829b2232000c0a1863d0d0a1a2c357913d22161c6c14887110d664de20a1d37f2271000e81f91391e9215bc89b90bd26ca450434e82050a860a6c88c891b1242248c4a3892d120e211c43888f510464cc42c6807b257e442c311800325620ca40fe814302fe0b140c581b0861306fc10b4147a07e15bc89b8f49227208142a1909126d6209445788f9124a250c2c681470ae6450434386ab0d5a18fc3f98798828f08142a1856f226e3d24893913921224dac41288af11f21634311881d128e211c411890710f240fc14d9119217a4d94998814701fe45048858329028606fc03a818b20be258a102c56f226e0a6c88c8f4922724c549b9830922821a1c1a6913b00e60814800910b065206e402981e9240721ec4578925206d44ee89c830922821a1c2b791371e9244bc02a92b6869b4c5414d91191e920814885805326e63d242b7913706124504848834d225e01cc209913926d620944578925088a1a649b8434d80aa1a44841936a86134dcc98a829b22323d247368e69069e0d3484881072002056400b800d00d60664810935102fe0c2412880ae869b4c549b9834f053644647a49139069a44bc34e87af040a44fc88586690d16014c355920326d50d36017913900aa4aac9b58669227644fc1a6910aa6e744e485e937322161a2c7a4856f226e01449bf5383909e10121a6c69f069a1eba9bfc033255240da9bad0550bb2043c28e53658a964d929b8d09b227944ee0dc91390d12209441188af120e2334492887908664b5c35681e722761c6c1379370a56f1a444658907124640da2b7c29b22323d2489c903f256e150c2b18565228242f49b291270ade0cf49ba5365866a) (ReplayFast.packedGroup 6 0x7960dc81e48fd71f343f548f1857e47c245cc463210d209e45c882690c722e443148579172215a41cc8b91071235e488890e915f244446b4811915e2042412c8af10492036483880c9197241c4654803925e200a46ac92f11a920d64978834918325144604897928a225a41ec94f107920a64a7882891a7253c46948a792b2229a082c9590209021e4ac80869133256444c48e5925a24fa467c93d11c912264a384888017251c005475192661d42460c9310ea1191648c8644917b245c32245bb920a16ea455c8ff0b7522a648085ba914f23ec2dd483d91fa16ea244c8cf09110e464558390907722a41c84829914e0e42082c83b0209209e41e8104810f209c04348039052021a005c80300152036406800a9023204400548a38d2a0184449c4c1086521c634c843c902f016c9a2480580c24b9a1aec41306b91f9e22c9308864f104c19347e58faa43aa0e3c673038d157e20b855e8fc7018486f4317882a0c5a3f0c7d30fc91f7e30b89688ebf01cc40b407980e601e2089c16f02251aee3ea875e84630704118448f882a123a0c4c16b031107760de81dc8c7f1f5c35d451d8fa61f8a222c7d30fc1110e3e987de8883104c22142e983860ba221fc4170a3906860b681a0865f1f4c3f343098d3a4d7a0fec0752465057602d8061203105061d2839f06ad04660a0912f02320184885805b204207f40ae8065061248f40a981eb01b10c260fe8141225e046402d9021053605720f4c5130ae905060f4815d02821a840fe806524a505060f4841303fa0574032913922161a2c21f8565226e118c0a0933e84db118c0a041e983fa057423a913703d2442c10491270612041c02086a104da44e433584470826019412f84452282150c34386ab100a24841b3892d05d623d49478132861307f423a913703d2442c3509139088e104c0ae80652122149c843928911790a5e3a987b283d344e4345826d03fa19ac23a9137088e057412f914103d201040838309065e150c14b851f0a4a04cc89f82eb062a449c4028366865f057408381fd008209b489c866b088e01940ad86ab2072248428f892d0266228c175836f06ce449a184d139051f19ac0dd41e982ba097c8a091390d1609b40fe866b08ea44dc223841300ca424484388f31182150c483844512461a64352915d227906ee34581b9037607a2136d13903fa19ac23a9137088e104c0ae80651cd239b4194826d221606fc350923300fe097c22291410a861a1c355814112424244496810724aa23d4014924b0b1608b428f8525017204cc89f8181061a0eba136c44703fa11d489b913902ba097c8a08333224e1a2c194866b00ca09b48488041020e40042a186ab124224b447a858b0a3e1494478426d888e07f423a913722721a2c0a0415d83fa057403390bd04da017c89786a124a642f4136805f225e07f41478475088e0574103889284db0a3c0fe815d00ce046448a86a126c1099e133839704d90a3e184815da17a442c0ae828f204244e402e863f0cd6111c34581b9065e446413a81bb03cd0cbe0fe821102b90a3e02e8119227207f431f866b088e1a2c034828f2122084488c832f226e06e422086a9123a246c4a48947117a21c40f3826f01ae07f402091390cd6007c0448fb5006e1094963851f11e34b6c89f428f8c7e0cbc89b9139088e421c4608907124619ac3459249051e446243dc5bb072223c4481414388c6050a31fc1fd00ba0464034863f067a450434e92528c7f017408c832f226e480c0fe806922721a2c10892a3223221ec45789251286494c89c869d0d32450489e87290f3a18fc353432f83fa017408c91390d16265c8a0833d24924464951887b115e24940fe832f22721a9c394905f2279492610881fca473104c2a1843ea407104c91c81fc9ccf01a4040415da17a442c02e8915088e442c89381fd00ba0464034815d207a44f20aec33122721a2c19792a310f622bc492815c922b399c89b90bd2272449c48a910b03721a2c1989203250148e62a1854b06ba45028aec725227124560fe8207122944ee0349252a187100c39b836925321aba48ac1190d4207f403492530232399c449d13903fa19ac8939119226e01a420187370d5e247448f8921129224f449688bd1126228c1b4836b06520bac919807f04de0af411989151f6a421c7a49090a10f00ec0a14f4982fe04b400f80ae9ccf07f408c9139065e265c8a086871cce417c89e8f492216237c95c505f88ea40fe034903d8d32494a7a4c47500d2482a735c68703764aea733d13903fa04644cb91410d0e11d41978069224e0894905910a932f11d4209856306b9258e3448e67253649ca42ac855072223c648888aa9047041c411432d915e21ea08cd139225e0cb489b8457132e44e4897832d226e115c0fe868912c6046485e8549086a232c483892324724ae2462c3fb036504664b19139225e0cb489b845703fa0464020868900ca041c9658435118a251c478858b0a3e0df4099496392c644e4897832d226e115c34491271cd642f42a49339266139ae897832d226e44e422b896303fa04643448065020e399c4a3891b206d399e0dc8871118a07a49798434932f11e45a84963a21644bc19691370232258c85e91390d12115c2a489970869258e89b912f020e258c4cbc8cb120e248c89c8689206d258e0fe80672272)) (q (ReplayFast.packedGroup 6 0x3ee4315858f0a3e149c84a817f0261043e05e821106ba111c0879019203a0174128c331051d043e05e835d00fa046408782510d061a24922910884a319ac02b84470d56246c83c825111264422128c66b088e1aac48e921d1cda3ebc48f88cf00fa11d4889910d04da422439a862b09f2124424c911102fe096c05a4101866a0402087c10f042219ac345807d088e1aac735891b225a41e445192472249043e02b844722164cc2080c54b164902f6108835d00fa111c08c80bd1bd6379c8039019204a40743458101203e057423c85810cd608940dd832902b6041c1488ffc82031a2c03e844708ea408c13690371ffa2474083921d02b639b41948f7f051e40e405fc51f25bd02f61ae8447023202f486090b50d1602fc85d8101114502fe108807d088e491c85c40bd86ba01f403f844702323ec405e810f2266443c260805b114606e48dd8fb5118e2334194832d02b6079c07e8107212a00ec05f8570821f04640879109040b130402d86890866040683c8100821f46ec02c8119040a056c194810f26f5081602c8119003e05bc0868107021e4dec19481590ade3994847866b00761aac48e8199243a094421184910165043e38b810192361cd480a40bd9f6208441ae807d00fe111c23a80bd220e44ac02c866b211a041c0ad8329037502f62098119114239d4738910f228606e402c90eb017a055c0ad818b0332043c041808b0202425496f817f025a147c16e8251075e02d4206831b092206d48a686230cea163c8ff841e82030ca402c81b91ce639bc01d8527105a033413f827b0506452c10288bb117e1c5c005929724d64dec08181010c820d9c2c782f509de189c312848910f50816210842509221264332914904b61cf497c410f8052070c10291e4817b450c7388e75003e03f40868107021e425401d8527017a066412880b324a22d9a05ed23302e6061c0908539107e2afc05e800a905b20b4417921d10ea424c21248a1a13244343358e591cae447c844810724624b7c0bf815b07f2147c096832905d60b741b38251114202d490e8491083d447e45c8527117e4874935891d0b1e13dc35651138986491434c9112a133016484c866b044a097c8a350998d160164335828f04da0894194815b020e097c84c510b8e2e246c8e84fb186ba111c08c8fb12216038c7d98faf0adf228c335856ea217038c7dc50eb8986491434c914aa12718f49bd50918d0649127d8c11906ba01f42238fb1020e056c19480e31f5e3ee402c828e9f630d7423a81191f6242248498f8f212a1a2c736921d123a40da846d12b0d1642327d8c35d08ea04640718fb11f72251c7db435d823243ac1ae909100ce251480f8207204a406c3448739202a247490e93351cda3dfa848d0eb06ba019c4a28119040e47c48934e6d806e39b24b7c67508492526074910486bb25248859007203243ac812835d2036046489c901f11fa40b4345821312de137c08c902520361ce45a5854920461ee42d4851f0cd640548fb841e92df1ce489c901f0d161f8c83c909086bb2524812910b21d60464803901906ba407c345805d04224074998924922510d7602e806906ba400c81690290e4e24fc108901c929344e4875910b0232480c4b784c1129244ca4b7c96f00ae084c074911d222e441434489251f6a228c47e911f065241e4891891b0d2e1ebc89086690e6a1aa24b7d0bb098225ba901d13921d6442c08c82112406015c91e84c122664424892868b2662492638b891b09d2405291ed0eb168d48ce0d582cb015d480e08c90bb23e313045a351d18e6a1ab23b4c66f0fb61da28ddc68b0d2a44ca875c119227243aa8aec433259a1ab2862c54f228d42fe85f8547218925be85a8059217625bc85b512986623ed2846d08d225609b4894514185be044a89fc52721bd44f62e3863aa26b15242a59134a173430485c90c5216a19ac02c82248d5f246c356c6af0c7a1ab289cc06924bd44de315858ea25f1234049512781d2445a885d075007e00ac00880650232056c194910b224e44bc812901f1efe1a2473688bb243a1c5c48e8805202a406439c8207203544be893811900ca41d401f801102b60ca4885912f09823ed47d8c0e901c63ec41038faea25f038c7d9512780ca497a88cd1f72029442e92f90eb8892117c89950dfa02a19ac01d926e9293442488b8949217b1a2c94e905ea123246c80a50878d1210ca82fc05926d1408634581e6a02b19ac35450038d3211027dac7e31e934b644024e6d89364182734c7c70ea61f124b7c69504ea253e4a787e292d3228c34a8275129d256626084bf2051253e466832d03cd252688b87392265251e345826c928b1a842204943a3b24dd249fc68b254124f602992909267116c9554931878246ea497c0451e91237e34588de925b1a2c4b742258d160892492c68d25c124660299354922f1164957491580c24d02488c06b250d243e0359002920f01ac91e490587864742411c0711045240e22b925691ef0ccc47b490180a64d62368c7230da123fe3dd932e91fb018499148fb80c24c0a06dc1b701b523d63e9901491e748fc927417982c605e20c6c1650319064e0b281928fbb1f2c3ee41c9836e07220bdc16302f505f60b1817c82eb058c0ba417782c605da0cac165032906460b28190831f05940c741e38372078a0f3c1b903cd) (q (ReplayFast.packedGroup 6 0x4a061e0911f0ec6215c4aa9254a20f1474910867b220e1bda8e0c23505fd065609f87eb23820652938c28924df21844465269910e0a22932c67f0cfa0cba92bc21f0562092a92ac6cd249717ac3ee524987b24882923c485093d48f63bb851c83ef07dc92148bd901a22f291dc6e30dae198a8e8c3d723a148ce24188a6a463172425941f183e20d52901c3d723ff17d428e51f1913a21728e8c5f5229123a642b88e8a377185c0658194a2bb072c190514d8a2615da8a5c48509a945263739220a28f01cc92a5137a4ce135289ac83b11160a1a456c7cd0f2e0b5c456512d8d3a10f2895c617027e10ac9348194a24f0e7c13251258b6a127a456c8ad0fd5448e1f982a4a24314bc2ec42f385ae2292126c2f30499447e1dd85e5013e238608e817c9037206c470511d893e446e46a8852a2331a7489d4953915e254a88bc48f0bb1444646a849ea193012488847558dfa19fc0ee878500921d5429c508383d60a7a7ffc07324bd3d2e04e80c5055e064c7ff8f43906a217a7a0d0831e86018402f8f409e87420c7a5805d1e85420e028805300aa432280cc05308b21a5403d9083086900d633c80348b1f149c2c7926b007622fc9604ffda0320be47fe51138d2a079a218c06d0861057e0cb806b02bd4446085812c8013002403d510f8512222c41d510d80de40f2885c033263a4b1a865c02f26d6432c0a1496f8a5625ba884c68b206d441e32c8788869b10941a681c8a20b2e4c5cc87ed173543ae452887d0495431601784652581430623392b4a17f0ebc85dc75705d142e65b684db171542de39b86aca16b11c492950998cb219243c450958cda1a1439489490069424e8fb84228ac315842ae85d8a0430a0c8105091862204b2847d2a90d5140b6335902c9bd71a1439384bf1bd5423690e891d2699422e0359326a11318e4281502d884a108c815c5e5204f143c812c49f11aa22a2811c68f2591407e02280aea03b150c922501985f2406280dc6790845406633b81c88c7f122c31f500785ba0d627fed29f06cd3ec629388629ceb01ac97e4e73832e01ac8744e7184de253a737c623036923be47780809cd71ce422986a89cb3112407e4deba5a210ca01ac035047a41da6f3c03b05ee072255fc05d06624dea4b4c5652271259638b891b0e6e1a9a4acc5bd0af1252e1e791e292934a2c48e86a89283230c40981c8919f018434a92c89147246c83c854d0a8610d2450c17f0359224e225843490f71524228843490eb010c04048638cf241dc90384248f3319ac3cc483f873e09a2417d0430cda4a32400c3310375190600f8132896f0a5497e44b18962170425b454d8e2e124c402801f25e104f634a806103721c5c83c8493100a10d4041813d0015125e34a806104ee12fc4a7442180761082249c69500c21c5c98881e688630a741b2c69b24b50d7685f85492189094e88c8e6c821f1a2448e891b243a41e483084df0865015e02b8067021e094c91d901e869b147c175813084a710a41ae825308f10bd602f936e84a70d740878057204a0464103901b0e72094c4ac874b16d9094e812866b088e1a24104901d040e406c39c901512424a5c48f8965123641e448e921d01de3dfc03f869b04a6401c02f92ad0c4e40b426f841f20c2147c01d8ffd02fe04c409782df003e02bc1e783210f6a2502129c69b01de3dfc39c8689037e111c09c825309be13bc24b8499092610cc81390390d66147c96f8ffd0a5640ac1a6902d0862409c815867b1bce37ac287854d06ca229c2dd82f5023a252c43187dd031e19045c68aa9034a2b1a320c5a313222e3c2b7c76b0cc50d361a9834c86cb100c400879706c9094e335841f20c2147c01d92df1ff90816129808b8d6e022a087c1190c820d74223856f040a043c08c482d87e21042312c881107515be32086250ade445a401d1f70d591abe08980288c83081c02b46278d1219ac967462580ae019c91d408b811608c22b8d135217515be07481188a5314dc09944bd89324182210c527084112e631181ac891317d4221431ba4d61632147c6992489057602e9330817b0c5429b4057823202f402b815c84ff17c429c415da04a043e074911c81fb01644b44057817a084c1ae811901fa111c08780572032406c80f805d0d161ce449688fd0d5a40a4816891b0e2e4a8c0f3832904de4b5202bc05704fe4414884873909820a3a087c44708ea057480c901b20460174345892d0cd640dc8148e6b0376248434c902d065249ac3d7810f205505764a480570d1609ec88d866b206e39ac0dd892122460ca4935869d0f5e4484087c525226d03f605e835d0232084c03e8447021e0c6c6f58de7200e406480d901f03721a2c39c815d0d5a247448d921d0e2e41e440281e70fc610d41948271097212f4800815b1ffa03f4736803b21be15c4294850f100622a218dc27f220a442439c82918982016c147c68922b909fe13d856f222d043e03e807f088e11d408790072032408c345866b04da3ff4083900106520dbc0dd81330a3e40e2087c94904f6043c88d427ba0be1ce438b86ae821f1a2c02c866b206e09b40dd891b06521c5c82f90b72002422a05ec35d088e046410880bd021e4094887912b04fe09ec899427f898244a213dc21100fa111c23a9143212244ac8878331204a015c9bd8877252e49ac1b382eb01c6) (ReplayFast.packedGroup 6 0x1ec610488c71d421a84756866b005616042e685d31aea11bc3d8857924891ec610080091cb6207c90e928b258e10940e48eb90a3e0bac33d87b70f61231e71e85811d5a17342e984290d12115c17a8577118e48747428d7508fa245a992c09b16b53a1602088b91c412d167568ea9168a117c4f98ea4968b3a147548db10bae171499289f31d4a12bc24d807f16894c967548db1211e35d298ec6870d55423e0b5816d01da273c7524e859d0a27cc7544e859d5a071c1d4816f073205c47428029037a06fc327865d04c639f43458ea51b62175c2e284af08be094c38d86f69d0b3a947568db108263a8439a8e6d243a2474344845f202938ae3ba851c9baf05bc0b89324974b194437d49cd8a3a1be20e3c1c71b623ac42eb85c5093a12d44e6816b01322a724e6c5c50bae12d40e38db11d620e641d482691399287e4f98f00838f071c6e980e1141b47d470349e393e63bd24d7c0df1c0d24ae238903c892b11246be41c787320ea41348495038e24ac4f189ae93e705ac0b689ce93c717142eb84b5048227324e7c639035926be0158d5f008601049978da91b3e372c338872f01b621b494590d1123a12f40a18dc11b8a11dc81e8dbb089a1a24354492b81d64c8a494c49d08ce108a391cdf70e463a12434c17102da1c8e14e80dc8ce724ac8688422838f0ea41d081c723ea0a920e3c399075209a424a89af139e4cbc0e38da90ce61c8c015816b02da41dc43490c72672367413c935b0579071e2e285d7096a0e641d48269135e273c99789e3038e21a449486d093c705c40b6849d182a09e40698de8939f4cbc6eb85d70b8a12d44e6c49d15ad26be24a8043135e375c0758d90935f17142eb84b5092a0e641d482690092010c01581d1264e09040b5849d0ce21b445d28c23125643442118427023a359c2338e2a892b0e641d482690bae05bc2e28171092a278c0de81c5139a00a425a89cf135e090484793311b9526be2e285d7096a0ea40b583a11ba63c3c99f82a11d2609dc506809f135d273e1cc83a904d2278c0b8816f037a00a42e285d7096a05ac4f989ab268a0e641d482690b8a175c0b8816f13c612d40de8029139a071424a83a1211e0a844e749e3892a0e641d4826902de0e840b88a1f268e4cbc4f989e3054206fc01493492666375c39189fd263a372a999c16b26654d26997816b13564d1604d8dd293c74cbc0b8816d13c6273c787827901a6381a4e7c9e302e205b406e816f02e24d040df89cf00514cbe9a2932f1ba54d1e2eb85c509694d1611e82411ced4d069a0827904ea3a5a9a0c5d70b9a17142e98ded04ee383299cc17102da037250fc399075209a42eb85c51d62287c6d8449587320ea413485d70b8a12547588db1139a287e25a8e5b048612744f949cd9b623ac41cc83a904d2175c0b7816b0b8a05c40de8029096a12744f880991371125624a8399075209a499c816f02e2273411f82411b5206f401482410b8a175c25a8dad07520e848fa829f1b3a287c13a86cd1419287e6d683a907320e842e2829f1b3a09d49108a1e939b0e641d48269267212542e285d7096a47d44e649f382de05c44f789f1005127361d4816f074205c40b6829f13c6273c01489f3139a4d044f749cf82da27d44f889cf2683032c24e8d9ca67747d414f449582de05c424a802907320ea413481bd1cee374c11e816b1352175c2e284b51abb026c4f7449587320ea413493391ba61bfc7828e9308263b940308695006e35741d4816102d60e84226866b267643444658425084639b421984350bca1254287860f107a237426a80bb04ea0a7c4d7809f13c94cee030869502e205b443c905f03ce4b8c70353398bae05bc2e28171037e00a425a933b1ba64ce473b933f840603ac6c6533982d608f499c533b8b8a175c25a8413211e08fc33989f1267636ec01e8dcb0e5e1a24226894901b54cee0b5823f2665423e209816b211e090499cc9f12667026c4d5508f9b7636a433882031abe372c019846700aa1cbc344908ea63b374c6eb931d2663375c6e9866707320ea41348db102de0e840b88dad054209dc4f1823f1b5206f401484131b76018422688de93c705bc0b889e513c600a298ec6850cce1c6c0b78171037e00a42098dbb089a1aa448d907926394cbe11f8da8a64f010c6af932382e205b407280d51b394c762098dbb089a205c8fa8d9c8673087c3e6824b21d621f44ab88870fd60ce414348f58bf60f4c47a5317813e05ea98ac6d50dc2198a988c4db0bbe027c0bd911b25b14c261ec8603254248843b592cea6071e8c21b92ff8e1a07bc35146b98fae1ae42ec52f9838206fc14f52f3829a054401445ab8af615fc28985aaa5e3144c2c98538a5cf0c7415352e1845a0a9296dc41509594b662ef9246a59f1b7c3698662a59b181c3058cfaa597194c3238788a5931b9425a45cf8bc64afa054c0a90311093e2e785c90af10926127838504914aae16392aaa57f0f0404c817aa57b142425852b99ec6113c8c552b78e764be2958c5fd0eea4a82955c1eb05454a861ec851ca493180c924529f876a0ab494f42a78cfe0772151c2a7073e0a8a94fc21f04954a7635e9220a5371b94256529983d60d6a948c0cb251f1c24144528d8bea48828e4c70923921faa944c76306014a1e1e69220832b18641f787970329206e144881b09a9))))) (q (q (q (ReplayFast.packedGroup 6 0x6f47038e7700b20a0c01e888e939f3c14335816b02e2423c22690890922273c057823304aa39dc883c03d219b406c461881320ed273e22682951dea05ac0b6803f008a363471780552196273c7805089889a0a5477a816b02e202c401f80451b1a38bc02a90cb21123c02847ceb1211e4cd46c6509187520e640b58171016202d40238264935f374c8fa89aea03f19e40b5817120ee379c119901f1c5d423e8fa8ecb81ca381a744c16f02e206fc03a80289ce300fc0584db7a5663b2a14ac4d90b8a175c25682951c0e36dc6e990ed007e039c6c64295a11e0a52447c88f20ed0a568fa806d1d263a24758816d1ce20a5406c4e719dca1a5403091f500c6363422a816d1e1e12fc73880d8a11f36dc6e984d91d123ac477e817102da01bc15f80d29d133a246db8dd309b20ea41cc82ab04ca3bf62eb816b0b8a12b405a4e899b6e374c02384d90b8a175c25690ec9b6f36dc0768d8c9b6f038c6db8e069c7b18640c94dc580de4ce26ddc6670d5136de03191f49b5b3a9477c90231d11369675284bf1d41357e70184531bed34364e684c309823ba2642c40517eb220445a4bdf97be2fd406f80e31b012fd66af80e71b812f7e6b18d9d01da37ea4e6c5d70b9a17142e98dfb1c1a12fc6fb491589824ccc579489382d605b40d5484b8f7614721a5c16b02da06b20e3c69b109502f605e81c7069603840728d5e8697071c05e8035001a0d2c6af8d9d190a01bc036806b1b7636b46d288931b6e27cc6e284591229224e0b5816d1126245c4e78dc4922f152480c489382de05ac01792e32122367a1a5c1c7017a00d4026816b02da03bc0758d811ac601bc036806b1afa35c46b58695035a18e46c2854911262334196834a912735c434a8892869705b40f3826f01b1071e05e803500ca01a4031834b122e27cc0e38dbb01c237da48bc9171b3a03bc6fd491781c203a46e0434b9b4a03846f041c7817a00d4031834b02d605b40d583a107321524208803500ca17342e980690aee071a1a5cdc501c237fa0e3c3a1006a018c1d48067053e02f41cc8af7055e433456e40bd806a0ea42e683a10ba605b46d880bd1be2037c0718d751d4a0194033806913e638f414f8ea11d5215dc2a480dd81ba2f7c0648bf481bb031457b40bd80c601bc0358d7501da3a9471e8ea102d617342e9816d035a423c75485770a92245c55184fb264900d699880dd006a11dc0e3807f0bae0ea41cc816b074217142e9816d035606b4280922f0822083c05e837f06f2098c29c9106806b037443a8d0d139a12441a580e11dfa340c01e8679267e00d277ecd0d0696038499889f323ea37fc2318e029a1b273406e9331069636a44f98dc51dfa00f433c84910846230c4099077057202044f98dc502d6174c0b680411b3e49440d6852709fe343277ec4631b95273699881c707320ea406e93470086098c4e692b7069605bc0b583a102da27cc0d581ad082208241b982a102aa4ce49a08efd15dd441e88386f89dfb037476e85cd0ba63bf434e8579227127360e380dd26620d2c1d4839902d60e840b689cd0e764d340d5841104120dfc8fa82a12682321a9a6c64702d605b40d68efda662494c31c8edc939b071c33d8399075203749a3804304c617144e64edd9dfa11342318edc9dfb3bf47705349880628a29a3c08101b93bf62258efca68b026c52b533fa40e108a999ce0304ea3a3a998d333069647d499880e91b394cc69989332a6470ea41d09322a66737041a580e123ea37ea998c0ef06954cbe8fa8e0ca64f05ac0b681aea46b1dac28e40dd81ba48d41a5532385424ce297ac39907421042973c3710645223e44781e6a5c700c40168da8a46b372c0758d889d7b0124973484b8e764bd206ec84b01ba3ae6223903d08ce2d1273ec46708be360206ec84b08ce212c223834b1abe03846b180dd168b11346be40dd87520e840b8816d01ba48d4193484b968a212a681d1f51bd1321607880eb1b812d168fa834b01ca03ac6ce484b909636144f98b451cfa1d2a5a2cd031cfa36441a58729109636146af8c85168a3602642c47123ea36441d483a11ac60a9413c8c849a0739f44258d8513e635f46c88d5f0bae17146c084af08f6126c25f8d029d0b018446f4e7d838e1acc6af884b1b0a0d2c39b8b451b0224ac39d8d7d0d12405448d87170d121c3c38a869b04de35c403081e6968b1cdc736921d123a405434186870d1236646be85632489002601680089097212c1a5498980aa10d2463c16f02d60124097484b8cd605bc0b588c70d5609b448e8923243a4a2c953884b1abe359c01b8035084a4b1c6b7851f1b2a012409ac31d0269231e463891d216d231e345868902de05c490e928b11721cdc3568923254e212c6af8d7d1ae2359c01a81bf1ade01242098028909700cc00493228f631acc869434b86960e640b583a102da10440d5434b968a3ab40b7816d0f62055c0aa832906960d3c73e8ebd1096118c33581bb263a014c48e8d75243a3a12425c5d30b0217342ba84131d7a1a2c2a1816f02e205b42318029037a396c33681bb109601641968df125c607923d8cb450f6216040b785c50ba605c405e8e210a72149c4c48987005102f60b7816b0b8a174c09780bd02591ec65a28ead1b62071c3d88e7d08c61a2c3358db10d5600ac48e8923243a4a9c74280091ae9) (ReplayFast.packedGroup 6 0x18439348699cb600f44344c8380c2249261dc0031afa362423d8689000602f46ba8447108d25064b782fd1281211e3358135095605ac0d880b5008e08cc6b78a0d25162474423492d888e000c09a8c3b190635d46be8d891ae20184682873b125a3642682c47b1907320c681c07d0069320e6418134987704d461d8067006a320e01f89e298771c6c2238003026a05ac05e8d7d1b121a2423d84ab13c602d40239015046635bc48e8bb9a516283258ecbb9026a05ac0b880af04c22c725dcc5d70b9a17142e98e971df23ba472c8e0c963b287c50688650e2e408c6d680e91bd9287e08c80e91bd1283601e867920ed278e0b58171015e1ba405849cf899a3b624d7c3a90742418a4a7c16b02e21c8a49cc06d21d1245e00e90e090d304d40b58171016202bc248823304c2396c33c90cc9027058401a47278d2a253a0fec44f08c23b62087c6791bcd036e24882330169000e001846701b5000e00180db817a3ab40b680db001a03948748e0281b704d407881b11de1000e01980db000602f409a810f001a01bc0d88938821f07f406d8003021e1c9c40991f5122d204e09a871387520e843894727826a0ea41d08ea50e274cec389410f83fa19ac06d80bd00ee043c7528727008e0852393c1b10269043e8fa80e51bda043c02988de83fb036c0018413017a3a24023872700ea01dc1d4816b074205b48fa82a503fa086c1b981aa8e4f104c7448047008a01d44348727102624e6752891781ca37ea409c13502d612ac49580b50466204c02780e521963aa2409cde91f6237fa393ce2101ca377a264c11d1535043e2eb85cd0b8a174c99740db817a036c006810e82c305b4874410f82da03c407390e91be1036e01980bd01b604d40b5817101e202bc39392071025036e87680bc800702f4264810f006601dc09a816b02e2036c07880b1036202bc48b823304c2230c0b08002922f1244447472384c202ba06dc00d01b6245c2488723243a223a06dc047001a08cc391928b01b603946814723a63605c40b6805500a6013c391491782d602d2087c10f1d41204e24884ab20c23a92393c1350466098406d8e5a821f0154019813502d605c408780b1036202bc2488ea5046609848308e5b1186058640980da821f1a246ad809502c205ac023866b1cb6043c05a823301b62194436907921a210cc21a8423090a183c26f902c821f19ac3448135092212ac2118ea51176043c83c901509d210ca264c0bd00ee04d448b8ea11d6a0154393802b09911c9e75a816b02e202c40d880af1b4a3a9423d86e90e4d13263448d5b012a04d40b0816b008e19ac72d8deb1d4a12ac05a823301b62194436907921a210cc21a84c9098a40b248bc1350bae17342e285d301ca03c448b89391c1a3be446381b092731a2402a809502c205b4019819d0cd6247448d921d20f2108c21984350922132426290ed205a00348748d58922f04d40b58ee91db212ac0d880b50056011c1198e63033a210c06d48c7801a47d2447c66b08451c4e35986990e761c4a393c7271a0d0d3649c9356852b031c4e641b1895643b20a1c6970e2504d60a182951dea06c46c684731dca3c1409a8e770cf2111c58e8143052a3bd40d88d8d08ee3c0409a8e770cf200f4223816f02d61094960851f1c5e010409741b182d605b40d88f01035a0a5431c8ef48363050c03b81b10b0211f20d8c1351cee00f40a18447036201ec4478e2f026a39dc0a18679007a111c0b5881f243a4a2c1a6488f852a3bd40a18f0508e23c0422390cb036301340278a0c826b04d40218d8d001a011c4d741359e0a050c14a8ef50b8a174c09a8d8d08ee06c429b88c7052a3bd40a181351b1a11dc78084731dca1a2444741b182860a5477a81351b1a11cc772868908ee3c040d8888f84da38ba0d8c16f02d60c7409641358cd606f40a18447052a3bd40b7816b02e200cc0d88ee5082611c40148f01009a432c717807b103e487421292eb0a3e04d478941b1828601dc21481b108f9050e0a1888f00ce36344e78eb100da3b2a447c9cf111e050c4f18d8d00662ee414a8ef51d623a4c6c68ee5122e287a5dcc9cf1d62278c6c6814300de3b2a48bc04d0d2a245c726806b219e381a4f1ce93139e3ac44478143052a3bd41d485cd0742174c031806900ca27cc703829f1dca3934780857704ea152464149cf911e050c14a8ef50b9a174c4e78d8d00d201944f98ee51c9a3c042bb92ae939f05b40b58db70286273c74980751dca01b47038033052a3bd4447804d001a05ac0b8807b103e20749459079102e3c3c39f89e31e0218e428592bd015e407c12a8e7693c7050c0388e4d00ea3b9417a86891e09273e019888f028601340d88f0100f64a9c49191091e09223e4478d8d08ce3c12447c14300d23b94225888e82870a5477a8f050286118c50f41438286374c8fa8e07139e037c6c649cf939e17142eb8143096a374c14a8ef507520e640b585d313e601040218f010a7238bc13585271772341404f8c3a939f47d470381431ba6037c0408d8c911f3c040d8c29513c5050e78282951dea05ac0b6866b139e3b9481e8f0f111e00ac01f80451b1a38bc23390890846050c2488f01016a424431c850b059e06c2844c6850cd64232447cf05139e3b9481e8f0f0d0a104c335816f02d605c46eb80af1d1200a419382331d26)) (q (ReplayFast.packedGroup 6 0xcdc0c64df78c0206226f8c8371b0937b60f680d1054537ae2e285d71dfa12ca6f4c0c701f1379e17083ae9bc303140c94d17827e06325e3cbc70b9a345a6ebcca1018a3022183c3cf060d2fde5fb8c8f018e2f825fbc0c501922fda6e9d1c50809371600f815a8eb31d643314dbb890211e40349244811b02341184db7818e185c0c9430784ca0c1c1d74dad825606226d2c09d1b33137c92345158a2a14da6b8c6cd1ae1365630981929b230f5405682689b1b04fc30981909b1308b44094d858bde4afa6bec5ef23d64afa6bcc6631aea07e41ab4d758f421e943314d71813a092a6b7c4d900ee03ea457c8af110535ae14488871161359e0e5821a9ac70f3c16181d91abf089c1324d5b8e161c343314d5987ce44aa686c3eb1e9521a61f9886881fb114c07e4d0788ca49fa682c68b1b75340e1e0931084a7117c1294627889a189a48ac77d122922a616188a8908f181c4234c7f8cd24c7261dc4d91a192fbe26d92d8968b17fc9644b1d879e4572523c06b26a52306029902090c700f4431482780764b023e7c05925c9059e0b38826820b059c08247518f9e1d420b4c7cf1181021e0b48086943f0f0449647af87a61eba391c3c50e4527ce01e901a93c7018488949af88ca4baa4b7c03b12dd253e1e19254828f104c0a3438980be4ab2186c67d071104261868108928b0f3494649418c064a82499c075128924b62f69316924b17b49c19316825304a40c4491585ba04ac973491383d6490a481c7a10f4a4c5246fc5f309fe18ea466c3b5056e1012464c5e9257d17362f685cc8a771df429d48a983de1c348f94845908a064207cc1931e8603e243dc2b9126121a616491e10821211e2c191d290270fdc84147d1890a17942dd47af8eee1112391c5ef02f51c4e07b88311066470c469912503251a1637887e08ba7188c0d945cd813605ea264c3dd055a087c202839108e30cac1424389808e09840ee4387806619ac49942918f9e1f44489427b87120e1c4544109821242ea0e3c065200106c62b187ac833b1acc0b0c6990e1d050e2cd87c481fb01846f540db9192079a001c0fd000605846c081431ac6036c6c28d751b121ce4234819d052235f20cec0db000603f46c281611b0236242348d750286358c209819d1d1209ec6b8419d9b0a36046c484691aea0034240827b241635c20b0c14301b6000c07e8d85017a04d41d4816b074212ac0b0819d053e0a946c481b11afa104c744802b008a011c75c8d671ade02d4293823310c506c600180fd1b12036c6c28d75017a115c3448846833b067400180fd0286358c06d8d851aea02f46c481b11b2209e43948685038e35f42098e89008a359c231913e838f10a422b84cd08fa31fa0d8c19d038e04d20cec161000603f40a18d6301b636146ba81351ae209d402c819d1afa444c43c88cb1b12115c49286911b22366439d936c833b35c46ba87131b223624335846311bd058605e8135001a06c20a1c0bd026a204c00681b1000603f4409806f1afa036c6c2806b1ad601b46b886950b9a174c2bb804d1aea3604228849710f623f46c888cd1196366419689230d2e201447d83291af21ebc6ca89031b1103f60b0803502da43a40b080351a0604d44a780fd088e43b4434817102d602bc11984910362050c50f416180fa03f605e8d0301b604d42e685d30362253c07e8dd700d2018c032857700ae3b740b8816b015e08cc8768491028503f668180fd0101050e33c910681fb340c876813502e205ac05786dd0466253c4f181b101b60134034806700c63b744d78b1d10d1036e06d80fd00d211d449640db81fa104c001813502d602f46ba8143088e11c46c08d890e7219ac0b08e89005601140238d671ade25046ca867b01b624740ce86a91b221a1c35990d30ea6366206dd21d2516418406d8a0c82c336246ba84711b021ce42238d710d1609ec80a8d63123601bc38b81610d323714922826f0aca079c02e8d6a82c301bc99141438286000c6c489f31cf9050e0018d89000602f44f98d811aea03f439c81430cd60034264891d033a1aa46c886872006158c6cc4143817a104c09a8e89122903f64f9814300061c8c07e80bd168a19ac6be86891aea3604735891d123641e40b084c9a5164874335816b0056011402384251ace35bc26481c882c3000c05e813502c2013421984c11ac601b448ac94f0429058648a84c102c2358a0a1c723028624b248ac16f02e2291c5248028828727cc07e872300c624540a18ed901d237da0a1c72301fa27cc48a83a100ce0ea4031829f0b9a175c0328d03026a17142e9868917de37ec6f68de108a61ce424b88fd1c1a384c359814313c6094c6ce4bef8e4603f44f989151a0604d40b58171089a02f407480af0162253c11984911a0e046248ac3a100ce0ea4031829f02da3a847528df108a6130463f80c517dd03f64f98ee100063624756872307520e84778892d00ce018c07e8d5f053e2452496d33500691c8e223892d187611dc68187231d5a3b8477880fd23ea03a470140fd80ce018c74780fd1c05340e006803f00691c8e682813502d605c43918d029a0b340c2238135075205ac2e683a10ba605c405780b10466124436e88691a0a0134033806300ca2c7414f81430afe015c683c66d220d34160b581710162124405782330cd6441c8fa8a1e8e4f) (q (ReplayFast.packedGroup 6 0x2e3a64bc07302b503365c880cd171d322e1f680c90e12185426f8485103531563f88cfc819b03343f88b3a92a30f0c12589510fb907c61fc81f0983720ac6f04bcf843e2e825dfc0c5177d2f1e0958ea4977f418c6f04a119a9e0cdc697482b90c20e4224fc615239104ee4b087ea820b084c10d806724b5033601880cd15f103ce27e8742819b3cc40d18adf055e3cc456f8b911586087c0628b6b0e1237ea018c0311549021620883f5035900c60188bcf07a603cc47a84450a3a1af42ff8bbe80633cc460d8bc7193e0ae404c83c114222f3c1e980f305d623d4222851d192e1af42ed85ff1192322c426885309e220d444088d510f6127c07d824b049236642dc8085009e00c420e838f038a0c94190811505ba31b40e488651056002c066813b02092f1e5e783d301e623d42228edd0d7a31545dfcbbf07820264157821f178e34e6735824a98ab03cc5e783d30a3a176c22286bd1dba23d47988c1b191602645e3885311aa36646474c0983be0d5a5e7caa5036a2be41e3816301e63cc46eb8c55179e0f04157821f1c5e0b5469c8c0918aa087c1f288a50f9a355269cc3c1109a21f40ba8d39048938be1e083210646071408a8e2e9baf2be41e380f3078a2efc04c82af043e36144298881048a071419082dd1bad3a962ca91c69c5f45740ba4dd782c61f2c1e28bbf0132087c6c2884d10a6220412281c506420b545d588a49a73045475a4be18f66159c3c0c61f034103ce07981b4866f0fb4064928e81e72a945f080f307ea1e041e38f3115f2477456f818d043e0abc5bb8b91171623241f68703066d302616e8cd697c3203c1688be097d7187c0a981a097c306b41fa925897a31a743d54bbf9e622b7a5d5c3e507da33625d0c7051bf51c8635e87e081e74b045d587810eee0f1c79892bd01e630245e680c5043e0abc1e080991742353c69d85e9119224c44268853110e2204144872104952e866f0885b106e232469c40f39dba03cc0c6c2d1082103ce95e821f055e06345e88ba11d4a2efc6f0809d10be20d444580f3050a01dc0ef82d1043106361f880b5257a087c1578163078202649648dd7178e21344438285031a302c5f587cd065622920c6d1c3031a378466c4bc7878223245e34baba5821e0464b8bab119221348e18be1194a0fbc71752c988123f2a960c77718a73cc4629515d9cd60912238c85b10be20a444584709ea3215c7a84ca3a2ba328a95ec3eb07da302a959d26f05092f3e62a8099179d4abe2e885c30a714a8642988810491407e42683ed23863782798cf312542250479892b30eee4abc80f8d52a5672284798877719f94abe79885b725414ab626f80c901ed4a8645081b4908b143c3098844a51b089c15f8264a4ff1c543515271928206d2450c3cf05960de420881cb06f20b2c1e7839d073e0fd445051278dce449c2085269862a062292ac3f3058210420ebc3cf03ae42ea923c6550cb61c3a922c777128206b2921c3f5082148c630f8151034148be3738744a417026c0bb5207878a17328e6c3c523993cc689f8f31080e3cc490383f5073e0e741e7920a8d7714643cf876f0d75482e0e588a0a40f102479851f5889a3d6a8f5c379082144ae16e83549e63423c59d83791e613d464aa87dc9e63423c59d912b079e1042076cf311f0603b482240e39e623c840718f509dfb2fdc77e51e1906e1c8a049c3af0baa024a8eec0c916d5474e00780d2a39f04fc5c0515da2ba327a8e2c7ed14ed457e3848d2ea2bb1fb4652513fa11e2cea895c2cb059a202a889c06502b5441e1ab878f0fd50a2e0628de10e060a2c42f50e1a3e20d12450c31f1142476a86ac4470d55433e10d821300ce453a866c21b04260d960338364a197010419241f1829e07c26b1c6e31ac542ee0538262a11f42245c7508d8f4e054c1ac50898fe22e426d6c5fd1b59408608a9020a107031c30b80f88ecf43543b350779102217a831c70324e141061e98edca05b1b9c3d75021812a05d280fc7f51a99406e34b87b29f631e3c7a5c6ff0fd53d0e3bb89409e271af41254f0589d23c12787c4df1a5d3c166db8f01818e3a82389c4f10bca1c4a77ec0d920812fd64668bf5253d16de3739248831b470c062818d0b6e064a77ac0c710f53ba697785cc9dcb074418f4ee189d203da76ec6e50fc13b661db85cc9d9707ac1ab4eb987c236da75ac1c5064916f62de92309d630e7418f4ea98fae08ac1d741d9879e07643bd8320831b05948e18887031a2292717cbf71c79378630c8de08517222c1454df79c5e327a056c0ad1bed3a965d080c517553a868ee885e9d2f20644414e9389c610ac2684e8f859a072c1094e8985aa2292703c3eb0325254e0b782df239d22f60688e068977254c6d242d9824e02a20f0c08f0965021e06483e5043e0abc1e187cb02c617bc04c89311b0a21344298887114a20d4440828505120b6416d80f30496091434781e10e0e12ec3648031010e22f273ec0c507d6365273bd29f1cd7220442949f993f2198c10f8a149be337c442d4e638f060c8a72dc8d51b3139661e8915e9b4b17ac3668da49c9b1acc1324e2f818a301a022c0452695388604a87229c272e0409f8ac29c0f033c01446bb85c21aea1a6c34d12dd27e64fb89f90cc5380e5358a6d0cc537fe3bd87be9bf71f7c1f59270866f49a4426418d850a) (ReplayFast.packedGroup 6 0x63604383cd050e0fd40c64287954a021c143833905e236241e6924286732eac63683e919490bc619c840f05e10ce615583cd006232ec65f8c6519561c0c44c821f01320f040b1824b0672220c2d691bd257d0bc657c82ab05e22e42143c087079a0fd41b98411050e2e441f68af8850f0aac1b980990782058c1e683f5006221a465d8cbf18ca1c0c3e6821f1132092c875887d11060b544ab8887237a0a1c95f81df0b5a441a44cc6bd0d8e1f84657486997220dcc57c82f18f9a02641e08163079a00c410f82f111924afc2ed851d10232ddc3ba8b8c85e30f344268853114a2204111824b048a1af417887e1250e02d42fd81311f291e5617882448f233ec415046c9916223321d2c813074a244a043c1ad010e06d21c8c3dd1199021e0438b8e85ff213442888a5112e470211ac2ff046a229208dc84d10a622944408222822f432429b4087810e362408b811b1549088602182a6822f0fd408b411b95be36144298881106a02641e18d8902360b441108af884470e3c176824484430abc10f82451942092a08dcadf1b0a214c440884d110e026465182af043e241450840c383d605040619298822f0b142088395072e244c061c1971025021e06180871549030e56f8be1154a2e346c48869101e0fd41628411072e36144268957237a02642f7816307861f2c5c88b27131a2dac1f482d70c2a0e44111822111d6202c35e86c9046e04dc3a686ff09b21fac49887950f22030c3228899022e046c40848eb8c2a23ac46d89570ec21d8c3df87c716ee1e3c2c085a10b2a1fac5a68b810dfe10ac1528551017616e474948998132202c6c28851112e0f0c44c823f060535be99e8f9691333614428889710a620d404c83c31132202c1818ca18d7a07143a68d6f0435226617c8ca090d32e346c4880f164e36144288897109a0f0c16b8d1317222ddc5b5861510d21e3c3cb87c50b2a2e02434c3e91132255c1a0c3410fd6077c37f8868810f2b7c593898d15f2021c5b54d8986fe2e326a8c7610f7d1f96172876d0fc9348635e84b09a2704749444ced8c2a1faa0bcc3bd0bd204740bc4ce987ce3632650c0991b0a1f6c9504c3190a2225c17f4613808200640964343827e184c1a191f103212f860188b10946b0b249094a33843e2b7a4a7d1fd060123163bc8662901717bc1e28f510e4512ee01080130161129e0f782a886170ed4123407f876a092a018c0311bae01fa018c1b506f200c2170c00d025d00c601883f300fe0f4c9084299853e0a9492390d283f7141c7e781f79a263c3c69041f1802e003405941db87e648420cdc023002a02ba0c1c61907de06420a7c3ef1c79052e94a90748117365c3ed8d8e80ff022c03f8031058e202a051c22d014644ba093c3dd0809024e0598188811700c4162807f8126022c1be807e81270de403fc03120c6328403f812714e229cc0d981f10125049e8318ca100fe00c40a581b303ee024e0ed82dd029e0fdc1e8816b0646049c091818302fe024c48981970336204c1d591d8812700a445e822d012507de0ed84a703e30b741e883f702d635446f3808a83b70fdc0df92f9032e44aa0a5d063194201fc0a58030829f053c0fb414b85ba28d451989131d4a06cc0f8819702963624014407f80fe3284405407f971e07ec65088c520c601fc14c808b006206cc1708dff00621c3416f82e10386356c0ed88bd17c1076e09381db06490a6603f8ca1036607ec16f83a5038623148318031054a0c2c14c84a711790c2e1528a35117a0a6609381d1064901fe650808b006207ec65082e10ef649640fd830b0ec200c41d28ca103660b7c0e188c520c63cc41528299094e00c415288bd05b21d2c10d807f0a050a6616f81c3186228d467688bd05b233a425d894e83f72e3c650808b118a32848318031036607ec8ee82990cbe37fe32692588533328483181b3118a07ec1e8832323ba00c409181271c5e05ac19081bd117a1c3414c864b17c337fc5f087c685331c3419081bd1aa2198c35d8bf50f8e08b414c85a5239200a28eed1dd07a20c840de83230246049c01888bd25c20a8c0f6802883f73284018877b0ede07ec92cd20923ba356a904ca330fe229d20fdd063194206cc01883d1118a05ac6a88f3103f6477651a84a78fe229da0fdd1670ede1dec1e886630e8a1d2c37d84ab094e0b640c48123117a4b8415181fb0051231665088c50061459e0e081bf054144568b3911504863f2a8e4c07d043124e615289390541471e33e86f4a11307bc1515063994206d2772c7970fd5379e16e877b0ede35e26a8c7d725d933f60a7814b005132860188c55878e484a629c3e71b6d2fd63ea8de681db0f4c91e408b98aa3542018d1c70366418c772816b1e620f4c3e9803117ea0b741fc808b075d038e07180ed01be039c7e7408b8c060f4c9248941011649a25facca118a642245d591c720c63b9430183d300620d8492489410d7a0c540c4809517ea33f2629d08918a53286018837d1941471e1bc8030a11b026490442d98c020f4416c508986fa00c26a9c1a31675315662a8d52a0c72e3c77290630346422459d506380620de40d94ee580620de40da4eb58a361762752c3d1024e3b92389c6c7013a1c4a72cc3f9211938be3be8e58978f1df42fe8bc6819b0c7c33f8322806300c40668dd792821ddc5c64d2f8fe2)))) (q (q (ReplayFast.packedGroup 6 0x24145d58339006219643df87c70f1e433c3ca86bd061a09cc0c485db0bfa2b0c30c89d710b621844a689610fd60d14632870919650d1653b90f9171d09ce29783cb05a224145d5837f0cb21efc3e390cf039a1e3c3e681a3067200c4561861913ae216c42e8861113a25843f586ff0e9613641a28019026609cc5884345a29e086423b933c84e7165413980770432077c59382d7239e0d12139cb2714660b5c0b2882915f2031413980f88f2b36443a2874d0a06166c96a46598a5e0b441bf83cb14220e7c0d18905175600c43b087950cb21af43748ac30c32275c42d885f112a253490c882b0ca604141868a150312176c53b8c65195e03146598bf78e12135253bcb8f14db0efc3ee4a15838a1d8450a482b80620f2c168890517560dfc508839f0ec21af437487950f1617f441581c5061a062450ac115162228541818a33877e2e3a50ac38305ae335c9258cc69057098c10d8213219e029c0338ca10f89196619c8d910e8a1d344078a15158514be5c882d106fe0f2c0d1890517560ce40188ac30c32275c43089610a5e1efc3c787eb0dfe1d1432c90cf03ba0034021914f04311966323867d020914be1e582d1120a2eac1bf81a306722b0c4eb886112c218640188795105614bc37d86590ca21e2c08285fd146514be16883cb120a2eac1bf87950c0214bc3c58653020a28ce1868ebd031114be300837f07962eac16889050a5e1d2c37f87eb0f1e1f1429a8189061a4332297c60105a20f2c50883a306fe068c5d58905095614bc0c487c51d7a433a4ebc3391bc22be2415c2d10e9a1d141e5890517560dfc19c81a3158628441d180310f2a275c51985fd105528ce16883cb120a2eac1bf87950e9a1d140d18ac30062285432981051d7a0a9c0238188942b1bfc30c80310f162fdc0a7886112c21fac3c787c50b42140a4ebc6ff0c3200c45fb814f10c225843f5878f0f8a14bc415c78b101f194c969452f8c0205ac2ca85350a5e18848eb81888f2b191c33f810483ef203c6a981f703650a2e1bb891283ef2e3404383d903ee0b2c4828bab17162e4419c8ac30c322be415a87031bc20a2c3ca886112c21fac1998b268f2b0dfc77e41f783ee2e32389ce97049507de1ec8bab03ee2e443898af9158628cc44c4641801e1902389c0311976335416b882a83ef0f64496837f175649244a0867b02d600c41f8894f055607dc62b8a771a9e32946058d3b257a03143898d230db23a920fbc3d907e205ac4a0837f1756492433d89d70dee1acc3ca8bf701b2141c0fb906893f3166c8fd482b8f9a00c46288c9f1bee32ec60383bb043e4af40a781651055275e3e991e50ed619ec01886d91d4a19544eb8a1514da27e444c4ea58fa647944968d750ade07cc3e2835b1b1a0434752856524fd3a960ab85a5001a01f415382169aa7354c0434e6b843e226272dd0550f1533360e68ccc9c7b3ba46db4e2b87ae48d26ffc3631ba5379e1eb83ae9baf46dc9564d8d86ee0d5a434c3bd10d205e26c4d2ef1cf93536010801b01a5344e00f801901ad0bce1f282f2999b02ac1314cbf877a05e48fe8d12997b1d7428d82e885cb0b941ab4cab857e07ac1fb91f299471f1414bc2970f8d32862d0808085cf1f5417383ae991f007c00880b08d930f241f982bf0d9131b61e48baa91330ad444c41498c223b92043c087035905160a4800702891a161eb8684909f213c0bc4087810e06d25f5c1bd037e084a5e6c1cf0f152d169048a70929f0dd4208492d8bf638aa26ac48509be1352434c11d129d20460e680ab04cd1e563ca8c9f0e02323a3cac70322bd14c62988130810f021c3abc2cb07920fd4364cd89082116b63728442810f021c56f438f9cb6214a182d1c30d910a6620a819b168908d60108013015d08862ff892c83f7084c1108218810f06d40438aa4831b21fc7894087835a021c1e6818d006207ec14c838f079a1d5c11a87cd172108d616483cd120a0f0404c8edd179a214444b885311aa213451a8361102202641e08163060a16b416b82348b5b331c66685ed1b310c1635e823f088a1d841824299810e0f340fd8edd016a06340188299071f2eac65e4299879a3b741648099078200c45e68853053222041c688690496047435e85ad16ed0a661e68a3506c23b741648099078200c4429885111aa225c14c838f0f2a204608e8b5d16ee2dac2f685fb1b321af4943479586023e4c3b081310bf6147214cc853110221346d983c102c621a43ca88a483f72044043818d053202d404c82c503f52f362e68b5c85330a64408c2b917151d5e5c883e9058a24145934299879a17fc28e82991192204214cc3cd0bfe14743f086eb0db21af41f987d302da02641e08853106a2204125821d075e1d5c5df8d4d058a0fcc14c80bb22a603da5dfc3cd17570fcc1628a1186fe10424c6c3cd0a3924b63758773088515be2ff87e10a3a1b64375856e831b06340d6490587e223ae1b9841091330fac5df48878eea110a441c00d01ad06360c681b48c4b0fe45f542f185ee0bbc312824482370eec08d4287a4ae39ac496418d95be021c1e683f5050e0634168841106fe2f320c6c087079a0a1c76e80b5031a0bc457c803116224234157821f1b660f040b1837306722c9c5ae82d710aa24b2434c3c102ea3e4c4298131110217ec94e824a8b5b17ec94342f1881e) (ReplayFast.packedGroup 6 0x18e47f242978e7e1404790903f1f9a113439f8501207e3f3438d873b1faa199c16d8fbf06363e0c02d831724b21a6c344871b0b021a9448d9079086a1a442a18fdb04120d4c14b87ac8637019c14e88ee862f1a2418b42db85b6496481f8fcd0d160c6c352891b20f20bd47d490750022258a18dc065062f3ea431c8fd125a20bd216dd03f089a3f32144c4ff016a1cec39f85010e3610c418d8fd31f7e3f542338db11b6a1bfc3118d05124249ac1448fcd0d3240f421e80170a860c5c319858d1fa10a2634580531a0a246c38b937b20f2247433380db037213643f186d10c1e0f944938667019227ac10f82891036222c2dc8485090e1b3c98087db05b61e4c3a8431b86360e1c28084ff0e7602d418d8c3d00aa10c403b873f1f8e18e431b8ff307fe1c9c157932b13c51c9e7fb8c2b043208544a2837906fe30fc3aa87db1ff10ffe37f82b308020adc1ff872713c630dc5d188790b9a232c4268c410fce255c6764c3d88b649ca18dc4ff016a140418d8c3d0d3240f421e8017062e119c6e78dcb0c6611947f946338c66158261ecfe70c7211bc7f2431b886213fc05a873b0a021c6c072831b1fd244347c6431b81ca01dc3118c3d221a1a6421e8f2f1f16150c682863912420c6c79b4c3d81ca3f047f38f8500a6199c06d826f055e0acc06c81a7185510c627f80b50e761cfc28092c51fc2437c7e68fe90cce18e47f2846f187a3f74861832901ca10c47c24c3d81ca3e142188377040231dc61e50df8a0213fc39f873b016a0e1c7f049eb8c1e1aa448d89eb186e2e8c14884850bda13540b188dd106e20f4747850f21bd31de15b823f055e3dfc218829d06e631da7f0d2c51fee3f4c7f39273251208047f0840301ca3e2c14e80d9034e2cc2944cfd300ee086c7dc823f01ca3e2c218829d06e6304c1598c2aa4e71164934c6391fe5496631c8fd0822f13fc05a873b0e7e140430e8f2b0c7218dc08b507d8d161a9c48d87170f9e278c78c910d1e45045e7948f2720fa086478f82150d1609b478d831102623af408b507d9ac205b4962869b1e461a2422b92d7123641e417a8f1d032e3c6402d84350d22150c796932906a61c2c3d988c5091e41f292bc37b1469492e335844d24e5490e34d8214a47b1a2c355434d85f60d3206dc68b01b504ee30c83ed0fbe1c24430813a8e931ba43a44bcf81962f3a91ac3d30bea48f2917c0330ce2109286dc0330d124aa480a489f913e2012448c06104ee408c44882bc8da31a5486d4673893a00dc33986d0909f213c2025213822a14f2908c61b2299482e2f8913d0a6d42361e3908d082147f65af8ae1013e2a9a170c01905c147c61cf8410a3bb486c31651d7879a11122fbc5f70311474e8e692ef032142ee3bb90baa39f1b9444351c9879a3b7231fc6d90c7d3e0606591369743032c5d04f2f9f0203ac79751c1859e48ba747c5ed2415345e1be8e8e98cb0f5c632491587ce345a1e8c3d11229457e1d480030d7a0e6413444c9911a13224b1c06112c51536035854c915b0fa4456492587822492173c16f05cd441e2b29106a2a7117c7b6514f878205ea792c3db075d381e0628e0681c3038c07280e101d23c92890c0f101de3c62883c073088143e600b800d015d432635086629e6f432479b80eb1f1143368318fb19f623db2864c0e101ca3c9a85dc3d3065d42361ce8393064141560de90549b5b0f446d6507f8bc624c2839c2550961418e233844f232541560e082649f6311347ae4ce78bbe17746734c898bbe17746444f518d7a000a798c06d04313c4e3358e849e1f2cdc2c18b389dfb2df42c18b869777178c2ef85dd17753ba630084ac974b191c5d24bc38bc2178c2ef8bc28a6714cc8904bc98bc2178c2ee8bc89dcb46248d0845b1ec13a961ce8393063d3a5e42c81908227065c0894e63970a160c5bd4e13a54e00226fbc06b00da44aa6f0c2af18f503360668e629b8b0acc15b8acc918b005c6e2476d8eda2312443c5fb110d0a1e04f86c7050d0bfe0b1811d05fe05e26c8c67b0ded354e2fd877f0a3930c608e8c3102f1353e16b852e868f0ebc1a3829e91d70f2c4754d3b9c262c9a691c67f0f0933661b9837905d1245e6a689170cc5335e03191d3010105061bb81eb0282204a66ac67f0f15331e33e81dc997741c439590729967073485d4caf8bfa14e2441c00f11053296007800d01a9327e00f801901a51d668ec87590bb1245e48b802301a5319637687730889315e3ad82e897ef0b5c1a1c3e70685238630a80c917ed0bc61de85e911c104a633d878a8237058c08d82f102f902b61ea80ac814f17f41ea80a7025105261f4814898a3031407c4c0b87da3782603d26709a92e2e3d3815694ef0f344a7c3f1129d28ce16b8868942b0f34496430187660c02043c08717210a2e171828a93af06e49b181e4810f021c3fa8b8a867f1e7c19f482b8f3e14642ba47958f3e1e8c91d465983e24cd219fc7a3262909c6138833e8bb71a7483f41f7808641d2043c1f7010e2cea139c3e707de3362043c273010d14be10f83bb105109ce1398b8c868b1ba46c8427387960b44482803117560dfc1398edd0c06250492486e70a5e062475e821b0426433c020836500ce0d12297c30d03e2086c10990cf007e0d941a2c7c50673020423b874a84e72e4429782d106fe0f2c508839f0346)) (q (ReplayFast.packedGroup 6 0x3a349638e9a8863417c0f2826f121e38049638e1085b703a40008203041a083c08b82bd216e247490e87170fae0b6c0308431090e125c13b82891dd5125e0f283291221121e1d587d5074609bc15081e50d2e0ca43d985670cd6109476f851f11724b1c71492791dd90b6e101820f01d200041068117057a42dc48e921d07560e8c16d82a1111e1a5c743805b1bde01943eb87d5037a065c87480d50e1e36bc0118d5b093a19f474a42db9d0e016c9428dee81d3080c106820f022e0af438b80e905b610c4743805b1bdd10c682f80611bf10b6e1d383a305b503a60748401874e0e8c101820f05b70d5c48340e985b6080c106820f022e0af438b804301d2417c70a83331be903a66f780e91d1611cc83a42db874e0e8c101820f06ae00041068117057a1c5c3eb83ab05b60a7c200843120be09dc1ff8e0e88631f5c6f7827907fe3a62200c1e518d237bc23980e91d150b6e20983a70746080c1078357041a045c15e90b7123a487438b87d707561f540de82db03ca24441508699221a198c239867d1d1612f474a43ff8d321c6216dc26f074e0e8c101820f06ae244215ec7171cfe3a7c345815d1c7e4e0448e921d057a3afc19990e3100a3a8c16d831b88ea25a216dceab0002010c1369039258e388c28f8ebb063a47e215ec7171d3e4e0448e921d02ba38fc83c87d70baa0eb42e585c3037a0af475582db1d46104c18485db08e619f433f8ea71d6604f475d42db9d3e057471f89e3100a1b4413783290a864b5475b8c83053637ca15ec717132e159c75189e3100a09bc19492d51d6e320c2a68df2822f0834101891b022e3abc9c08e7e822f246c45d820f0406010c1d183a7216e3b2474881171dc6018415e878f265a23f419990e306ae3bfc7258fb510f2232c368854302b2065c70284c11de611dc83a42bd84060834107891b216e3a4445d81171dc61a5403081bd1e1a0af40f3887911961b442a183ff0d2e0b6c18d43ff9d221a5403081e710f2232c3688ec907560e8c1d382a11e12320c24b8e051de603640cb83551c9615241988eff08ee31a218dc7d70faa0e8c1d387b30cc60d5476483ab07360e8c208840314120c5e14d829e85b7080c107891b216e3a4445d81171dc61a5403082bd03ce21e446586d10a863c3402187d50746170c1d385d10c8e19fc0e987a90f663c2c1aa896f00ca38b40838133194214da15ecf0d04063a443eb826f04ee3c24144c6970e3104f633785250932107a08bc2031d2208343eb83ab0baa0eb42e583a30b8617440de8413022e3c342ed89970cca19f433f81cf1dfe14dc7838f0b0a4a4b1c20f8037092212646e78ef3254a11cc14f8e0504ea320208bc203041a083c2098e911d921f5c3ea83a3074e06f43c7869306660d5c08b86630cca19f433f8f071e161d3c09e8f0905120a5e137871885133a44199869300d2079443b88e5203a1e7209ec2770d62275a08bce9106660eac1d1869905423c2413b8aea82074d9c9be8f1481831a243458e86817341e438b905f1d32205c743400f9dc6113c6c5400b8a0213fc39f873b016a0a2408b8ff71fa637346e48f29207e3f9c0078f8b00b602e47dc81b7047e04f461b8ba3187212142f684cb018e03240608bd9182618c40d383fb1856068420085cd20ea2834426802b00822194453800b02063e7209ec0b5027902e67e98501017204f622592688173080c7e380431f161a543e78879119618e483a86d11fe615247d6400f822e13fc05a850105123ca481f8fe70e7e3f4c39d8ff700c60c6c31c8ff3001e08fc43a8fb8801f112c05a8fc700c60a5c7dc803d141a218c432851f0a4e04f42498f9d1f5a003c05c429780c621d208bc28909fe02d439d85010e360a5c15e811705b63c64886831685b73cac33382db062f3c8c22b86391e4d0b6e9628f1f04ea41f208bc28909fe02d439d82bd1e56199c14b85010e36045c791910d258a3c6418b8f1e822f0a2427f80b50e760af47958667052e1c6c34482db1e320c5c02d8f1f022e18e479386a5123641e421a82f50d22150c78e8f2d06a6056208bc2bd0512045a16dc28909fe02d439d82bd1e56199c38d83ff08623c7c14e82da8863018406d43ff85120af413782db822e036215ec4ff016a0a2414b873b0a021c6c81f82bd08620b6c1ff8fe91f921a2433586a9090e246a1ffc667016a0b6c031863907fe1a2c354891d123648742438fe5104e35ba243c0630926003c04043ff9f82121c34483fe88630af4280903f09fe02d414482970e760b6c21844c7802e123a218c4ff016a1c6c218866d090e1a2c18b86a91f1a247411f8bb8890f19b47e48fc1047e1a244a48a0c88631c6c2188fc9217a3e32218c71b0cce10c47e08f85062f016418b44318cce140438d868908623dfc02186a9123641e431c90751f120bd47be44318d12199c280871b00b60c5c1ffcfaf00864b4431c90751f8a0bd47d3431784ea036a15ec501207e13fc05a8289052e1cec38d831b04060b6c15e8689062e3dfc7dd805b0cce18e47db86a5123a246c90e9079086a150c17a8691104e3e947de88231f1d0c5e34480b509b206dc33686a9123a246c90e928b20f20a44506823f1ba23e3402d9087086a131c265803d084a40ac4f942bd84063fa47c28fb3047e1ab461c891f019208248638fdd08060af216dc463089a) (q (ReplayFast.packedGroup 6 0x9463eb87d304a109d6029828921c505863eb816083ef00ec6c58d731ada07dc14b828f1b261a646bf827511f90a5e95d871712361a2c33586a6851f1f5c3e9871b0e3a363c128c257238d07de95d871712361a2c01d87d70faa06f4335924b0d4e35fc38d84130cc619f46c7871d0e1e364a015c3a707460d5401d87d5005607dc6c58d731ada366c345815d0d3a1c5c3d9891b0ac640dc6c341f788261f5c2ea87d5075a172c2e181bd03ee3a4471d8e9d00a21a742ed87b30cfe158c74d82811d1a094440f41f780a607dc34e8f0d1caa0574144c87905074a9c140c467262507de02984130fae1f540de86630cca19fc0fb828105121ecc2b182828513200472a42838d16014c40086ab1ca63924128891c850307dc3ea8f0d1e161ecc019807b0ac6207c77f8251a43a26ba0fbc7d508ce3c343d984650ac63bfa015c3a707460d5401d802b03ee003c233803b04ea35fa0fbcf41050607dc6c582511ae507de141828103ed0a0e3ea8e4b1caa391406087b30a861e62140d32b11f6057477141f79d2200be1c38e86805700ec7a083a707460d54341802b1d2235cc71d8e871d3a116c017881d254e41e4491843505ea4df42a18e8d1d361ed43d6402f88b64c4a015c68300763d0408b802b0d2e3c346cd8e551dde116c0ae88790e2e4a9c48d800900f64df46ee802f1e2e095475e8e34805700ec7a08117074e0e8c1aa802b066235b47258e451ca2116c0fb891b0e2e41e44f190870e0a116c86d42758076071e2268d8a80571a0c9bd8717123621dc94b864700761f5c3e98275038e09bc15f82c70dea00ac1408d8b1b26363c333871d0d4d00ae341803b0056362c96b8d8e8057191c341893d00560d9a13ac03b1dc63bac84d84671afd071e341937b0e2e246c43c92a710ee4a5c32382ab007607dc0e3871b059a09d4140924b1b150a0601d845b001d09d601d86ad1b160d9c03d802b85d600ac0ee41f79ada392c728845b2135071e3e981f7088e44a40e38447165e1c2478486ad0fea0da20fbc7d303ee09d46c98f0908b60da466187f1198909d63e9828304fa0a0413a8ce319ba1fec1b442758e06127c66741f78fa6071e6378c730fda31d208bc03b043103a619980b98fa6330466f87f119c100ee07480b90076083c1068203022e03042268ec11d463a1c722815d0cd6259209ec5651ffd02e601d80b9041a3abc1078ec90806080c748820f1d92392c19883a307560834021803b088e0e9c1aa88f9053e3abc7028275073610446334117807601a4223887482031f5c1ff40e9807602e622381f6807700ec05c80e91dc502e601d81170e2e083c76482031d22083475780b91c9641e4030869513c6201436890230f9e09bc19481c70a864b5478440e98076045c38b820f1d92080c748820d1d5e02e472587d501d2381413a80590f9e078c871868306520c6c78640e984060834107803b1d5e045c38b8ec91d2202e4725825f080102e63eb805d157e0cc4811868303c60a5c784403b822e41e438b820f041a080c3eb83a3074e0af485b891d243a00ec1aa80b90d16417c08080e90faa172c2e88e431bca392403182891caa04f4722857700c21ecc81186971ca104f63eb85d5075a172c2e181bd08261a742ed867d0cfe393c729813d1c8e11cc19342899c92172c2e8878f06664cb42bc81e51c8a09dc1478e508203417c34581011c8637941448e55066620140f28e4504ee11d48868e508513265c722806113c61b44811826f0a864b5472841018d161f5c074c05d157e4aec0f390231d9e3b5c13782888173080c1d383a3041e00ec1aa820d022e0af483c80430faa38ec07480c11d0e0bd402f83891d1a10d42198e9d0a861ecc34b80b91d3237bc25f80631d1611dc04040e98076080c71d820f1d060e9c1d18355041a045c15e90b7124249ac49d80430b961744074869d1d3a0c5c746857902010c5e0348475010103a618b806908261f5c3ea81bd0cc619fc74d80e91d3a0cd43a7879d0a86152c22084751d1903a63ea87b3132e03a218bc4130fae1f540de86830d0e198c74e867f0f66265c74d80e98a863a34292858a8077080c106820f022e0af485b891d243a00ec341868b0862030201dc203041a083c08b82bd0e2e1f54074803b20be079c9bd826f0652071c18b84878d3a0c6e2b987b2862f41e438b902326f60ca40f3826f20be17543ea85cb0b86174418b87b30d2e244470643178a8610d44888df8838f0ca410781c705b724446fa41c7822e1c5c87189111c2900ee0748203041a083c08b82bd20f20e8c1d382db1d0e10d42a181c7062e0d5c01d43178fae0eac1d18697062e1c620e3c0b9053637ba01dc203038e387c743820f041a045c15e90b7123a487483c80431d3a1a4474688c503ee11dc745803b1cda12f44478daf1d2a124413080b285b7080c107820d022e0af485b891d243a010c1d183a705b60d5c21884871c3e09b418d8e8c890f01940e38437010110c61d383a30406083c16d83570826010c3eb87d50b8617440de86630cfe074c74d896f1c3e071c08385650a510b6e20987d70baa0eb42e585c3037a265c18485db1d1a11cc33e867f1d163a5409e8e9a81d3080c106820f022e0af485b891d243a1c5c3eb85d50faa0eb42e585c3037a000407482db08261a744cb85730bb61ecc33f83290862) (ReplayFast.packedGroup 6 0x31ac7848ccb0e0633220a2c03300e63c3497d8879254e014c3ea87d302ce38b4480814500f63c2c00881d103aa11943c58eff0b2a056a0b3c1071d7a1f0c2b28c96828b240448c8f0b05d60a9a073c0db00563a4406080090076086406f80bf1e1a4bec43c92a700a610a40079312817f051401d803302ce02fc3da8eff263e207c90e80e71e0e19c40b490c51d7a38b2073c7d70fa6095c37d8ebd0922108471640bf8076059c0a287d70baa170c3e980bf1e0e095c12886fb058e1d0477984af01ce39d47024167888e0c2400740bf9e1619d40a2839b074e05a40fb82eb0646059c6e78225017e48ba112c8bf126e4b7c28f876882cf00cc0b341f78d7a3c2c2ea85c30ba2077402480471c5a14fc6e784b505f614ac24e8cac82d300cc12a8dcf02cf127421188c3104a4c7a0a2c05300761f54323867d0cfe07540e98f071e1600cc0b38ee3001e1a540a2937b06521ecc2a1856720323bfa0b3cf0b00a61f5c3ea83090ae6111c3d98329028a4dec0f186430d1e09bc1a68f091c5a1c4439f810709021684099414590e648744b7922f1c5a03a628f91f881bf030401580db00121f5c3ea81bd01be03a420986630cca19f433f81cf1e0e3c2c0a285730f51051674881b907461f4c1d383571e1a1a4c19992fb0e9e0cb466f8c290d821912074c02b01be3a4401d8ee3001e03a43ea87a90f56150c194814481bf03040158e9100121954074869d0d2e3b8c0b387ad02d2373c06f8e05032e06ee81d8a4682d33c24771803b02d238140078c8282d3011c0de806b011200a467e903a82cf150c2b38eff00664062074c02b1d2200ec10c80db07460e9c1ab8f0d0666059c16880e882cf1f4c66d8ce10fda337a0a2cf490da10306015803b1b15020e20893488057036c004803b07460e9c10c802b1ae61a2c33580831afe030400080591aca097c1ab8d9b0666051491e86a7088e0a3c8868d92828b00ec6cd866b0d161f543e9891d1236487438b893b03ca09bc0af85430aca1e746c3874f08c609b46cb84251ad219fc14440c18076020c6bf868b0faa030448d871721c64dec6cd8329090d030601d80831afe01cc335868b2212361c2b280c11b3608943538447051e400c6c940c1a1aa0c22041c03b249619ac2268061044a366c34581b91aae04e43e4891d1236248c90e871720f2079c9bd8435210e09bc194832b0a86183c96a8d93190613143838d65260201ac97e84930a2235840418037101a109421185e50fa222ac0b3896f02d100ae1c380db001219ac23381f7050600ac90e891d0d5648f4060825f1d3900ae00480db03ee0a0c233866b25ee147c01592a712461aac91e86431d360af41a68e1e8057036c0fb8467005609d474d896f1c3d00ae335803308ce108c24892f70a3e002406d81f705061f5c3e981bd0092041c15e8053028a06ec1948133025e074c0e586fb05b63b9c0bf802b1b790b6e3eb85d5075a172c2e18413192e176c2b28f02857b041c02487d70baa0eb42e585c3037a3a1c74e84130bb6074c099428388ce19ac1d183a70f1e1a1c1ab86ab123a246c90e871725f63a1c74d8073135e25bc7468e1f0aca40020fbc4670cd600cc3eb87d50fa619fc0fb86870d56247448d8923243a1c5c95392f708464bec28f84910f1607440e586fb1d2a00ac03d8daf009e45546f741f78cfe119c33587d70baa1f541d685cb0b8606f40fb84130cc6176c34186ab12464a9c14142898a3e0c743c541f788ce19ac01987d50fa63a1c777923d123a248c90e92a725ee051428f81f71dbd0a0e74e827580a60a020fbc7b50f050516237931e81b73a0c01d8d7b001205147608695089e086476480db1d9e320c6fa828300d6113c34a80531145036e335803b1af6113c34a803300a607dc35480db123a246c137921d20f2223c84384df06a23b0a0fbc71b04a21cac76641459d923a0c0de8009007635ec02981451dae1a4c1d383a306ae104c233821903ee1a6476782750507405438d871d04a23b3213ac05312361c5c0f388c104de0b6a0fbc66b0d2600ec6bd803300a606e43eb87d5037a198c33e867f1d9a3b4c860874f123a246c980921d0e2e1ac425e81e71d9e3b0c137873f0e21051620987d70baa1f541d685cb0b860c242b9869d0bb6111c3d98665065206ec7644009807600246bd8e831d92045e029868b08ce00b495a40b980a600b61418922805700b433389288013045c01d87d70faa06f4015878f03ee02e47488e4b00a60ccc34992fb10ee21e43c692a7006601ec223800f08262464175814504ea073c004866284eb0a9c0ee8f0b0c8e23dc2a1843c828b00340248e2d247249f2004c2cd04aa0afc6e78009088e037c702927f01b201bc0c5925f0a86051205cc11700560e9c1d1835501720a2412882751c763a5419a871d165109d613a81f6851307dc38d828908ce1ab2144c91b12461c5c95392fb1c7605860288280817300ac343811703ee1e3c1d383a306aa058414482cd05a20af471d8e9900a20cd439f873d1d163a5423680b90cce1aa43df89231d7a4a9c9b58e1e857b05840298467127d0a260b082510512199c13a8e9485131a1c353891b0e2e0af497d82891d310af615e805304490af671d833516510586343871b04a209d474a8e3b1d32199c14486ab123641e41c481608513116c0b0c1611d0d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35fc20986a100ea198c332867d0cfe073c0e98d8f1b2e1cbc356891d124e4874004802b1b2624ac6c184ad0932107c017808b0d9d00be3e98b630ec61b04611402b9aee362c6c7872f0baa170c3e986ff216a360c3a384ad093232c46928763083d00266cb85c30ba2361c29b85251aee35ec1cd83a308221f1c2018cf2800b00bc000803b0012362c34481ff1aee19ac42481bd0faa1f5c002803b000200246c5802f005635b402a80610cc6009c01180712116056c6b281eb102e014c6c9406183de07cc34d8d93102e057c6b240558d121f5c3ea8543086a016c6b280550cc607cc48340558046422a015c005005e000401d80091b161a240ff8d77040235ec3eb87d507360e8c0de805f0712421c21a8d9b0a861a7c3d98663082207ac2018053148628243848d92800b000401d80091b1619ac017868903fe35dc1008d7b0faa0e6c1d187d30c8e19f433f81d503a6363c6cb81030e5e247490e896f1ad2015421a8543000a35b41c48d9b0f6610440f584030116014c3a28cfe800b48744b78d69126a00ac0838d9b02661d3c28f8765083e109435f800526010156344805f207203a46b6402f8076071c004c42900760e1c007800103fe0e1c757820100aa00cc03d881f103a2084004921d20f24a5c035802f1e121a3440b84331c0a12fc0308ef280d710a402a8387000200cc03d881d20f2207c90e81ff04023abc764803b0fae1f541cd83a3037a3bfc23e89af0fce3c2c786867f0d3e020c331406180663abc764839b07461f4c0308e4b07123c343da8f0b082219d4201842506d61d8c5a0406187360e8c0cb8639082206ca004ceaf103a41e40048f0d005e3c247578ec907360e8c20884030fd23402017c7d70d361c6414e80be80131f5c3ea869f00121eac2a181eb13121a3438c8f0880571f5434f83530f6500263ea869f0f510006000802b007635cc004820b1cfe00bc233806b1d1a037c74d80b91d3a31fc48e921d01fe147c03040b98faa1ee4090406b8826119c3eb85d5075a172c2e181bd00d63a742ed867d0cfe3a5474d872f100626ba035c4670cd600cc3ea87d30d0e4c74136891d1c3e487418880ff258e147c66a8e9a80c325bc70f8311026205fc0758dae800302e401d8009041635dc01580c112361c5c82f8d65000235fc03090231b26278c13780530d2e366c95d8d6d00d641e448e921d0cd6113434889631b0e041c06f8d690362365a029c7d70e31000605c803b0056030448d87170d161f5c3ea81bd082605140b48d8700021a64080866304de19fc0f390390a4a365a000c03b00561a2c05c8009041635dc060891b0e2e059c19487d51b26408c02e8d6d0002121c6cd4001817200ec6c98009041635dc060891b0e2e408c000802b02d20514029878f01b61ef20b4c0b9007600241058d770056030448d871720be3594029868b02ce0ca43dc8d9b257635b42b2857c828b02e401d8009041635dc01580c112361c5c82f8d6500de111c8868d93204601746b684631b0e159492f4053807600ac34580b90012082c6bb80c112361c5c0b3832920f224740298d970cd205146c381e51afe118c6cb832903ee366c3a784131b0e48740dc87d70faa170c3e985d1037a05a433185370cfa14946c793011a7a1afc20f4169865207dc6cd8d7707560e8c34c82a11b2605a413b8437190d07de3ea8bd083cb018422b86910da24c646cd4145805600ec05c80090d16082c6bb80c112361c5c82f8d6502ce0ca40a28d9b2576241c6b641b1889a25ba0b4cd7707560e8c1508d9304ee329c3cb8c9a82cf0794402826f04ee35fc0808d92828b0514194834f254635b20a2c7d5036247a46bf88cf1b25014e3ea87d300a5030601d8009041602e46bb802b0d1619ac92586ab0d4e35fc22387290182364a090c69d0ac61ea207fc66b08ce4bda073c2610df502e601584670171037e3ea87d306261eec69140b9805602e49c040db8cd61f543e983130cfe1e2c28f842523ee48f2029c3131a4500ae004803b1b16082c75780bf001200ec6c5820b1d5e00ac0758e731b9d00ae004803b1b16082c757802b01d6373a015c0091c96037c06d802b1d2200ec6c587d50b861744073805306260dbc1888f0b23d238b429f8f0d0a560cf4591405380663a4402987d707460e9c1c0807b06520d7c40e86970e2e1c6413781e281cf1f543e9837306f247a4691830d1e1a3c2c78387db067a337a06fc0db001200ec6c58e9100a6082c7578f092656408a06dc02b001200ec6c58e9104163abc1d583a3088e003c23084651de63bfc06082a11e1209dc74883a3074e1d7c0a38e4b06be3c3419e8c7081831f5c1d583a30d32443414f871880570024748803b0182392c01584471b16014c232800f1dfe1ee43dd8f0d1e160cf4349874f26f621dc472879d0f36150c3f488711e1100ae1be837f0076362c029820b1d5e03c407280eb1de638146e78033061a3c1c023807b103e487442080db1c5a03fc06f8173024225bc293802a81bf38b487781b50c7213ec77f92af1a0d036e0bf81310a3e48ba060c03b0012082c1bb8d8b1d5e241c05fc0e51c0900ae77f87bb1e15002601d83a3074e002406d802b0182086474880df017e0d5c0738ee3082602fc78683330fae17543ea85c3037a051416681cf04ae095415f86631e0e12d46e78699093a) (ReplayFast.packedGroup 6 0x299202dc1032492180c1ec816b0fa6196c32686f70596016c0c4820504c207da082c655020907de32a8281004e197c2038cd9075d037e758841080b7040c924865b0c9a1bdc165894107b2104c0bf80df00b6141c23c405b8c9a009c32f853511fe49dc02d40df8206492432d864d0dee0b2c00e80230346034c4a08027002a142c04080df1416292c15a80e282070b444a092490dce0f6430181f703123af432a8103146a0a0620883f10209037e06f85350a823d0c09941039282492437383d90c0607dc0c491c9038e05ac3e98407120a193432f88ff01be196c209802302120ebc118897d08f211f495b810304120a8a13fc6e5249109de1eb86e7088909d61eb914884df1a1414c411f8bfe047a136c17911d214b212dc2ad04ab087c0658dfa84a717ec128c6e7250d08967ca8f931f1e0be411f87dc83ff1b9c6af41f7802a008c8e485b70165079e20b8cae83cb0f640c441d586da20b20e9c5ff01d9071e3e9816b0c0647620dcc2dd06da06c61f8835482c3135446d884c82bf1b346814145938e47444d5411f882a4a6a083c5f50fa6105420b810680f7298c53489d51132283a02dd1f104c501560dc8413036211e423e805509f6037c32d86550c9a007400a8023038e01ec3e9839b0756000438786f300b60994059811f01aa057c0a2816082bf000473c8f071e22375484a8eb280b7104c0d8847d00aa06e4108805b023f069c0d289b513821fd44e5405b8362015432d864d082611e427d847d0372071c03d87d30de61954387800107560e6c1d3801d0cbe008c06a805b02c20514135930f023e0c7c3c587c702bd058632d864d0de619543878160838f136403b801d002a05b40b590ed006a269c4dd82ab0c2e031c07c83ef139506e620981b108f218dc23e805509f6196c326801d004605cc73881b90fa601ec0b68399006a488437b82cb035506e620981b108f213ec23e802302e639c402a865b0caa193437981b9038e01ec1cd83ab00021c3c13581451e0e3c446ea87252689071e20981b108f213ec02a847d004605cc73881b90cb61934379801d07320ea401a8135028a083413541b98cb619343798a7d14ba026c0dc807b026a1cac6e541b99baa1cac6e741b181be25f20b4c7f11499059e30d8574820f05b40834161951a277c53e8a670e02031c65d415f94f21b0c52d4145828a295c36689fc828b1b0c36289f080b7104c7048ee71e0e3c4402d84cd0c4d014e029916a82430fcc840411f882e09fa083c61d0bb10406121810082070074011930a81bf037c2238074820312744f840ff93461fcc4ca40c1818228e43fb8a8081831ffc06040df8826037c078c46520c503a651e87f71511037e06f8413017f112c05f40e7933e1fbc4d140e5933e1ff44bc40df88263ec206dc65b0caa193432f80db1c06471453940db81b61fcc3f78a7c81b72a043fc8a8c81831fcc52140bf88c63d7a05cc4ab04b602ca03dc415082e01ea045c2d11421020e2f992da80f718dc31885d880f3119c8fa4075803a005404040718586252a035c3c724ad0186063814e80ab104c280847880a745ec2a790dc80a30d24403403b8bea2632019c7a30ae900be26084bf1c1d00b62618df88057126c528400994ce1fbc5344007889e11246c1400588ce11346bf40018002001c22392c5000e001401d8d7f08ce3b8a003c02b000a00b476d800103fe3a8c77180090fae1f4c0758dbd000e1c6c3978ee70cfa12ac3794007805a001400081ff1d4600240758dbd1dc6080401d87d50fa600bc0038d670d5a2474491921d254e03fc0b0851f1c8a1e2c96f8eed0a5638a2003c02d000a002400081ff1d4603ac6de804701ca37e4771866b00660774930915505d605cc0bf84911c52108c45f88c3244a209408f8007050100be0168005001200040ff8ea301d636f402380e51bf23b8c3358033039e455424890930d5900b60158009000207fc1d385d1037a104c350807500aa19f433f81cf03aa074c029802d1d5e03ac0728dcf00c23812016c413005e00b407580e500a20e9c2e88ddb1c220186930808902fe1aba028c6ad123a248c90e92a712de058470c892f1b4d00b671f8051005a1ab2029c06b00c200be01780531d6500be38d87d7005d01ae75780eb01ca373c9908e0480c300cc2ea85c300c203ac072806b095a370c8aa8dfc80d701e40358ddb26423842035c0330d5a247490e888f135e12446e391551c01018675d8ea700f21ab4755930d1239014e3eb871b0e3a1c3c75b402f8e5e1ca43878f10805706f4000802b0cfe015400281ff1d4603c4004402b801200040ff81bd005e014c03580550cca00ac39686a9123a4874030406b8012001400081ff01e23a8a030c0330979014e004800103fe014c33e80f11d65014e029802f0012001400081ff0fae1f4c0de80551d463bb439c937d0066094c48e8dbd243a418424880e71dcd01563eb87d508264322029c00500021f5c3ea81bd1dc63c1c20986a100a900be0048005000207fc3eb87d5037a1a0c01780531dc63c1c20980558cfa198a029c00103fe0024017868701e2001400081ff0fae17541d685cb0b8606f47518ebf1d66104c33e85da805f00bc399872d1d5d00be31e80330932108c90e891d0d5a00ae0788eae80130014000820103fe00ec3eb85d50faa170c0de8d8b1aee)) (q (ReplayFast.packedGroup 6 0x266a004c14501fe2642002c02d0c06051408180050796002432d864d004e005491089410dee12ac0c4813300b60c540ed402d828a039c4c840058cb6001432680b70df60514004802d0a0d02de0028009028a040c2834005800a28544cd4005800a17f40a289910cb6193420a86f5096a05fc0f380b70b420c2205bc009028a1422002c1a302d600142fe91d9001205144c8801d002a040c27e80810c4202dc08185fd0c9a197c20b85370a723af406d812b0f09036e168837f043502de2ca830880eb0f34508402f82ca1f341f78c1a80473a241d740098012008c0178074804700bc011407b85a21d2a011c009002a008c05784151dd2196c32686f513360f340a28bab00b501d620a84af053212c2004c1451322002418e865b0c9a01d401786f680eb01d40048413231a46942268a4513da005401180b324b901d600480830d7a1d0c14189ed148a1b1c52540098cb6193420980150046111c03a802f0dee11ec00481190406083405980b701b604047f5807b22e1036e0418fef22ea090406d41018cce005401180b308261c7452b89fd013a3f8c7e78e851f8502de0418413231a46b48d291611e2645ca004c65b0c9a00bc37b8075010600540118009249202dc08091ad234a3fb43928a5713fa027c4e041018012196c326802f0dee492403a841308f216040a2899102021cac54089fd0c16090c16d41018106469c080871f13f9040600a8023048602cc7f540db8106005401189f1093a02cc7f74009805e002203dc6710ce500be168802e80eb051403d8990805f020c3a5402b85a21d12004c14501b5001601580090fa6051400284fd01b5001603a87d3028a26442098005062100260048145003a008c0178101028a00bc041865b0fa6193437d874482030b2406b40098fa6051406d865b0fa6193400486fb005b0b4404187448013104c0a280091bf200b4773802f05a2104c0008e651bf2020c77583ab07460a94751823f04f22792017c7d301b5002601587d3028a264400480db0fa613f4188844d1c0900263e981451322002420a85c3005a12d401587d3028a066c06d8083099a007427e802f089e4cd46c9402f818e068c4e9402d8826020c01583ab07461f4c32d864d0dea1d0427e82a500ea001452480c9141500ae3e981451322020c209802d1df63b6c0158dfd099a0022015c02b0b861054257801d004600ba016c5c3082a00ac257801d00460404016802f84de066a016c083005e00b2080c7d3028a00244c8402b8106104c3e981451322196c326801500461bec05981011dce3c4477b8dd5097e00aa080c015004602cc00087d303fa139c08c81011b8507f65338a510d9a27d2007c3ab001d051602a863500aa18e404181a700aa0074011862f01aa047c8ec8985005a00bc77d84cd1bf900b604184131dd600b476d411f8046007406a8055023e168c5328083082630ec4e689cf1df1047e011801d01aa020c2098075023e274c14a8a48823f104c0fe84951b01001e0038edb08c235fa041c11f1322020c0d48979028a1fc44d141458106047c4c88055133e18bc0e34083823e26449238415028a13fc2f98083095e1ba40cd4145a48e0514168832d028a0ccc923811f1322015432d864d002a008c05886350c5e0cac37d874c8667047c4c8863900a90cae1678332828b00540118145145a26d4058809b023e264451884df06550cce00e803523b20e6c1d5800104c50cb608f899100aa18bc31a9247003a005401187d323a2476405b8399006a1cf49104145823e264400a802301620514196832b14c2026c4e5432d828a298408f8991065a01520a2c145023e264402a8981065b13ac4be85a31335051601180150162047c4c887f10656047c4c89247028a26e452e809923a227c20a2c11f1322491c04d809d02890cae02a863900aa37046e186350c5e476208fc32b1cde0cac08f832d248d024e01380150046024a196c027002a008c07280e901270f643018f430b6e24b409980928657188c19581ad248e040c073432b81ce266c19583cd07ea2842195c2d1248d03361ce80cc863b13bc2798a4486370b441bf8084862f180c3ba831382660622137c1a301a907561e381d4823f491c32d8655023e13f439d873f0e3209bc0728313061109be924826e8627193400a837f17560f241e3807503ba086a08fd247023e039a141c07505050c4652687ef149d0c2654487ef15090a6632d864d05321bda17ac6090c590b760ee821685b727041e085e323ba05ea007c00104c90016002800e850f0f0414342bd9d42064a090c2c102410a662ff86f4851f0ddc94c4105878e0412144d1dd02f10a0e2098283089a4ae2141c41300f2462a140c8d5121908c64698bee840b1bfc26741f790b218b2082c37b082101ee27784e714a1016e02d807b03ee286c011865b0d0a08c41ec816b0fa6193401380150cbe04120fbc05b0d0a01ec011865b04620f640b587d30c9a009c00a865f03ee04167a181dd05d20ebc1bf8409020907de02d86851402068c4ed8103132a0ac40fb407b8206265408192491322016c0d183d9120a0fc43e9816b0c061a141028015004e008c32d8231075e0b7450a8133031212ac03d87f3144501ee32a865b0e22007401180d3243e01ec10f89f4840b0aac102426187d63142102ca1b132a28044ed81f7979e) (ReplayFast.packedGroup 6 0x413c19e900a832b0fcc4b840558e12032c0ca403590aa447a00ec01d086600d402a8a6e806b00d421987d3150501563f78a86803b10d420580350866004c01081af035202bc00e86bd086e289c0de89c30132202c02a8daa886f1f4c4ce443593fe10ce1bf8035084b0e6c208440b806a0e6c8f54235940627dc3fc89fa806b2fac0e0801b0386102c1d7816b046a00d220fc1c103860f2482a8f51075d105e37883d720a910061fa83cd23c90d5e2008417151506c64e289bf0fda27220beca3f146e1fb452040e582fa0eb4072417d82fa2672072c0e506fe25da072c0e5084a06be0098025035204b2072cbeb084a069c0d4897302fa193c00d80250cc21034204835723ca03943c5841f02ae06c40d78974884b05f4212899c8863031c7704425875a25da1a1c7970685108e0c581aa884314043a541b1837e070c0d8441f8b3e17c42898538882f1fd453d441385ae32fa200c7fb13250eb63f889a086df17c42cf863a82fb05f42d18013003602041b786570b3211042cf8025026618e44b9897b075a04744b385a30026006c04081bf037a25043dd8216875b0eb42278461214d0eb679d84491e790dbe0be859f130d05f60be838925620f642fa8013004a04cc0d281a903120dbc4bb896b012a0f6c4c982bb1e0a260a1d5c1650c2e0eaa1b7c0130042474476e80b282fb25cc0098025025a05f42008967130e0ffc08e818b0fa6006c0108179109a470c06a8983075a031c1eb836f1ef50eb60e081c3018e36dc6ef8f2482fb05f44b343a1935202744db417d804a004c096897307fe05f4209896b0742026c4bf43a1837a25cc0128013025a0eb41b083a102c617d43e98661038618740d383a9130e25d408e85e902f239646d08f9b109a268421f898b0a4217643089232871713ec31d417d87fe0ef42fa8413080225ac4c3897f0c3a179408e809b0c763e6c0be81a7106e149420c8977116621a44bd838b0a02101415d8992882b140431d441387fe17d432b801300361a144b5861d0c7613ec040925308020dbc0df81bd12f6261c08e8f8f1f223e6c78d8f97007a161480c44018eea14f21ffc013004202bc34284ba86bb0d742b89130875b367c17b8da88757121481243a7928200ec0d543a18eea09f62cf853c835f04bc4b9835704fa25dc0d791e50fa626843f8899c835f268413e897712ce0b5c1d083a712e20fec3f8899d125a261c434876123fe06ba1d3c27d12ee0f744b383bd07421fc44ce892d130e0acc427427d92ce0ef416b83a1004a006c1d383db07ea0fcc0aa89a112d618644b881bf1a9a00bc70380c510c240c4806896104fa0cf43f543a786ae47943e9899d1342004c4b380210fda10444c982cf015e25b404c8db887430094097835700360e840aa83a907ea47941d487d3074d0ea64b9836312ed0e860128013025e04b41ab81bf0382070c1d083a9075e25cc1b1897708122faa1d4ce1f066238621d3c9a1133a2fac3f682d113250e861d0836312ce25dc08e898717d6285416889a1133a1fb44c943a1825e25ca1abc013004a05ac097812d074225cc012801b02da0d5c0aa81bf037a0e9c7408e5f1c82389419e82fd1daa3b443da8ec7128e3b121d3c1bf037a0e9c17b8e370662395a1d3ce1d0662385a1d0c97506af0e840b681bf003600940e18356825f004c01281c3037a0c8418f877d025d07fe16181fe871305ac3e983d923c90e1e3fb87f114e10d5e1aa8b8b06ad0dbe4b3809912d90db61b18bf681d70d8c51940e389ba452a070c0e301c2448479a80eb1f0d0dae311836b21722d7a1b5c4e509da2d5a14fc2a5047e0a7a1b4c2a522ce090a058c017001a02c21afc7cb0bce20f20b0c1610b990d4e30784e30856135a1a8d0a120f6152484f422f845e18fa1a7cdb709ce3c021a6c48509be20d490c80f509a201dc214847c8693146c0a68578867f444c008907486671834703432d813234e42e7432b8c0649244a083091b210c762fa877500290c667c087de84db17a408e826c8623114c27c88e3210d0c261eb8e2b18ca488436d80fe82031a5c91086b302010be6037925e83d3186c0f442db8c1a3a5c316425d808e097418c82a6800b00146a94299800a1db214ac00519f90a0e002833e84f300143ca426f800a15ba121c005117909060028902847f00143d8423d800a48ea0fec0051af1079e0028d5a838f00146ba419b800a4bca0b4c0052611051600292ce8257001498a4125800a049208fc00521c9041e00290d2820700143bf4101800a202207fc0050cc500a6002802881bf0f1c06f40e981d241bc260919681d312fc261905a81cf1a1c33486a681cb00040728e611cf60bec70d40e59c660be417e8e26803b000400e8e5d1b6a090c75940c1810201040c440b780d24cd2049cc17018e2f5a02ac2fd1b4500760008055003a39e202ac23f047a375200ec2411b55005628985910a6d001e0089292800b001c4c8800501ca03a406080930369001e003810700aa001431781c70355001e02a801d002a02dc4cd85a30102039c31c800681cf00145278169145102de02a86350c7218bc8ec816d023d024e1ec8edd012500263d3828e800f104c0034005800a0022041c36d20d5016e03b80f8805b0fcc16091f2800b05144c8800501064704073402785a22412002c005028a00b400483cd0636))) (q (q (ReplayFast.packedGroup 6 0x3240628bf8875332440638be2870f06bc0d0432b858605a43a2431f859a072c86743098792022a14cc6d900b903d6242819310be20d490c80f5089e134214acb1506c62cfa141c2bf102509e6374920484df087c1578c8a84ab17b44984243855e087c6d288af07fd09061ce91e6847b0bf43b381c8846b19ec35a805c8027004c26540d180260342080c013020107f6009830883cf004c19541c780261d62002c0130009070e00982988383004c14a41bf80260a0a0dec01304f106c6009826e835f004c121419b802609020cac013047905f600981fc82d3004c0f341458026071a09ac013033504ae0098168824b004c0a24103802604aa07fc01302490396009810280bb004c07f4029802600a2022c05d25d10096983851c803b1214200401b8e120952009c013070e197432781bf038200940e181bd1332006c25680e5092e2c7468b91bf063e476c3be80450de5006e00e801b1332004c0d7412f87660652057c09f1cee287a010c61b0b32237a009c013075a02ba009c01300420b244bb40af803a2672010c01d02fa0b14009c0130596008400e817c80430b34009401b87522d12009c01d0036004c0d482d1010e08d454587f314f5004e00e801b081e103425784090cba195c0098021015e12ec0d88711026a47940978a03151629ec04c87031bb104be25d812f010e08d63fc84e4826b0074327865d09761bd40098021015e195c330816d026a245c222812f046a021c36284e58fde29fa25dc2d1003504be00d840f081a069c09789ff097637c44e144af943a28843f78a1309ca2862222ca1d140627144ee8099018a367200dc01d133a0b4c00e82ab0752111400d9208888b111451d401b89ee06fc009801b037a03941be8217075a27a4520821f09f206944d980811b0a168c42984af11020ffc51544f9843e2744605885f11160cdc51744f7940e1fc451044158be21052276c5a311bd13960d4812f825e0392205c5130b2215e21d4c40b07522902266c1cf2519132e1e6826e85171d2c359874c81a303440678029052a0a2a264c2c703c30864021821281af078406b44c58b92171c71c902124a1130e2f4811d0a5913063ba87bc895f237c24fc61d0355127616191e2882b167420a449b88ca442a0adc011001a056a0cfc19f035912563fb84718fde2d021c0c4e7070102de23980b680f3117c03c443585622f3a1cdc5f1086907a62c881e88693187c1a4430f87924952041c3f10105003e1cd800e83030c3c0c0813085ff0f0417f411b8782046a219c3e508e1107e45b84c8868f0fdc1a341fd87ee07f220bc61111590e0e12b907284470e0c11144018c1e3a4a1ffc3c31ae10e861f6849e87130fc447543578a2e14e2180c227068909ae157849883ff1f4c6f3417d86ae05f20cac3e11bfe33a20bbc36305ae0c02069c3d703fd02ce1b18924803b12bc3e9801d07ae02cc8f293270596107a059c01d07ae12bc0de80b30802101c2049127093a105c043849b012a034c4c987f3056a12644f040d387e628843f98a16816700741eb84af038206f40bb86e704d649241ff401d8026008406980af071200740598185095e3b740bbc195010d0076204801c81a705dc06984af08660e84043443382ee034c257819507430e8476e4381855e032483f4177895e100424e8409071206b2069c7d30cba193c1c3817701a60f34200840923ca171494386f70e820b246a68bde81a7034c1c043a187b206d21c0c4af0365034e0bb81bf037a0e841c483d903ca0fe410b8941062a034c1c043a1895e06d20cac43314821fcc51b4177870e12bc03b8211092a0454261898f055612bc2ef84ef074203ec4198835106e22d40bb8195036a13044d44195895e180c1c483db081206cc1fc84c512ee23344cc80ed03290e861d0809d07121024262c9e90fee2812261c387095e294c26283a10712102426144c5895e294c1c380770556197432784cb0dee126c07d8833106e131430183d914b20cbc85d80d2899712bc52982d1098728ac3fb8a5e892b0e1c1088077055612bc24a81e50742130c07d84cd14a6132c24d44cd89de13c453584cb85a206d2261c3a1095e20cc41b84c5098628944f385cf1361131652989b713de178c8a744c3906620dc25784bd135206d44de84c1879a10040ed89a5135a12fe3068d0c897b0ef42e64495838606f49a143a1892a0e8225dca871432302c4ec44af933212b691a80e4893b07040de83cd04c60072200c16d0fa6100224dc4ef09ee295224cc333018a3a8218fc1c3037a0f3c18f449786fa039200ac5f10029125604c8d5c892736246c244878f721ed4192445b8a1e09b211cc163116222cc45288370472453a222ca870fe22a0a220c2ad080910de2ff85ac886b186c2c8863a870f00741c3897687531fbc51f438797d6266400e837d01ca06d4009802107520e1c1ec8603031202cc76e808708671ffc3fb8a7e88171ff43fb8a8a87532fac4cc801d06fa03940da8181125e0ea4069838687532fac4cc837d01ca0ea41c3c38714ea1ff454543a997d6266400e837d01ca49c218bc09902e90bd627382f483cb180c0f24195875225d2069c013004a0c5a00ec01d07ea25ac00e819501a606be1bf8bea81a7009400e83f100360fd40aa83f30042034c32b86610f5625d40df80c5035e0abc4b641afa05e) (ReplayFast.packedGroup 6 0x4b1488691f28ce701040f2466f887607d435140a1826600a405081e48ccb007c28d91168cc30f54659465f8dda1e22322c6e70939189e2ee862685c70b8c0ff463f844e0b0c13146278bbe346a2d2c4e709de34522cec76317d113ae56587ef1591126660787ef181911de08f83ae880f4934200c7ef0fe62e52037c06f005104265c2853f0166188c06e81ad07ea1002079c2cb06f20212028c0510c4e05a415040dd970a13ac29f80dd055602cc7a18603250e06a408481e5061a03ca084c4eb0a7e037415580b31282180c12881a91d7a03ce1e68bab08ed037606e853f09d602cc8e481a90b3a2e0206ec53f01660f3406e8bab1709037607980b301ba02540d48108862b101c1bc90be82132e04560849915ed037629f81e5016613ac4a085a5079a037451a831505920fcc3018251250e03cc0b587d3120a04241d7821d0a7e02cc1e682c9120a1af48e48c0302ca32e46a58c4d19a6347416b83bb0f9a0fbc04e90ea8b4b14fc05984eb079a03741f9808a8a5b0064006813281bb14fc05983cd09d6079429689050352250430182511d7a11dc0798159016614fc8e480dd01b2402c3228d3a88ef0f344828a1506fe036c867821306ca1f143a584770b4914b605982d109d702cc0d4808708872e0c3f98b8888030b2c03a40f3834602ce29f857d0166100429f80f30afa02cc5c284ff0bea187431d91d10dca09fc2218edd072637ac3e98221239e168c3b587bb0e8605a425890f904ba4cd497e82170342041c2458942816702cc29681aa816714fc079857d0166474459c82b715b902ce079861d0afa14b459c853f23a202d42fa80b30c7613ac2d18b8489d72d6c31f8b85246a167c5518131169613ac7cc8b0f023a2dd2059c53f23a218fc2fa84d90a02002c32f866101663472330c63f016a14fc1e988f5244216a43a08fd11fa6118c687465fa3a218fc00584d9246a2d6c059cadd1546095405d8b8907c62da4059826f25562bda2b8c0c7057914b65c2853f01e615f44a091d1246a04ac32f82ab0ae21c340f781fb0a5a1edc351465f8a7e06948e88b8916b62b745b48ac1013a18da2bec57d1705196e04c8f048afb197c59c40b395462c3c59280b315b90d3e063861700c21c0460340f381e62e02195c6e704ee31943b5832a81e7196c29f834f01e61fdc5c440f38afa3b741d885ff0dca110c13f8685176a30bc9668ceb0bc602640bd84e7106e33e44858221239e1dac3168cf102d216240798ce48afb09fc34286610fee15f2330cbb5185e198463d434f8cb60d3c0da45678136129e6eb8ed8869f14fc301924904ea1af459c87f7094e313c15b8d1f0ace3014696809d069d198e08a8176894f14fc68f8c4f1a9613bc15b83b5013a04ac6968bef11b220e444292ad01ee092c64e80bb043a0fec38684a68cc30e04675465f8fea2e2232ec3d91e8624b4099465b8cb633d46a187f51a89196e32d87ff0fee351a32dccf70fe633ea32ac69f0f6515c62b886548caf2f34867465598320acc617464f877a05ea319c0c90c65075e27881d68c9b478442d46459936313460184bf1a39190e80f92068c7f18fc04e809b174d18fe6218099177918f63fc80868a7f14fc5c340df86f2072c06f463789be031c180453f8a7e1fc45c446338136171a313c7d524e9159e1f183e1180914fe29f8b390ace189c31981a9034e2a8c5c48ac116d2018442d88370e46361404a827915b918ce5c18b85034e2b040d48aa318da2b7404c82b91b0a214c41a843116d1189e59c853f16b606a455183c51712069c56083ef0c6d159e59c853f0ace2bdc31981a7158203140d48aa31712053c42d88371b0a189c56e463395ee06a45518b5b0c660f141f586379c7a2da22b3c567171118ce0d38ac08a531d3435e819b0a51188616486208c4f13fc313462f859e15ba313c2cf0c431ba43a645db86e624141ca89128bab1af46cc45cb8b461f1a27cc3c909f1013e31c804e87ff179c3b18a6c879f0fec0d043698a021d32055c2af043e0ffa038c3fb02da1ba41e782270586358c0388bf5001e02ac0b4895306d1171e8dc872286033a840a742df88f21a746dd41d7818a03dc41888332386234c8928e0682470b0c18041138586089c1ea83fb02da358c5fa81d702d20a941b4812312a60b7c2e881128b8702546d645ad85660f7c10f8d6b1199142616085088b3b139c2778d108b1b16842c5c4fd0e961c346dd457d993a2f2c62783811a5915de16781048ae30adc6f0453f8a7e2e222a0c3c30a8115be374886e8acf1fb45c1454d8396476c0bf80de8a7f14fc5c04541843e10ca29fc7ef170d14de3a092488a6b180c12840af8d7a02ba138c85b10ba20a444e827081c7185c071431f863e1f12296c2a308420be2294cd510fb9038e38280cb0fbe499c07145258c16136e26d8517890a1f7c0658709226d14462cf88de8a130dec62a44f9859e253a002c3cd00091306443859509821b7c36984f78f461e7c02e44e5845a0702197c6ed065d132e30f8135034112ee3e281bf10dd12be8e481b2829b146c0a68123228104be15b812e8817186c20544ad902a154a24fc07324a5126e34e8326892f084424044458bea18ea206c49f0c75100676e83ad87b206aa1c5c5f30715013e15c80990bda1b1c50f89311ff6214c41a80fb009e126c7fa43a98752)) (q (ReplayFast.packedGroup 6 0xfd40b6851311ea17ec910851d0bb21b4c247808f0122189485f44a98f4e0dd43e2449982561e8c06d866f007e020223bcb550b122dfa238cb5508322dfa20fc3ed1561104e5b98b010fbe2b2a12ad35d16a1048e15b825481e703cc091419f8c62067a1a5c3d70c890cb638d863c821300440844283844e0a0a112c3bb044908e61e0823885cf0ed420f41e78256079a13cc3c10659099e2f1862c84cb0f7c1f18c8c84631ddc35d87af0f7a1e8c092415184621fdc0a88b0084632bb40a8c15104621fdc3fe8b9d0fee2b2c3fb87ff172e2d945b987df10b6217c41b883504ce16dc13242678fee11c45568a1f15cd08c60a88ab716662d0c2928b3482a305443fe87f7173a05443fb8b0102a21fdc5b281510fee39bc23892490d7a2dcc5738265013a08c4419426584522b9a115cacd143e2a4a114c09d055e4ab210dc24b0403485c316415182a205cc59a8aed1666062c907801104de2b4a0a8ca99166a2bb4008838115a500d61e0816305ae00d209ac5370369048e0918c7d05723042091c2b5055e30ca090c6bb0ef60172079c2bb05660adc60e4049807e399a023c1dd0092011c0f2403f807e19ca069c21310ea0862053c0030e3a457a052cbc7035900b63d186a28023099c238800f061e0fcc16082270792188c4548011024609e4666802d043606b431081af0c3e128c2548412802311c43118267014e146423883c9001e0c3c1bc82c1120a089c1f9862306961bd413388a9014e187c0d180a5019e065c0f686e70dae065424787d5075e176400886050d5215fc2c98674814b0c3c090820101a61c9a016c3c90582089c66688f107e6219c09080a50d360804173822b00b900461bc83c90eb6315c6478693040247a4016400f82a211c4165800f0ade0042007c15101e6003c23880a70c4606b4165868507920d141cf8476801f11c41658151014e188c00780f30dd21d12079c1510023029c3428264801f0f240d180f307ea004430f816d0596241438a872f101e1ba4174800f10223aa41d7871904521a6409a85aa82a311c43118151035a029c24c82668a3306b424cc5350e4d05fe384816082a311c4133817f02a2029c8e083f5079211de3948410860f142c9074267814e1afa0a8c15108e2036416581a30c460f2407983f5120a241c208861f02da344c0538267101e336475487190d3215fc28985190e51099e1e482cb120a1cba0e6c00f07920c1c208415182fe11c41e4890502fe11c41e48623093202140a8871504ce1b9c23883c90c460214053872882a311c431183c9093205fc0428725101e06b41e4861f07ea00440d08cd902a21a9400081cd08ed126623881a3014e1c5429a84988e5f47a434b92d289331bfc24c472d9a6e1fbc69a44998932183437d8b61099a0ccc42f921909aa2dba115c22b1c991ca65cc87ef244d1c9e5cd87ef17310c4e2bd8575252a144c189426597321fe45c941ed8582089c1e48264814b04840f680a48e4b000c05e871d8d7a4242379c70115e51b3e2ef85dd1a311afe5cd86ab8fe62e4a29cc5130a721aac0404539808214e2355c06500d24532352c2152486496a133c20f0d9e099a132d2050d7e099232bc3c906fe0b2c042450b965e2c645198b7e814f05fc05384710792188c38e8084830f03140c3431f863e0314379431f97fa03245f34011803e004468984ca861b34c43f78d3284371f54352800e80db01b40318218830f031c64940a788e2029c35589f908e2029c0bf860303fa250435592490d0a3d0c50a85b703460f24311850b030e1eec1878411073e198410d8c9f19ae3cc4050421b8e2a19bc040821b061a03820c3c471014e1aac8fd417f859611c2053c47107922eac2388407014e166c27c817f06f60c7a0bfc471080e029c2cd82cf07921c7420887c51cd20e7c0de8269030e05fc97886568bfb17842ef8b628a9b1d2c1458718899b03140648abc814f11c420382cf014e0dec2bb839f0a99029e2388407059e068c1e486230e3a28d420880d9073e0d1428184cd0b2a029c2fe808100d2019436881bd0af513363118471080e0b3c1e4871d08220e7c1a28503146a1b44266874b051606f438c90f70f7d1c761bf84708bfb17f42ca85130a0603840bf85388e2318340fb83328e0f2cb43f78b2e8df72c043f78afe8cff2d543f78b528cfb166c1bf89f90f8e433c33f84f68caf166c1e4894f13f2195c3e3426384d219f413146f58ba232f41d746f3818e325234acafb16022ac4579834f15e119263fb8b9a88e31b7437984708513178c2c4828888e3174c73786f508e205cc90644cd8dc6192432382cd099a1a5237ac6dd0dda1bce2db8e6e8de32dfc0758aac8ddf0df418f46ed8fee1ff45ce46dda1ae1fdc3ff8b968cbf1b7432f8bec8dbb031c0648bdc8da30b343a646cf807e4402362c69d08fd1b06289857500e64b0a32fc0c518f114661eb85bf0a32147432f92208d7f011c87746b596ca2c6425e8aac882705bc75a432f87ae1dcc197411f86c6104a052c11f014a00a2358c2b305762bea2cec59d17fd0a5614a8b2a8d5f072c16691be8d57180c3d181fc8d5316fc4ac46a58dde1b7402e411f823e00a234ac7190e891a4e11382bf04c503f633680fc8d2301e495c451b965e0d8c58c43138b7e146c189438787f60e1a346c5190af1047e08f912e8ceb) (q (ReplayFast.packedGroup 6 0x3dc2382c3d70ddb24b4376457b809e17d42bd840d0b461bb63768419087d15ee354804f246a04c431c87150d961b0c21f91790a4e429221fcb370fea2dfa0fcc20922a1033e0d5816d0bea38ac0fe83d7125a48d491086db0a3a19ec3e9822707f607fc15f83fb044e18740b6829f019e065c24785d902220ba421f814503f216642bd869923e51be659a87f516e51bd654c8b37023a2c12376cb310fea2d5236bc699258a0a8a365caed0fea2c02361c7050e062dca358cb3f0fea2e6a354c2b50d622bb2352cafd158e038c5b7467d9566038c58541d79b322daa027c0870cde1a94354866f03ae1be4352804f15c206a4310885311aa19f2027c6c30fda06a405a86bb15ce2ab4278880b1fda1d8402746bb813a026c54841d78d4a075c35446ab834e2aea354cb5f0fda2d920ebc1a903ae1aa40eb86a5154e481c42691c307922e5c6058b9317562bea354c1a71589075e35287ed0352075c284c1a71595075e36185eb0a12075c04d8aac8a131b0c1e482c117362ab49038509129e026c4268b19165e202c8e1876319d21d845bf80151711075e58082b503ad1a965ce8b9516c6069c564834f16e11a6e0d38ac88d27214c46a8d99166919f66d28b6c8cef06945554675834a2b2a339c1a5157519be283863f96862e5c30fc7fb1739141e28387ed0fea2d02283cb3d0fe22e5211ec677047911061da83df0881139636683c309310c3691b830c89931ddc3d783710dbe1b4c260c1450f7d0e965e987ef17a903464308961029102461bb82c703d61324068881309ca0e9203ac73d2491003e30386091a590016002800f16661fdc5b2400f801e00145af87f316c9003e00782c907e600145b287ef16c601d45b0400589de024400286dc88031ffc5c94005812200140088407034613042908a15031610043f986c72456340c5b944018c46141c05a85df16da2e5c8fe8aa70c422de430484850f9a36fc42688370801148657087f315cd13065718b930d8e2dbc6818aa8895315cc2b287bc860f0b1c3a24091801e188c0488237060e2e6c2608b7f036a04ac20c930316a90c1e04887f7001e08dc59f84c1166e188c0da812b08324c0c5984237892a1bb45a140918022003c00283fb03160ff416481a3046e02441e6841106c214845b98ae7155a18246818a1f0d7a20dc8eb890b0ec2099c2c08b9b095201ac183452185921f3430580750bbe2dbc31e8aa916f61214426883702c61006453890b0a42099a11bc2c9034600442a1872700d6100411b8b7315ce2ab40af8b9c846f177c3e6860b0fde2b945b88aab162e2cb404e84851a06058c1e08a1f07d20b5c365884d10a620dc26d88a7106a242c11b826701f61194290920125ed08c62cd82308013054c00440918fa6187c0b685fb01224a1c369866488030dd44a7834d872a3962002c005069a2adc3fb8aca869b001400783f309d62b2c1e687f3158e022c5624005801e00141a684070d7e2e5c3ff8bbf16850d3631181b3001e188c1f985ab1736001600787f70fe6001420386bf177e2cf2002c6230366003c31183f30b56001212ac63716e1001600782c907e60fbc3e680110c1a05942ef86230e4e2b8c3e983cd09de1c9404e81ad146a250492486030cf618fc3168581000a0954482837908022c543c483bb004a08745b7834d1075191631b8b6e800b1c9c92486d3128219ec47a8047000918fe48491c300c22dba31ecae3143e2aa2310cae1143e2a9a302cd9916e516ae81a808a8b270de40ed432d858e1c34844422d98c21fdc61a40ff8c46316c19640e598c21fcc62c400585920fcc07280050e1a085415182a100c64a9411680ff03c9162663087ef18bd15be81a894e800b07bc00242638e1a1d2a028c2270c7e457c131800100a1100659582d71629054690d8266801f003c578800f02a20c6e58087f315f505460a884010ade2854007862315ea0c6c09587a3083227e4577431b879a0c6a1a6c0c7069915be00786fa88032bf4007c00f0bba177c0a8856f080228545ac4401801e177c0088c4502a216240d182af0bbe100469345898bbe178c5e0456f8bfa003e0078b65001e05442b784bf245615bc1c08b72865b318c1968c5c8adf004457345378f96353a24cca1f013e34e2126c3c30d9a1f2c50f809f109a214c40588a51102093201ac59b0951003e3f9800f16be003c0a88537006a15bc2c984990b12068c55d458982a2003c29b80350ade164c2c4821f07da1f3458f8b09153a0b5c1dd84da8933004456b8165163e2c2424c8c0a8b27054429b8035079a0fc4045458980222b5a01ac011001e0544622803517e6068c5e083811a2900d615780348a6f003c292c7ef16c5136e0b18855257d1266292885a88032fcc01ac01b1a29003e1f687f30f9a05440078011080212641fa81a30d56285403a836b05562de45708aa7043e41fc13c80bb0d7a18943d78b29006a2c4a24cc00f00221fcc56284bf15c1003e0a8800f0a6e004426d924912823d0c36986df008e0b441bf838903f619f424c836501b5136e29b81510346136a29bc151001e14dc1e684b907ea022a2bfcad90a2e2aba2b7c7770d761ebc1bd81250f461efa29bc7ef002214dc5b8838115c914de5e2826f1751136e30587ef16e2136c275452587da1f346a7400f801e2b8c28cc26f16dd02461e687d30c3e) (ReplayFast.packedGroup 6 0x2dba111c1a5158e2e6c04e82b70c8907f626f8b7283db1fc4572407d80fa10f2091c2d706850286011800901422ccc5b281b701422b5c5998af116ca09940918a9d0132058c3e682ad076a087c5ab80c90e120cdc2d6910f11122d8443f923504462c22091c123036f1fc45b14123a4921af433987cd15ae0ab41da821f02ca0314605802f10b6470c430887f11620b9c1858441163e2d8417684c9161102860db8aed159a2c043e683e31b8a02743f88aff014208ac549885310ae058c2f6892511aa2bf491a8ae906c62bac57984850c2a137c31b8d990b76048c55886bd0176189444380b30a1e2bd2050c09d16022bcc31b80a0836f06dc5a18ad304de2cd20dbc1ed036e1fc41218b7283db08c40fe8231043e0ab40ff82ad043e0f7c128923503da1f341378a9f003e2c2a0f6cb7303da1ad2128c519173508c60d2823115ce2abc605885f2432238456c4231843e0ab41188acb19162af2118c09d055a087c0ff92490d7a4a7c43e91c31816104a0ffcb9d19162dc20fec6bb15b22a4415984a683db46dc11441d78fe22d920dbc7f115cd027e00d8b7080db1e5c1b64023804601b4364809e8217089c16783c90fa614d412886e7069609dc51a85c503da323c1a38314813f008c036875716ba2be45618b911816217c90c88e116d501b6004802300da2b7c5ae809f171e06dc0d18aa5143e042c42941b787e616ac5c6410b91aa36945b5409f80da008c00483cd07e6027a036cbe100da2b0c56f8af9043e008c5ae83bb02162e3c36681a3154a05de15784988217008c0368ac307ea00241e6809f81162e32036cadf15f2008c5ae800917c201b45c78b91181641dc055406d8776087c0278b2705ae00bc5c8404f879a009a012c09f22ba287a011c00916762e3401180250656423a012c025164e2e3459d8b5d00122b7c5c8804f162234bc3e68f4311ea2a945bb8163143e215c5b586150fa210642878b4d04622e02027cb911a5e0d8c1ee809d056e0e4449288b3154a234c92492b10d7a2ddc2f281d6804b008c5c68009012206ca011caf9227e2d7400480230b6e06d2011cb9115be09bc5b5401f8bda027c08d89248013021c0278009003e008c0d4802516be2a9c57d8b970bda251435e81a7158a302c04d885b11a606da012c1a9003e008c0129235142a01b45788b65153a2c245ac8179109a470c080cc0b0d5501b60128a15035248d4098801f004625140d3871501b21a5436184cd056a19f4802904b04ae103c81482f720ad00965b0801f0046069c35240238076251433d83cd0bea1f4c1f982c1044e0c3c05381ff004a069c14f903b19b1007e00f8ae116be251435e809d03522a9c31085ed03f9007e4a2803b0cf61bdc35b86b3079a1f4c00f9235142a04040d4813100da2b5c5788b65153a2c245ac82b1043e1c0c1f687cd02c60f040bc811d214a21347188409004501b691a8a15026202d435d806d159a2b9c5488acf15b61c0c08e8fa080db01b41588287043e2a7c5d0923e82032efc00fcb61035205da004c04f003e042c5708b3d16be2e5c3e683e305c648d458982bf154e18848fe85ed109a214c41b88d51166002457d821f055a046c2204009a38617b40b1923516260f8c3e685f5056e23341b0811b06c608745948101158a00245c1861116da12146cc88a70d7a143c4438b78820307ac1fb8183029e04e405d828f12260aa41ca8100857f2b845af81a5158a027415b82be85c7042c5c942bf8c6e2db2036c6c715e62a4c036822a85071fd4556410b82162ccc56986c7013a0a0c54c85ed0d26287a141c10b1666069455b8b43069e2cd2085c10b05061fd457386c70fea1aec55685ed143e0a4642988d50c090a0e0d282bb0fea111c57383e1013a3c145b9417795c618f45548b6f0d8e01b642985ed013e121426e9110803f01b402783d70bea007c5af8b3d15f62e4c91a832f24061dd458992210ec22de436d8177154e06945628b971816217c90c88e116d905de0bc80eb10a22ca4473814506ee1f142c085990986143c5c140a1834a2ac2036c227009e0f5c2fa82bf014e007c5af8b3d172e1f345c9923524061dd458992210ec22de435e8291154e06943308ac50c3205dc594837705c60a0c03680a082ef05945af85e516da121475c885b112a20f429181768523179404d8ed903fb214c46a81b79b322db200fc01f1666042e3fa8b6481c748d458440cfa34211947b1407d85f21b5a00fc04f019e0694223801f057e1b2c07186f8803f1ac40d284470af6007c35487150d96036436180c52095007e0d2844707ae24b421f85f50b4607f491a801f087211e200fc5f50b46069491a8631044e179427883d724421b6c0fe8683125a05ac35e82330fa619840f7843908fa01f4050801f20760b8c332848f0546056406e85d90202143c08587c503ca083c04a835d036e0d4420e8a0d10ca0a441d582bb16690d46029852706a110e60f782270cc21a6421c82a3207602822bdc3d70dda1ac2223cab70fea2b2a171c22707ee0b8a08bc6c30de62c02067c6b1009e17d40fe80cf07ae4884496857b04ae1a0c91a813104661c1422385a30e2a1b2c361843f022e0844103841d0d42163c84b909d2166283442191088d4345148c390b1105e46c208bc44708fa1a8420e871d0b1e427485981171e7d1c768d89165022e))))) (q (q (q (ReplayFast.packedGroup 6 0x287c42988d50016069c5648da51579002e50f885712aa21348e183c10bda058c35d83ef029e02ec71e8b7116161b349408a6d049a2d9c3b0821d0b3e0a94005920a811b2aac54f8da511a2470c03088f2809f007c0d48b6515ce030c0d48aad00d60b241e68a15007629dc51a876106c2142a016cb6115c60074011802d009e069c563404f83520fbc55483c1046100b600e802303521aec55683c10b9a214c46a80c303522ab42f689450d7a181200fc04f005a06a400f80ab02ee06f4046821f055e0ff40d388f309ca2b220bbc0ab034e2abc0bb8ab081570fbc05080ab15fe040654983c51c7a2bca055c61901562a443218ae48143251401d876b024a1b4c36f923506fe0b440fd81070d3e1d2c31c91fa805b00b4027cad715e2087c15781a9153a2d94027885b0201013e1e08099106e21fc6c2824b16c61af44a2402d805a06a405a804f014206f60d38aae8143013c1fe80a1011a05de4a286bd07fa087c47983c102ed02864798afd0782087c15784990d9a1a6a046c1a71561013e0c58619037a18640eb804f0fa60f344a2803b0d7a1b4c046822b109a470c050408d87de18640c586bb043e0b4400180c5055e381c7c1885b10be327c488808d106e222c18a8fa9143e0a147e58331152d013e30c818b037a186402781d795fa02ae703885b106e21fc50f80ab155506f65668ad909be15fa016c1a9003f00b400f40a195e6314c575401f95ce2c045568b9d07821b3400f402d928a2b9c5808aad0d7a0f0400fc21f02ed00760118009003e4744050802d16662d045a187cb0bd62cfc00e8ab70c3a069454c8b3502c6026c90384850c2a137c4268853114e255c46d88d50a1a366435e8091163606f437f8306837b0fa430a84cf02921fac21480b30f1e16642ba401d805a2ccc5a183ef003a0ec41ea8a991c7a2cd200ec02d16860fbc30c816516660b0c59f91d1168217ac3e58b35090a137c0638db710b6217c41e92190a1a135426886ff0852108459880f5003a06f202dc3f703d60ddc0a282e4805b47440eb805b005a07b43f883e3058647445b88ac909be121430a81a501222aac59685ed01363b64426885312ae236c46a8d990d7a0c1c1b486ff16a6052426787eb083202cc214878f03d22df2016c05b03da07f43f881ed0c320b0c8e88b71165a031c75c848509be217c90c84d509a21bfc214842116a63564059861b0b3220ac183819503de00b20fec05b03da18643f891d116e2031c75c885f2432135437f8caa83db47445ce8b730bd607b456581a507f62ab404d8ed910a6214446a88971b32024459786bd23a22e741618227060e22a435783690e162c64238859f03861f6c331853c83db137c24291d1173a0ee42f587cb058605941f08617018e3ae471e885b10be2ab441e921907aa143426a84d10dfe10a42108b5501ea10ac0dec0950166127430d8599037a15d2068c0d119d102860118009003e47440508b3303af075c5b140a18046002400f91d101422bb45a081ed166a2d0c47088dd106e481c47941ed966a121426f861706321c245a1412b8ec609b2050c0230012028400f40e389be2dc2069c1a5155902868e880a101c6034c05091d102561fc41598b7103fe18540648709070a058433b412ba3a21fc456440d38142474407191d10fe2302c42f921911c22dc2050cb0100b607b48e8812b05662b2c0d280a109b22ab43198b72814317ac16686d10e96028435e80d3155a1ad404d829083db2c041f082b3018a062c166871b01b241240fe90450a0218e48238463168e1ab430b8923057a384c13040a1859a1b4414586e30141016e02d8b9a836f137c54f412b95920acc0d28aab0ace2dc2071c7f115fd034e1be8d1706ca359a050c377028a1f142cf85a308e1016e8e88222803f008c00480a1003e2ccc56b82b716ca016c0958a9d016a026412487f103562d8c06980e282572d9409581b680b72d8400fc01f15a62d0c02d8b41166a369446888d92386215c0309207249d016e02d801f15a6027459a848509be04ac54c82490bda287c35e911c80b72cfc00fc01f00b607b4573405b803e0adc02d809d04921af406187f1155609545b840c3973a2ab45b98a1f2236369202dc01f013a016c3f880c280b72e745b98da511a2470c75c8674803f007c02d812b0d762a442f68ed910a6235412485d515b1016e15b801f00b604ac35d80b5246a06ac12486bd01a62a5458582558bda0e3c50f4249858e1d34005830681a70fec16383e30bea1b7c124812502d207bc6f68fd708420a8406987e9072e3f6c3db851c84931af41da876b1fb209547c982fd05f6321412442558ed648d42fa81310b3e1452095d235034a492409586df008e1c3416381ef065a108410a8251994a23e202dc01f246a016c21186b5159620dc4598091165e146c1c8405b856e48d40d2924902562b2c36f83e1008e0b1c0fe81ef065a2dcc10a80bb0c2e016a00fc01f04872e6c111c7f11731030e0d282551591007e571801f0bea2e6c1f182230d76108c5638aa90c7a0adc429892511aa0d8406186bd24420e541e9829502a6244a061c5ed1b322dba00fcae301662e6c1118423058e2b1c554863d056e213442b895702c618443e6801f162a23d45bd850f0fa22dba00fc3e3124a0d841fd87cd05d6007c14a821d03d61e4406142319c7a) (ReplayFast.packedGroup 6 0x1407fd1c90e4d02be25087e081470f1c2c9408385d600d431180b3000a06d41fd814d05b206bc05184ca806b00d430381ff004a188c05783c701fe074c1f581f7248a089c27c894f055606b41e8822b03be06e404181390f1e064442e9215108e092e5be87ef16fd08ae1f5824b0fde08ac573424b87d62b94115c0c50666087c959422781fe07dc1688623248a0dec1e38543020a02141ce8e2f044e3bf43f781fc844f0dec1e38623010a04141ce8e2f03a64914383813f0666470c48483eb0c0e089c2f087ef0c5a139c5b942278a862e745be808d108907de07f8623248a101a0f4cb290fe62cba0e9c623248a13aa07fcac70d7e1c9c47a91c90b4a150c731860706661b3c0fb40a58c96191c3d9409b88022cfa01ac109013600d405781ff004a14fc8e48b5b01fe2b0204dc10903fe009405780350136029407fc4bf15b9029601281ff015e00d404d853f16b6074c6268b83086a34aa04dc3c71802037429f8b9f056a04245ed828703d21c845f84035849602bc0ff80ff03fe009406c809b000a47240088623045600d42f18629014a089c2c4422b800a47240088623014a18ac2c4872d0702089e13585c30749026e06c8011000a472411580350bc217741138c4b01363502115c60d1c0e217c44580c5000a47241f585810e4e0dec11587ef08ee2b9c27e87c504aa0932115c00523922dc400291c90e4e16048e487c50f1e04ec5ce40358c1a381c8e1890910be222c06291c907d6059411582f50e221364396837b04ae1f2c3f78d0b189200d42cd821f055e0f0c668843320a5095e8e48c471a1209342cd87c504ab1bfc0df8742849b0abc93640ff8022093407f830d055e10d400d8b96849b00140e986be84970094125824d0fde2b2a126c00503a62b2204dc3ed0e12026a125c025158d08ae2798710844f17842ee8d2883ff2ba4012862315fa491437d40af8ba600960578025063507b690d85ce815f00940578ae9044600145788b010bbe13bc30581a30fde2bfc47a81ed15fa18b40ff890b106e08aa111d1c90df502be01280af15d905463ae82e8804b05440128b1482a300940a8816196321fcc5894151815e009458283f5061202bc0128b0502c228548e480051612068c5dd8b0f159e2a5458684ef0c0e4afc2c1815083c3084c0f08cc682c302bc0128b0503460584111838117661fbc5d84223984a1fbc6134161996e1fbc65a40ed962e1fbc58c40e58b3612ea04dc2af043e182406484e724da206c44685af11ae0bd2012c02501360fd41e381a3155a1fcc554808b154d026e057802515322d0c24a8f43167d009605780ed01ca009447a80050c12178c0b1838109ce088c11387cd02c240b43d78ad715ba2b6c35e809b090a409a0b0c70901922d845c28b7b090a23840b0850f243209ea113c3810c462d0c4508ae681cb0e0412587ef01ca101c39382271681092e1c080e5080e1c9c57381ff168503961e9868503a63b7407240ed815e03b4012822316de40b43d786bd04960924569424b8d7a0fd408282ab03d22b62111c8f5000a178c1b586bf0dba1ddc3d783f506f61af408282ab03d2093430587f316be2e0c57082230495093600285e316ca2e24573860703fa092e12b862d064a242c08a88371d1d0096002853f0c0e1c9c20380050bc6092c3e683ed0fde12545b183f5078e07fc1bd84ef01360414572914f05560f0410f84db106e009416a890b038a099c190877d1df9092e5b28b43173a0fd40ff810515ce0aac36681e881db2dcc3f9823107a617fc34287e11dba03b462c86bd04930abc0f4423196e61fbc5b8422783fe2b92111c5830fe62de20ffc3f50aed07f62c18b7e83db2bd42c18af6815f02bc32441e9843e09e20ebc7a10fc902be3fe83fd0dba1fdc0eb8b191e8640b40e987af16022b9c55680af16c9075e3fb8b9c839b0fac8dd41b7836e117423180ce837b3d8c77284571eb506de8a98f60832b1a5c02e417f82b61e1a096c00d0259030e1dd821f018505de36b9252829f0fb49484101872a06c207ac92d110e0e5c14f40e3827e4384674405b80b6017206fd26f24d9011e1ec860324ca011a061c709082d02ae2668af3018e2ac2053c3ef083d0146547813f152d013e3cb8b2a80470f141e18a90803f184430a8b68803b0efc1e28a9480171ac45c940098012008c00e800b003e0c3c027837f16c1013e0d3801f059e029c1e4804f17562b1a027c3c9175647441e482cf034e0fcc0d4830f009e0fbc5548051078a08c2028c09b23a20f2416781a707e606a4187804f07de18641138b7101c6031c71e80f5077a2d4c58b850104c62fd40ca81cc809f089c5b98b9d155a185c06383c502c238f437f83e712720144597401f834e007c5788abb16ca2d8427c8b1f16ae04ec3c7879716b616648fd401f834e0b3c8e8804f0352007c5588a8f15922af426683c50c2a05fa00fc61907de007c0808643153e06dc28b404f834e2b2c0d4804e811b2cb43cb8b86809f0b3c8e8801f155a062c903884d2386104a00fcb710c2e007a016d2ef1c0d007e5558aff1c0e216c41b84bd1d1e2c5c08a80de801700740118009035200b402780a100162b5c54e8b631b0a21348e18b5700c21aaa005c04f003e01ac0d4800b152206f456783ef077a38f456c400b803e06a4050804f00d60b241f983fd011a)) (q (ReplayFast.packedGroup 6 0xbe06d809d079a022c06e81a317560424017809f8bba01fc002927b044e027c221402f811602741e68bab02120abc06d81a306fe49244a0867b00fe1b6401787f315961b0c14f402f972e2b14605926f005d036e045809d079a2eac311865700fe036c06e80e50212092435e91d70fc21d84002826b0885042603f831a81cb01fc29040dd8116027450a807f04e1036e03f8aa70fe62ab204ec07f080d022e03f86be805f03141f683bb055e087c01782d505ae2ca414283f1028a302203fc07f01b6037404e822b0656022a04ec0dd01b6042413f92490d7a08ac958800501ca1fdc5b98b6503a20272072c005166a2ccc787809d813a0392084c0dd1cdd03962ef8bef05020bd206ec0db00fe07dc1bf80db01ca068c56391c9000a037403f81f706c20b241c4804f04f5039606d91c916c2177c2778005001e01fc0858aa9097a20dc485862d15c6398c2fd92870d7a340c5b740db846e036c03f83f305921c9c5d5837f06120f2c09380e50a7e003c0848bc90496160c316890b106e0b8c11640e581ca0012093c07f0e4e2eac1e580db04de1824118411b86ea253c1a6856e8213139c11840db846e036c03f83cb17561c9a06dc0db046e188c32b872681b708dc06d853f0e4e01fc00280ff8b2a0dfc3e387c51cd21de40df8169026d036e03f860701b608f45e1822d04aa13bc25e816301e2213442b88db0462057c68184850f9a1af42dd81370a8a081206dc22d00fe150c16485e305c620dc48582bf0e4e163433f408589fa0a8203fc07f021202143fb80db04ee1b9c13a8761249217ec556826b16fd021603f8109010a036c13b86e704ea1d8492485fb153209ac59b409f8b061c4203fc09f0fee01fc58040e386c6049a04fc07f010a2bb203fc08500fe022e56987f715cd01fe04f808b010a0abc10f80e30fee036c958827f2492189c0028b650d7a02cc0e884ef013a181c100807e81c7087c15783bb013e022c04280db256209fc9248ce7000a2ccc35e92cd1e1e13bc04e821a81b7021411b409f810a39ba045c22b010b027c042808b04a614d413b81090ec22a4c1358af48117021404f808b01c6036c50a8c89000a2c045788af501ba182c27785830c5a24240d191c31562029c0558d9481c7021404f808b01b628540028a93159a2c045788af515ee182c13c40db95fa021604f8623010a094c29a82770ec2195c1328108810b027c1e6802705a2022c17580850346492402386d301c6079c1bf80db042600fc1b281f5067207e2042c3cd004e0b4431180b5000a02141bf8aa916c2058c1de86bb097a213457187ad055e087c6d98fdb05e6013c59240e396c22b1c25f8ae2813f1bec04583fd0e360b4404f81a3071203fc1198011021208f4393815109d61c1c0ac84ef06fe031409f87110b02161c3e28e690cfe1e3c80d874b0caa086423980e301b2403c8058891202d03fe0d1823d09d612fc12a409f811612e41fa823d045a1c9c25e830910a6095441a82290461022e04f808b0445027e07f83cb23920b3c1a281a3073e1044144830903e1022e8e48255239203fc1e580270e4e022c1ed81a309d6027c3838165066609845ce409f855e1fbc8e4809f09d503fe8e4822d097247240e2853f021203fc37d91c905c6214c440811b23920b8c42683bd02c60fd41bf808b072a396412a8b9d05861c1a0e2d1c9045a088c07f86230cae4724171885311020b9408dc7cd07da09541bf82d1077a178c157821f01320924122811b0d7a071488a886f01b60bb687c933485cb178c8e482e3106e242c15f82d104aa0e0412486bd10de342a171c5e3257e0952161c21f0f960bca15fc60709e6161c31642bd84fe47240da42b185ee015a150c5a105be1f1214fc333018a0fac06f4295a372193a148c21f09b5055e032815685130b2c1c44287812a3c12071c2d707ce038a13dcbf7165507c61b082cf0022042406c815916562b1c055824d05ae04fc0b28de320162e641df81f115f909e62c184ef01e1049e1d9812684e32de43f98b7e84df08b433f823104961384144426b8b06116a0f9c35906b60e540f981b084cb150c731826484cf2ab422d8b7e84cb2aa422d8b7a84c314dc42d4257955a2a3c54b8a9300aa2a7a12acae70fde2b920afcb9d02be2b9a126cce916421f7c575423d8a4a2d92116caab0fde2ab2115c649167d04ae287812a844f48a456240358b72133a012c035004a2aca0fec3bd186102868e880a083ef0f3451a410ba392042a0a8c5fd001100d61758034822304440a841f187ca09c201cc039047907b61cb912283bf026461640c382c6030a0e9c1f103c907460fe8b8883730fbc1f38b2e83670f841f38b1a835f0f0469c914e8107188c04181b305d6028c01a40f183da099a041c08305d600d407881af1e86068c11b41af8c460b140da414d894612943a140f181060bac01a83fb020a03c47a1823681e3020c175803507f6041473740bfa19a03c405f400f8c16003a09ac1ef0431044e22a9192813707448654083810623d4393408385d600d404d8649167e0b240ea808305d600d404d814d009e150c3d687271cc6188c2d385a52346044c8bd82c90269044e1758035013606bc08981a3167e0adc11641af85d600d431180a30369053604d90410e4d013e0278b9a81370bac01a80a30135020e5c280830d7e) (q (ReplayFast.packedGroup 6 0x216c41b817b027e13fc3d6804f21fa4afc0778ae3059e439a0cac7c70f8a06543a541cb86f60b3c082839d03b200c415086390e9a1d2c0e5876f047e345a150c4f900d61bba14fc5a307150a6615586bd033635444a841958ea60652144d14304c244ca142d16d04c245da06ec46501b90a0623380dc84f7118c06e42798836037213bc4e301b909d627a80dc84e7118406e427188be0372137c58501b909ae22780dc84cb113406e42618896037212ec44901b9096621780dc84ab10b406e423188d20372114c68b046102c615780b081070fdc04141cb86f2072a101c5fb0405016602c822884a748d401841c781ca071a125cd370fe234d20c3d139019d04b600c812c801f061c007424988ba037211bc4d70b6a134a0bac79f0d19014e11b81750e6e014c2a4854721cd05d60ba90ff0a9e46ca11bc2370e6e4364029854b22dd08de87a91930a96467a116c35301b908960088b3c84071dc428a40cf819e120406e41db867a0cec89a4179885603720b9c1730bde0bb40bc81e100ce080c99e822482f30bb40bc82251f3e1f6c02182a71f4505e6309933c80fb0fec920822d00fa0c9c918411388fe044c06e407988f601e406e40bf817e03720a8c1db010d023e2ac85b30aad01be047806e81bb08dc06e8b0716aa092454d824b02f22d24004815104a62d3c8e484ff16a61c8c6c2809515aa1ba45a885bd06dd094e12987ed16a5094e50a8b5081bb094c12580dd04922a6c0048b490d0a232456a40dd84a62d4c5a88b5504922a6c1258723012a00245a488c915aa1fb45a78577059e1ba406e425384922a6c1258253022a473447a8b5284a705445a8877d04f9072e16581cb2119092e0a8884d2386069c55c8b5500c22d1a124c23703520542054c601054e3af40544237966208dc5aa42458dd2080211ec4ff04731ba43684237846e1fc45a94237846e1fd45a7423780ea2d42115c491001106f62df913c80eb01d40dac6e5001101d69248075001247243a184ff036904960b481c5023a079a03ac7d900ea0812050c37702b101d611c873d0dbe08dc03a91d1024a06f43b5823f014217d431d861d246a06ac0238214837b17d431d861d074d049611b85f500ea18ec30e812507b20f340d54125824a08e437282370bea01d431d861d23a248d432c80a1035606f499e85f6824b08e411b85f500ea18ec30e83a70ed608ac09242398bea25149248237081a01d603a8437001101d62d182370ee61dac3dd82390bea1cf4910807523a200248da84b1020e097487c9335042d08e611b876b0ee61eec8e8923505161d3408381e0846f1f6410284ff001108c612c815c84271f2c2a04205810e05840edc2bd0011074e4ad889b068101260248216837b0f64496827f0a5a074a0d6c37f03b606b2089c1bd040a044c1098f5c845b490492941db8796076a115c5010d3211e2114c68f2609049e3e687cb024d089e37582988447186c2cc8444843735241cd8d3c842708142298f6c840b06f4089846908a23d7a089c46d08d6044a0dec1bd1dca11bc22c918a83fb11d489c41758a8e1524881407980f21a4423084491ebd05be1bb817c82230d8c16b81fd0bd20bfc11c80e281d705e4075884d2386021c59e8b9707d22db40d38db7158900d63cb803481f7168c27d844481bf04442ec40bd81f646dc0ba409385a2021c16281a7156205bc06f82cb058a0aac04981a919520fbc05e8f05192505c64a286d9007619ec2cc84f723f5024e162809301be0aac0b881a9152505c64a286bd078202640b88c951e0a07fe218838d0e2505c604c83ef1e0a2bca049c0df05960b4416282ab1842305c38a84e90e0218540d38bd7012603641f7817120d2305427d8c1320e2119c07c4171869e30820b7c16f05960b1406f87ed184105be0d380df0fda0b1415581a9063e32545d784e923a9037e16282d115f502f65d68099183d02c61f580c501be39f2001c2c5017a0fcc16288c702de05ac0b88029073202c404a841100061af40b5816d035a25141b9820103fe1cc43958eac83ff07fc5ca420189fe1d320ffcb6d16522b14553864d18a507e604c8300800b001418841f7800a09ca0fac005158507c60028ade83d3001457c41e7800a2dda0e8c005167507160028b10838300145c041bf800a2c9a0dbc005172105a60028aa482c300145c7415f800a2e320a8c005169904de0028b6a824f00146aa410b87820c5a078c0f1176d04260e091de81e32f543f88bd2806b183c3f5895d12be485490c80350aa103b635c870e81cb1f543eb805c8013001400440dd872620fa067c1b708ce118406740db8b3a3032018c0050061027e3f88d3e813b0acc1ef8dd31cf9021e00280868117087c1d040838f4e3b2a03fd241064d0096555817916f9003e0078be480230aec15b8ae0801f03240628bfa800b020c00880050fee2c62002c011160a020c002801102c10016041809d01164724008807f142a2acc0028b09004a2c340078b0f09de0cac0d18583159e03c454a409d8106022c8e48011000a2c645848b0f07de13bc2ef8b15142a2c342c1871105b607fc09f82c914ee2c0a045c083002203b203fcb15002301fc00886dc805f0ddc2604011805e036c04e808b00fe037407285dd00221a140d18443001e49ec113809f0b060424316830f12120dd48e18ce903d1) (ReplayFast.packedGroup 6 0x2c04156821f018a08941cd859f1712104c04e80b106c210cc37f8e690f8a2cbc3a187a50205016e049801b005a089416381b7001213fc0c580210b3e1d2c3a68b8916e60a2c2c5870d0dc221c40bc805b165e056409f90f121e608c487a4093836e002427f802d16860f845bf8b9b004202cc0498b01058e1d2c3a6828b16e61c3437080c71d72016c8e18b2f1162073446683610241024e0168009036e006c5ce8b43056e2dfc5cd80210166179c27f83b502ca087c06280b1013a39f410986ff06c2216c59787430e9621fc4a686bd0532091c3ee80971ff9020e01682248037062c0db807d172e006c5cd407d80ea2e6a016c00916e601f45738083159600b45ce91c901262e5a016cb730196020c5658617160201f457381b703522ab42f7802d257d032e03e8ae716e6032c5cb808301262b2a065c1b703522ab403e8ae716e6002416481a723922b2c5ce86170bde4afc063884d2386064c0c781b90272176a03ec1b70a12032c06f9205012a06dc0d48aad00121a145ce8b730c2e031c391884d2386064c03e81b881970b2c0418acb01be00240db82010e2a2e5c5808b730196062c08b80d9056a412a06fc0090dd22e5c5b980831596024c57383c917362eac0418acb018e1c6c5808715022e0364053c2b50596412a049c1b703522ab41e084e9018e026415c85c71e0a10c45ce838d106606344a24083834e06da03ec2c11736014e1e4894e8077006c04180530c72002430e80fb07f6068409e81a50d0a00ec17680788077004c02985990166006c04186390012187407d83fb034204f42cf858104a61a1403a81c3044201f401d8275034a488c245807900ee0844103820d067e015c194802f0ec2024c05e8099014e3f0c7ef889f1fc502f63fa8a98814f0eec04c80bd05ee3f7a049c2671631014e00d8083007618741fd81a1001203ec0d2816d0bfe094c3e9863b00a6097c7ff831d0ad61f1409885d90416084424684a30096132a029c01b0c3a020c1fd81a1034a0024110825300a6221c4968775063a080c29e86d9072a05bc0bf4053801217fc00d861d0c76094c342801300ea070c041807d01f609d41fd81a1034a05b43e98053012a12ac25184890fc217644a18761076214340a98093209a1fd43788b1881272c1454c8b370dea09b406e80bc80fb4a0c569405380fa04c4153805304c23fca029c0531f2d01f60248099050500ee30e83fb0342002411080fb034a05b4342801300ea070c2ff8253007647bc07a813101261f841cb80eb00fa041c24586b90abe12d417680a704c209ac7a940a7a2d6427c6838f4e8127088403a803b23de03ec34285ff04a6067411f80eb03c2212c044c28504ca09ec8b540838012006c30e80fb034a1a1400980750386094c1698715022e020c2cf8775063a45e413e812d01ba098499e925f1e9d020e09890a500a71bd43fa82e31631012604c8a988037004c1d6801a807f2c140918b1a8037004c004803f2076329402980b304a6006c02480df0d0a01d40e1892d026606ac22385f703660a1a029c25304460c740d5813307b2492425585f680933294129837703d60fdc02381bb0212020c18e80890c820e542fb81aa808f0d541ad83950f4a06c201fc0090026024c029801b00120884329865103de00fc120816f04a6002434280130356011c4a0801b03de01d40e180490f461edc059821701be01dc30784e9088e06cc6f44049802606ac12980090d0a011c00d8053007e07bc03a81c30d4601243e28211014e13ec24b40df96e62cd45858abd00da2c82053c0cf09b21be422381b30c2e031c15e80f8809325042d187bb009100fe0f7865300260024110868504a61f4c149828d0d2e1a6405385a30b32001c0d5816b12820f6402387bb075e085c174803f00320202003c1ef0ca2194c147837702fa0434003815705b9029e009825300121f141bb8211022617fc3e981ab0c6205ac1ec9249075e128406f40538036002434280130bfe094c01d80a703de1a5c34c814101d647fc91081fb0f76014c111861b09560c4c0d540538166056402940eb87264cda053c0090026024e1d681b080770a8c0f781b1072648b200dc0090d0a004c03a81c305a61b2c38a80ab01b21b0c825401380121a141298075128a004c50a83cd034e0dfc0b88bab0e2a02ac06c801b03c21a7c3e286390076045c838873520d100ee03a825300121a1450a81a706fe05c41e68bab003629dc01d876101d62c4a00dc71503520aac04980a7172e2b84562801b16d9029e15580d901561b0c838873520d2002427d8131200a0b6c17180a70c722b7456d826f20dd0b8e5bf811d1559029e10f83bb0f9a029c3818e0b200a443c177905685b72b3c5598e6b16310b563d287c481d706a45948b7901d62a9a167c6d909110b0e1218502804f0f24013424389fa0022112c243167d070e112801105722b4a094c2c320c9048603a85a30842172c13183690e16328c7348121038604a2161d0590a92404215fc2bf20b6099483642bf84c209ec82e42bd81ba0a0483642a784f609947f242a18e46202c42686bd12ae3d2c015406f8be2144c8a6806f0bb107661158426839b185c137850f027e05e42568914829f087c0e6926f029d05ee09f8051165a2bac2498ad081df09dc498404f82b22aa400491c9173217bc1e28b2b19d2)))) (q (q (ReplayFast.packedGroup 6 0x64442d894d008e2a545508a97018e0ffc0e686bd06d1011e0c8885b106e474c6c28adb023a2b3a011c01107de002400991c9005614fc00f82d1034e13fc0d483c7020a072c035837b03aa0e74011817b049a095c8e9885b0bde045441b894d06461c8c3b080951a421f72016c00900264724015853f0036011c00882d1018e018442f92190059011e1bf8084805b002427f822d0dfe1d2a012c00923920b440d384ff035217cc5558b9900c2216c41b802d11be06f40128047162e0ef42624047801247240e5853b15ca04540854025801247245558b7d004a232458b81cb15c900b60d4859f0b46009401681d5162d006e0088009002600ac0d384ff03522da454f804715b200248e48b710bde0f1455e82d1257e213442b91c312aa060c00d8b6f00a70dd429440478012069c55e82d109fe1d2437f80d11642014c5b74013802200ac02380070fda2dbc0098b70808f00ac0d380070352015402d803b09d22b9400980470021016e119802b034e001c0d4806d09d2183c02d4055800e1fb4008402b80560b44043402b810e020c0df807103e204dc0e0802b03d2057c008805503ea0fd40d1810502d2030c0e2402b810606fc03e816100e207c40e081370c1e00241f9815f002204141f48797038a0b5c0d6816d034605a404c8bab06fe0e5c6c282a1109a20dc42b87610ec6255c0e989550f8e1efc0f3814905f6168405285f90dfe05cc3a5802b054a04d4250819f0daa071a041c07d02c201c409b808705a2023c0f4808302bd023e0f8821f055e03241c48087001205a404c85ef126206bc13b86bd10dd020e048856e80fb00248e4808680e3021c0e0813705a2021c1e48009036e057c4a7862f037e01c45d581e880e31c240648149239608b2036c1a90a7e004400981a709d2011a02dc01100da004c02d406d89d206a4023405b800e1fb45558ae515920ae404c83ef0ae1011e5638aa915c6031c15c81f8805f2aac5be8ae5159217a477a40078022021c003805b167a00243e683e3005e2ca4283868517262b840e18253034a2c4c55380e3022222cc5bc88370b3e1dd4909810a805f001c043861d00b6002428381a517262a9c07d8221008e2e0c03682cf005d01b61298b130ec21dd45bc826f08b5011e1bb83f902a61e9c0f94007810e001c0238b930b321e9c1bb87c4808f2db4562801100b62ca45c985070022016c59e83e100121a141298ae116260d8c1828060800f00445c18b6d172601c40bc8b83158a016c59e80090a0e0884342825315c22c4c0368b29008e1e3c3f4825b15f60fdc0f5800702023632023c05b0a0e2cf41298b1300da2ca41bb80090442185c1f0813b15f60fdc0f580470272060c42e8861242a25842ad808f0fd6143c2c086ff16f208bc3ba81450f8501c65c9805b010e168c2838253162600243428ae117062b1402d8b3d035604bc1ec8b2903620ddc16a405b8022021c0d48aa700b62b145b6803b00c22b8442d8099106e1c8c5ca80131725016e0d380868077002434291050022141c1e48bab00121a1400885070e2a0364055803b022e1fb40538afe807702ac06c871500121a14008850715f62b145b68c0b0e12217c882921900762e0c30d8599053e41bc13b8261046d00ee562805516520b2c029402d965a2b245b88b7d018e073200dcb21027e2af2008cb9b00b600ec05d81b700362b2c30e802d1686002403e8b9d00ea069407d8685155a0ddc0388ae7002224c42f48b7f0b3e075c44387750f821e94113407d80fa2c645cd81b700362b2c30e802d168600243fd8b970042237c28881a5171216045bf812b155901f65cd801b1596016c1fc803b036e00b45a180090be6094c1b88b9d1bee1fec5cb84ff032e44ac803819b0e86080425b829d01ad01c613b8b7280b7020c5cb805b00fa2e7202dc097155a020c5cb803b00362b2c02d8b73005a2d0c05d81b70c3a00243ec85ef01262c640388ae7044a0a7c15b80ee8127025c5568083172e00b45a18b2f036e006c565861d0012047c5cd851116fd020e00d8acb036e034c0168b430c3e00b45a183b705762cbc1ee8083080a146c1298b9a810700b45a1803b16e613a415d80bb001222d441a80f701321a14573405b965e00ec05d802d16862c040418093172e09d404b8aad013a2b9c016805b168502760b182b3013221ec07b85b110320b9a04bc01b159606940db409380362b2c0db80d300fa2e743e58b01165e00ec05d802d168606dc0048163047a2b9c6c291bd05cd020e0db801b15961874004808309da2e6a041cb97036e002427d802d16862c041598b73022e1c54274917505a61a14016863e8077020c01d8b96810706dc00d8acb0c3a00b45a1800900fa2e743e581a5155a058c04181a107f20fec5978b01047a2b9c6c291bd01260b9a041c1b70012020c010809702723ffc00481b700362b2c04184ff034a2ab403e8b9d0c3a237c2c0851116fe00845c4812b1632143c04b8b7304ee183c0bc855320b223b40648837160236140388ae6810701f4041409780fa06dc004801b159618742768082807700b45a181b70ff62e7401d8b9a812703245b9401b80362b9c0168b43036e00243428b9d0ff608f45cb405b80121a1430f401b805a2d0c00d8b9d00b61fec5cb405b80362e743e5802d16860ed40b2818b036e002427f809300b6) (ReplayFast.packedGroup 6 0x10c3dc808f00221fa44388f7480cb008c03e80df01a200d401c80430f72023c00887e910e2469a021c21100d2050a01cc0d100fa008c03c8043026e01943dd81330f72020412e852b233e1d3c01c806500fa008c03c80d1041e097489940818046034403e8079008604dc3dd81330f7204c43a7852b0072083c08c406581a2099401187bb00fa0344099866900f2084401a871b0f72037c138813122d21a1c353891b0e2e08248ab80450f9e021c82c81970141013e06581a0806b008c1bb80df00260044059800701a216040a28b35163605e413b870107d200d2021c02301a2038c1be814e804701f4068802300f204f406880df004601e44998217001208641c180490022013c09d925f225a10f4006808f06b6191c0ee833504a62c6c3f8808c8047004406f813b01a200240fe8023167218440718b370a1e010c04380650b024cd409080bd09062cd403a81791682154c476835f02c6059407b40238276037c04080230165020602180d1010e01940089335017a1fc403a8b70804703440bc82770086034404380650046004406f9335053602f420187f120b201d48b480c9058e2bfa021c0d101be038c008804300d2019c01180810e3601d409c87f1170e2dc404d8b7c8273020438d80d1008601a401180670276037c0718b3716722cd404dc17904ee462c8ab827904510206068804300d2008c031800d001204ec06f80e3004e051412982210d0a14b458281dd056204da021c0d1266a02f403a80d101be002492f8023024217242588011027204ec0718581267a020409b804302a20b6404d848703561dbc11a92ff11063a940d0415181660544030926300ae0bdc58287f1162d054637a87f1162e2df455582fb08b502f606880df24be008c008813b01c616042be8007004e0514129933d166e2c1409b81e505f6116c05e413f81a204f2043c13f010d053e296933c82931bd40a2c0110fea001a09fc27104ba43d209dc0df0025017616980f3012900a6245848d00ba10ec01440d781ea035c05f411584ee045209bc13f026d012609d82810091008e011825d04e246020a1d0030e9500b600480c30cdd009e009866e804b009403e80270059050604b8008827f09c412e90aa822b092c677409f813e0452099c13304e209748ce4137826e42b209dcf4504e23d1a023c0471eed04ce8d48265231d04c68c88265235503760998130812b02548bb80dd1ea904de13290a6824f03d40698538824b049c092412f825e42ba099c26504c24612098d18104f645fa096c671025904ae2e080be824f049c124812a825f098413d90aa825b1cac114412b84c2462a093c27b024b04948c482652341049612e8271232500ae14f802a82474844015406f80de00aa010c02100550486911802a823f47fc015411d871600aa08dc2450055045610d802a82230dbc015410d863a00aa085c223005504260b8802a820f1114015410586d200aa081c40b0055040620a802a802b005401540ff8bee00aa07dc8df005503e64a2802a81ef23cc01540f58c3600aa077c5910055038e2cf802a81bf166401540d78b2e00aa069c5f1005503462d1802a8197187401540c5834e00aa061c4ff0055030627d802a817f18ec01540b18c6a00aa053c631005502762fa802a812f17cc015409584f60a047a94093873600aa048c1670055023e0478f6b04e23de2047c28104e646aa043d0f104ca43ea03ec639005501b623e80be807700ec015406b835200aa02dc7a7028500c62478532805701ac0fa805b034600ac32b815e805700c403581f500b6068c0b481f1013201b410283c502c606fc0db83e90f96071416b807d0056079c092876307fe0bc44268851114a225c11d83028057021c03581f500da08140af81bf038a0b5c02d81a302d207c42f783c5005606dc1f487cb00120a4407f81e880fb01ac0fa805b034605a46be820480d704dc0c581b7011e05840af87f103a2021c03581ad03d200ac168811b037e002403e823903e101f638480c707de1f340b283c3055e01f2047c18b001212bc043408b83520542042c2e12679020e145819480d701ac0fb820500620b0c8e4812705a205940c58137038a06fc62983bf05ae216c41b8829043a057c042808303e1021637483c9068a09a47108168810714bc0d681e880fb087c0a781db011501c699a80c080db021c02d806b82be0b4408d801280c306940d1805b82a207440b087f10021007600e91af04ca465202ac117000d014e79c80dd20dd014601e8426809f013c13982711eb1013e7ab82812305012613990fa808f09c41408f68805b46941398f72804f09c41408f64804b00947b7827b1ee5009614080dd235d008e8c1826522f9007e121874a803b09ec13091988037012456940138022002400991c900560b440d384ff035214fc00d8a8f15922b1c1e285ef003a2abc6c2884d10ae255c4aa874b0dfe05240298ab4803b08f4004401b8012004c8e4802b0a7e006c00881a70352009400e8aa9009e018442d88371b0a009c571401d8056004c1688009048a00ac0d48023003a00b400883ef0012004c00f82d109fe01441f88375129e0e5402a835902720644023885b154225342f3852880ab066c1004051804600b400883ef0012004c8e4802b0a7e006c00f82d1034e06a402a8051027e01846f88ad080ab)) (q (ReplayFast.packedGroup 6 0x44402f80d3009e020c289801900b60b1402592f5026a03b200cc005003100be00280230ba200cc0724011800a008c035801300120134008811d01f6031401a8007007600ba027c02300261e9c3e2404b97560b140f6400581ea004c00240278572196a002c027000a032c004801f0355009e0058005814e03d404380050022032c003803b088e0fbc0e180230226051403b80bd1669001606580230356002407a8027000a0f643e2869d0361010e01185a8807f3ffc17c804e804b017c3a1401980560022002c3770032042c00980190072032c129810b000200141b080b30022051401f8ab68033000400280270002003606080088003008c0008125004600040368211004600041bf802d01110006000802500be0dfc006850500be008c89c805700b90036000837f06fa009402f80231ffe10f492f912d0ca6006400687bd014e0e1c0d5866f0eea197402540258046033c89c8001800200940218069266a0484004404380460004067402581ea0004011812a8003017c282809706ee03d4011802500c2000402181030d8205548a38356808700043db8014800300941bf805f00021edc4a0866e8003008c02f80f500020844012806100860df41bf87bd00b2012c2968641207a03540288011028a111c59a8701018e014a028c05f000d012e02f8505012e012c2558185244219ba025c05f0a0a025c962818903ca0e4c1cb878b0c8e47b419382a880030004011802500c20dfc07a805f0a0a025c449837706fa012c02881e500c6446489d814b0f7a093c3238e5a80c7017c2828097004a012c0008051031200a402c4051804602dc04a404b804a018402f8505012e0df40254001804a018402f8505012e0df41558001009714b4320818100e203540bb805880030aac012837f00be141404b802311264b141be80ad01e600a407f80b70946085400080a90ad21ef2014d2c507260e5c03f80ea804b03d402f85050046010c1be837f004a084402d9119227601a499e87bd0c8e1e2c34281c300460524850827b2145009602f837f03560ddc01284a900e615ac4838199207a494c3238029021a19ba014c37f01ea017c28280970046224c962804306fa01643c582a90fa60e5c05785d8804b008c02f850501ea0dfc0d5837d00521ef41a48579020614c402c8387001a40f402880d100be0df41bf820b009612ac0128007028a1c7c39586f52165016602f837f00460174028c05f0a0a0dfc02b402981ea017c282809700460dfc0d5889300861edc3d1849b24a601443c08019001a128401483fb0d02073c02e40518ad206ac1d18780805f1fb40178b70809b042400440418746109201ec0df04ba035a01bc11d00110076009809b003a00b602f81c300121a14016401d8136017c071807d00da004c059821101ba03dc99e8555009a019c031820d057e00741378009092209ec14482610cf201948ad8051066222ec38b805903c64d3c8cd401d80da4cf403385550422037401e8037003a05741329158806f0994879401d8e2e246c036821101ba155401e933d002e010401b82a70172007433380fd0d124b7207ec06d267a019c0969158806f21cc945921d00da4cf413291310cd600dc07e403d80da4cf40338289232643fc8b18679007a23ec439921d251603f60e482eb0a5a147c0ec40f7802602cc03e806d01c603dc09781072326096412a80fd0512043c4328717040e458c47d937b023243fa083c07d01ee04bc0718013016609bc083411986520cfa083c0fd051219e4087886d21a208ac02840fd841a01b207bc27b00fa01b407180f704ca03f4898904305ee21944359297020e43cc83a815b06520d9a083c71700da0574103915881fb01f4036820d01c503de13290a880fb01f404d40e3813601f4044409b8136002206bc0d701bd026e09280790136001c00980230d61026e071809b00c203a617680e7859a046a04dc013035609fc04d40e380be12c4372809b8026026c11240df9fc609c47f340d784ca3faa060c0c101ad036e06380da81af025c06b407b80be01ea068c1c30129030e01180fa817f419c1329058817b13a4841400f863e003c3f683a8814b03ec00440a196de00860108087800a008c02f808681370014011808d80be0492043c1870249020e062815880eb01d4139826b20b101d679a825d1e65017e061800880b703bc09340578d0a19ba021c653093e05d200fc27f04490016002802304860ddc3e2805b010d001601080230486001416f80230f8a008c12180cf1b7608441314005800a008c121847900861a6424b801e8087090c0118005092e1532010c0210011001603a802304861c6c3e28e690282035c05f853f1946029496a865501961b1434e808300f61d0c0ac80d9041a015c1668ba50922010c094808d0136001482e90330cda08a2002c05f0a9203a4002906c8137414c2a49050811b403c80b901301fa4022021c00f00860c7a043c7a51b75019613d90f4808f025c25940438fe2197a01cc023020d00d613a8006804701f401187bb0f72034406f80350e3600e44998043011e019404680a100920a040238087067a09c404d8f66814304fc01c409b8fd21d3c343879b11ca2484073408d81a2037c4388038808b1a1c35390850089021e1388f4c81031fa4008406581a2019413980d100fa008c06f80350072) (q (ReplayFast.packedGroup 5 0x1a140038015000602cc086801f166e00840008221000a1364129809d112606ac5828b351532006c01685e9052a02ec0648aed001e00442b9856d001900860038009002a000400c8221000602cc92486d909ee004200fc01f000d006600380030049001e010800b000e0024342808b018a03e435e8aa915c62dbc56382b9078202640ff8026801b008c048802f09ee122c00c400b801a002a002c00500710096006866e800f00340034021801a441200cc0050bb1005e000912d00210056002802a801b0034004400f800a0f3a006c015001e041400686e5002600ea00ac02105a20b1c0048225000a003c0808021086e410484c8046801b0034007c00f00be024c01a802116f5003e0098017003206d40078035003a017c2a180930049003e0028049001e06ac00b80150d32443488381a107f600a200bc2d1002e003c0d540258042017c04f8cf2802f00141688033112601240218037087a497c438803f0ca2005c0128393074600f43728031023d00f6168803a806f0074019c0a100c20b1c16882cd00be00f405a90f905da025c97e8093008240f4012814d006e00ca020c2c7006a008402f80750192326201ec05f012600f42a18061009204f40a392c5014200d402f871b04ee002402080451fd63f0c7f882971f55012600280a4808b0b1c022804780421b9421b9041004a4b2c38c404585a20b34010805f01e2027c0ef403d8a86018416882cd006a008402f8009011a12c407786e501e2027c0ef803c8083017c24586d5008d00d6004800f006a017c07484b10dca010489d869900f600ea020c05f001e00d407484b10dca028428f8085004200ec03d80c504a2010437e82770266036c05f404185a200841bc80a3078e104440780cc807700841124035806a09dc0504037804200243728114806b0014007851f00be033c03c80b10086157401985d7006a40f488686b9098e039c87c84b10e7a038201ac05f00f24b14067851f008615940248563011e00d404091a6806b017c38d8279050201147a6403380f2033c0198ef31de21582019c0330ac20a046c040338502360a014c05f0a99007e01081448033017c3a6401580be1d2a008c0230f89003e002806b0012030c00f4003800a008c00180370001000e0028023009e004408880c500be000c06c800f0e2a002408e814b000e02ac08b8052801f001401180370026001400880150ef2044402f85050006031406c8a1501a6144c08184f70e2a003c24580551c19005600880150025000e062804f003240ec4838ca5000a000c0088023058a0104037801280330064019801100460b145d580290246004a019c0050022) (ReplayFast.packedGroup 0 0x2150c009800b001200042a18015002e0072000c0190012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35181 : (runProg 6 (evenMask 217) (s35181,get4 s35181 0) p35181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h8 h12 h34 h60 h64 h72 h76 h80 h84 h98 h103 h116 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R Z3289 u60 60) 64),Z7041,(R u1 Z3 1)⟩,⟨(R u84 Z1017 84),(R Z4360 u60 60),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u64 Z1621 64),Z5299,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u109 Z2364 109),Z6144,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3531,Z7181,(R (R Z189 u72 72) u76 76)⟩,⟨Z1166,(R Z4720 u127 127),Z1166,Z1166⟩,⟨(R (R Z1870 u98 98) u116 116),Z5544,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R (R Z2574 u98 98) u116 116),Z6406,(R (R Z2574 u98 98) u116 116),(R (R Z2574 u98 98) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3738,Z7381,(R u1 Z414 1)⟩,⟨Z1330,(R (R (R Z4978 u12 12) u76 76) u127 127),Z1330,Z1330⟩,⟨Z2073,(R (R Z5751 u60 60) u127 127),Z2073,Z2073⟩,⟨Z2795,Z6634,Z2795,Z2795⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4088 u12 12) u76 76),(R Z7699 u116 116),(R u80 Z709 80)⟩,⟨(R Z1462 u76 76),(R (R Z5042 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2242,Z5998,Z2242,Z2242⟩,⟨Z2991,Z6888,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3355,Z7087,(R u65 Z29 65)⟩,⟨(R u29 Z1050 29),(R Z4418 u127 127),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z5430 u127 127),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6186,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z281,Z3582,Z7231,Z281⟩,⟨Z1196,(R (R Z4914 u12 12) u76 76),Z1196,Z1196⟩,⟨Z1953,(R Z5578 u60 60),Z1953,Z1953⟩,⟨(R u113 Z2617 113),Z6458,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3797,Z7509,(R Z481 u12 12)⟩,⟨Z1355,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1355,Z1355⟩,⟨(R u34 Z2138 34),Z5807,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2843,Z6719,Z2843,Z2843⟩⟩,⟨⟨Z776,(R (R (R Z4118 u12 12) u76 76) u127 127),(R Z7797 u116 116),Z776⟩,⟨(R u93 Z1491 93),Z5068,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2282,Z6035,Z2282,Z2282⟩,⟨Z3029,Z6913,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3413,Z7107,(R u65 Z63 65)⟩,⟨Z1111,(R Z4550 u127 127),Z1111,Z1111⟩,⟨(R Z1814 u103 103),(R Z5472 u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2495 49),Z6250,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u8 Z304 8),Z3639,(R Z7314 u116 116),(R u8 Z304 8)⟩,⟨Z1229,(R (R Z4931 u12 12) u76 76),Z1229,Z1229⟩,⟨Z1984,(R Z5660 u60 60),Z1984,Z1984⟩,⟨Z2743,Z6500,Z2743,Z2743⟩⟩,⟨⟨(R Z533 u12 12),Z3856,Z7544,(R Z533 u12 12)⟩,⟨Z1382,(R (R Z5010 u12 12) u76 76),Z1382,Z1382⟩,⟨(R Z2188 u98 98),(R Z5852 u127 127),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2882,Z6766,Z2882,Z2882⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4176,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),(R Z5162 u60 60),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z6070,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3101 u128 128),Z6962,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,Z7141,(R u1 Z104 1)⟩,⟨Z1140,(R Z4620 u127 127),Z1140,Z1140⟩,⟨(R u34 Z1831 34),(R (R Z5507 u60 60) u127 127),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2519 113),Z6360,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3688,Z7338,(R u8 Z356 8)⟩,⟨(R u93 Z1287 93),(R (R Z4962 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2035,(R (R Z5706 u60 60) u127 127),Z2035,Z2035⟩,⟨Z2772,(R Z6578 u116 116),Z2772,Z2772⟩⟩,⟨⟨Z618,Z3885,Z7607,Z618⟩,⟨Z1413,(R (R (R Z5026 u12 12) u60 60) u76 76),Z1413,Z1413⟩,⟨Z2220,Z5956,Z2220,Z2220⟩,⟨Z2946,Z6856,Z2946,Z2946⟩⟩,⟨⟨Z953,(R Z4250 u127 127),Z953,Z953⟩,⟨(R u29 Z1556 29),Z5230,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2332 45),Z6106,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3206 u128 128),(R Z6986 u116 116),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3320,Z7055,(R u1 Z10 1)⟩,⟨(R u84 Z1023 84),Z4380,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u80 Z1640 80),(R Z5304 u60 60),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2384 45),Z6152,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3538,Z7202,(R u65 Z221 65)⟩,⟨Z1172,(R (R Z4728 u60 60) u127 127),Z1172,Z1172⟩,⟨(R Z1894 u33 33),Z5552,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u49 Z2578 49),Z6418,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3758,Z7492,(R u65 Z440 65)⟩,⟨Z1336,(R (R Z4982 u12 12) u76 76),Z1336,Z1336⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5766 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2807,(R Z6660 u116 116),Z2807,Z2807⟩⟩,⟨⟨Z722,(R (R Z4096 u12 12) u76 76),Z7769,Z722⟩,⟨(R u29 Z1472 29),(R (R (R Z5046 u12 12) u76 76) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2253,(R Z6006 u116 116),Z2253,Z2253⟩,⟨Z2996,Z6894,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3366,Z7091,(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),Z4516,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,(R Z5451 u60 60),Z1765,Z1765⟩,⟨(R u64 Z2449 64),Z6200,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z291,Z3594,Z7258,Z291⟩,⟨Z1200,(R (R (R Z4918 u12 12) u60 60) u76 76),Z1200,Z1200⟩,⟨Z1965,(R Z5586 u127 127),Z1965,Z1965⟩,⟨(R Z2651 u20 20),Z6466,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z503,Z3813,Z7515,Z503⟩,⟨Z1360,(R (R Z4998 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u34 Z2154 34),(R Z5821 u103 103),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2847,(R Z6725 u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u80 Z819 80),Z4130,(R Z7805 u116 116),(R u80 Z819 80)⟩,⟨(R u93 Z1496 93),Z5100,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2292 u76 76),Z6046,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R Z3046 u127 127),Z6920,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3427,(R Z7112 u116 116),(R u65 Z69 65)⟩,⟨Z1118,(R Z4560 u103 103),Z1118,Z1118⟩,⟨(R u34 Z1819 34),(R (R Z5487 u103 103) u127 127),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2507 113),Z6268,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3647,Z7323,(R u8 Z310 8)⟩,⟨Z1236,(R (R Z4935 u12 12) u76 76),Z1236,Z1236⟩,⟨Z1994,Z5676,Z1994,Z1994⟩,⟨Z2752,(R Z6512 u116 116),Z2752,Z2752⟩⟩,⟨⟨(R Z537 u12 12),Z3868,(R Z7552 u116 116),(R Z537 u12 12)⟩,⟨Z1391,(R (R Z5014 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2198,(R Z5860 u60 60),Z2198,Z2198⟩,⟨(R Z2890 u128 128),Z6798,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4186 u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1528 93),Z5176,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),(R Z6077 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,Z6966,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,Z7148,(R u65 Z118 65)⟩,⟨Z1145,(R (R Z4648 u103 103) u127 127),Z1145,Z1145⟩,⟨Z1835,Z5522,Z1835,Z1835⟩,⟨(R u49 Z2524 49),Z6370,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3715,Z7344,(R u8 Z363 8)⟩,⟨Z1304,(R (R Z4966 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u8 Z2040 8),Z5720,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2776,Z6586,Z2776,Z2776⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4052 u12 12) u76 76),Z7652,(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z5030 u12 12) u76 76) u103 103),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2229,Z5964,Z2229,Z2229⟩,⟨(R Z2972 u60 60),Z6860,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z960 u20 20),Z4326,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1566 29),(R Z5244 u60 60),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2336 45),Z6114,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3216 64),Z7004,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,Z7060,(R u65 Z21 65)⟩,⟨(R u84 Z1032 84),Z4401,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1654 u128 128),Z5420,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2394 45),Z6160,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3545,Z7207,(R u65 Z239 65)⟩,⟨Z1181,(R (R Z4906 u12 12) u76 76),Z1181,Z1181⟩,⟨Z1924,(R Z5562 u103 103),Z1924,Z1924⟩,⟨(R u49 Z2589 49),(R Z6428 u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3763,Z7496,(R u65 Z452 65)⟩,⟨Z1347,(R (R Z4986 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u45 Z2095 45),(R Z5790 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2835 u127 127),Z6676,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4104 u12 12) u76 76),Z7774,(R Z747 u16 16)⟩,⟨(R u29 Z1483 29),(R (R (R Z5050 u12 12) u76 76) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2269,Z6014,Z2269,Z2269⟩,⟨Z3012,Z6904,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3392,Z7096,(R u1 Z38 1)⟩,⟨Z1091,(R Z4524 u103 103),Z1091,Z1091⟩,⟨(R Z1786 u33 33),Z5459,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u80 Z2470 80),Z6218,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R Z295 u72 72),Z3614,Z7274,(R Z295 u72 72)⟩,⟨Z1205,(R (R Z4923 u12 12) u76 76),Z1205,Z1205⟩,⟨(R Z1973 u98 98),Z5621,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u49 Z2682 49),Z6474,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z508 u76 76),Z3837,Z7532,(R Z508 u76 76)⟩,⟨Z1368,(R (R Z5002 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2172,(R Z5833 u103 103),Z2172,Z2172⟩,⟨(R u64 Z2855 64),Z6736,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4138,(R Z7819 u116 116),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1500,Z5125,Z1500,Z1500⟩,⟨(R u45 Z2300 45),Z6054,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3050 u127 127),Z6947,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,Z7119,(R u1 Z90 1)⟩,⟨Z1124,(R Z4592 u103 103),Z1124,Z1124⟩,⟨Z1823,Z5499,Z1823,Z1823⟩,⟨(R u113 Z2511 113),Z6280,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z343,Z3671,Z7327,Z343⟩,⟨(R u84 Z1245 84),(R (R Z4954 u12 12) u76 76),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1999,(R (R Z5686 u103 103) u127 127),Z1999,Z1999⟩,⟨Z2757,Z6522,Z2757,Z2757⟩⟩,⟨⟨Z556,Z3877,Z7570,Z556⟩,⟨Z1401,(R (R (R Z5018 u12 12) u60 60) u76 76),Z1401,Z1401⟩,⟨Z2210,(R Z5866 u60 60),Z2210,Z2210⟩,⟨Z2916,Z6821,Z2916,Z2916⟩⟩,⟨⟨(R u84 Z923 84),Z4210,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1532 93),(R Z5186 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2323 109),Z6081,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6975,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R Z7159 u116 116),(R u65 Z128 65)⟩,⟨Z1149,Z4702,Z1149,Z1149⟩,⟨Z1849,(R Z5529 u60 60),Z1849,Z1849⟩,⟨(R u49 (R u34 Z2528 34) 49),(R Z6378 u116 116),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3725,Z7362,(R u8 Z372 8)⟩,⟨Z1315,(R (R Z4970 u12 12) u76 76),Z1315,Z1315⟩,⟨(R u8 Z2046 8),Z5732,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2780,(R Z6606 u116 116),Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4066 u12 12) u76 76),(R Z7661 u116 116),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1443,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1443,Z1443⟩,⟨Z2233,Z5978,Z2233,Z2233⟩,⟨Z2978,Z6865,Z2978,Z2978⟩⟩,⟨⟨(R u84 Z970 84),Z4336,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1580 93),Z5279,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2356 109),Z6122,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3268 64),Z7014,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,Z7082,(R u65 Z25 65)⟩,⟨(R (R u84 Z1040 84) u116 116),(R Z4410 u60 60),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u34 Z1723 34),Z5425,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u45 Z2398 45),Z6172,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3572,Z7213,(R u8 Z261 8)⟩,⟨Z1187,(R (R Z4910 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u34 Z1936 34),(R Z5569 u60 60),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u113 Z2613 113),Z6436,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z469,Z3774,Z7504,Z469⟩,⟨Z1351,(R (R (R Z4990 u12 12) u76 76) u127 127),Z1351,Z1351⟩,⟨(R u109 Z2121 109),(R Z5799 u60 60),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6713,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4110 u12 12) u60 60) u76 76),(R Z7782 u116 116),(R u80 Z756 80)⟩,⟨(R u93 Z1487 93),(R (R (R Z5054 u12 12) u60 60) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2274,Z6022,Z2274,Z2274⟩,⟨(R Z3020 u60 60),Z6909,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3399,(R Z7101 u116 116),(R u1 Z43 1)⟩,⟨Z1101,Z4540,Z1101,Z1101⟩,⟨Z1801,(R Z5465 u103 103),Z1801,Z1801⟩,⟨(R u80 Z2479 80),Z6242,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R Z299 u72 72),Z3620,Z7309,(R Z299 u72 72)⟩,⟨(R u8 Z1217 8),(R (R Z4927 u12 12) u76 76),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1978,(R Z5640 u60 60),Z1978,Z1978⟩,⟨(R u113 Z2719 113),Z6482,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z512,Z3848,(R Z7540 u116 116),Z512⟩,⟨Z1375,(R (R Z5006 u12 12) u76 76),Z1375,Z1375⟩,⟨(R Z2184 u98 98),(R Z5844 u60 60),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2859,Z6744,Z2859,Z2859⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4156,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),Z5150,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2306 45),Z6060,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3088,(R Z6953 u116 116),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,Z7137,(R u1 Z100 1)⟩,⟨Z1135,(R Z4610 u60 60),Z1135,Z1135⟩,⟨Z1827,(R Z5503 u60 60),Z1827,Z1827⟩,⟨(R u113 Z2515 113),Z6352,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3679,Z7334,(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1266 29),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2030,(R Z5701 u127 127),Z2030,Z2030⟩,⟨Z2768,Z6570,Z2768,Z2768⟩⟩,⟨⟨(R Z561 u76 76),Z3881,Z7598,(R Z561 u76 76)⟩,⟨Z1409,(R (R Z5022 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2214,Z5883,Z2214,Z2214⟩,⟨(R u113 Z2933 113),(R Z6833 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z927,(R Z4242 u60 60),Z927,Z927⟩,⟨(R u93 Z1536 93),Z5212,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2328 109),Z6088,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,Z6979,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3505,Z7175,(R u8 Z148 8)⟩,⟨Z1158,(R Z4712 u60 60),Z1158,Z1158⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z5534 u103 103),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6384,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3732,Z7366,(R (R u8 Z378 8) u16 16)⟩,⟨Z1322,(R (R Z4974 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2051,(R Z5740 u60 60),Z2051,Z2051⟩,⟨Z2784,Z6614,Z2784,Z2784⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4080 u12 12) u76 76),Z7669,(R Z694 u16 16)⟩,⟨(R u84 Z1450 84),(R (R Z5038 u12 12) u76 76),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2238,Z5986,Z2238,Z2238⟩,⟨Z2986,(R Z6872 u116 116),Z2986,Z2986⟩⟩,⟨⟨Z980,Z4352,Z980,Z980⟩,⟨(R u93 Z1591 93),(R Z5288 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2360 109),Z6136,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3278 64),(R Z7024 u116 116),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R Z7047 u116 116),(R u1 Z5 1)⟩,⟨(R u84 Z1018 84),Z4362,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u64 Z1624 64),(R Z5300 u60 60),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2365 109),(R Z6146 u116 116),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z194,Z3533,(R Z7182 u116 116),Z194⟩,⟨Z1167,(R Z4722 u60 60),Z1167,Z1167⟩,⟨Z1871,Z5545,Z1871,Z1871⟩,⟨Z2575,Z6408,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z415 1),Z3739,(R Z7386 u116 116),(R u1 Z415 1)⟩,⟨Z1332,(R (R Z4979 u12 12) u76 76),Z1332,Z1332⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5753 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2796,Z6648,Z2796,Z2796⟩⟩,⟨⟨(R u80 Z710 80),(R (R (R Z4090 u12 12) u76 76) u103 103),(R Z7706 u116 116),(R u80 Z710 80)⟩,⟨(R u29 Z1469 29),(R (R Z5043 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2243,Z6000,Z2243,Z2243⟩,⟨Z2993,Z6889,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,Z7088,(R u65 Z30 65)⟩,⟨(R u29 Z1051 29),(R Z4420 u127 127),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5434,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨Z2435,Z6188,Z2435,Z2435⟩⟩,⟨⟨Z282,Z3585,(R Z7232 u116 116),Z282⟩,⟨Z1197,(R (R Z4915 u12 12) u76 76),Z1197,Z1197⟩,⟨Z1954,Z5579,Z1954,Z1954⟩,⟨(R Z2626 u116 116),Z6460,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z491,Z3799,Z7510,Z491⟩,⟨Z1356,(R (R Z4995 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u34 Z2145 34),(R Z5810 u127 127),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2844,Z6722,Z2844,Z2844⟩⟩,⟨⟨(R u80 Z806 80),(R (R (R Z4120 u12 12) u76 76) u127 127),Z7801,(R u80 Z806 80)⟩,⟨(R u93 Z1492 93),Z5092,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2285,Z6036,Z2285,Z2285⟩,⟨Z3033,Z6914,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,Z7109,(R u65 Z64 65)⟩,⟨Z1114,(R Z4552 u127 127),Z1114,Z1114⟩,⟨Z1815,Z5475,Z1815,Z1815⟩,⟨(R u49 Z2496 49),Z6252,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z307 8),Z3641,Z7315,(R u8 Z307 8)⟩,⟨Z1231,(R (R Z4932 u12 12) u76 76),Z1231,Z1231⟩,⟨Z1987,Z5670,Z1987,Z1987⟩,⟨Z2748,Z6504,Z2748,Z2748⟩⟩,⟨⟨(R Z534 u12 12),Z3857,(R Z7546 u116 116),(R Z534 u12 12)⟩,⟨Z1383,(R (R (R Z5011 u12 12) u76 76) u127 127),Z1383,Z1383⟩,⟨Z2189,Z5853,Z2189,Z2189⟩,⟨(R (R Z2887 u116 116) u128 128),Z6770,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4178 u60 60),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),Z5163,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2316 109),Z6072,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3102 u116 116),Z6963,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,Z7143,(R u65 Z115 65)⟩,⟨Z1142,(R Z4636 u103 103),Z1142,Z1142⟩,⟨(R u34 Z1832 34),(R Z5508 u127 127),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2521 113),Z6366,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3689,Z7339,(R u8 Z357 8)⟩,⟨(R u93 Z1292 93),(R (R (R Z4963 u12 12) u60 60) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2037 8),(R Z5707 u127 127),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2773,(R Z6580 u116 116),Z2773,Z2773⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3886,(R Z7612 u116 116),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,(R (R Z5027 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2223,Z5958,Z2223,Z2223⟩,⟨Z2965,(R Z6857 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R Z957 u20 20),Z4314,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1557 29),Z5231,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2333 45),Z6107,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3207 u128 128),Z7001,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3324,Z7056,(R (R u1 Z18 1) u33 33)⟩,⟨(R u84 Z1026 84),Z4384,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u80 Z1644 80),(R Z5306 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2385 45),Z6153,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3540,Z7203,(R u65 Z226 65)⟩,⟨Z1173,(R Z4730 u127 127),Z1173,Z1173⟩,⟨(R u109 Z1905 109),Z5554,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),Z6420,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3759,Z7493,(R u65 Z441 65)⟩,⟨Z1342,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1342,Z1342⟩,⟨(R Z2082 u72 72),(R (R Z5767 u103 103) u127 127),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2817,(R Z6664 u116 116),Z2817,Z2817⟩⟩,⟨⟨Z724,(R (R Z4098 u12 12) u76 76),(R Z7770 u116 116),Z724⟩,⟨(R u29 Z1473 29),(R (R Z5047 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6008 u116 116),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2997,(R Z6895 u116 116),Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z35,Z3382,Z7092,Z35⟩,⟨(R u93 Z1077 93),Z4518,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1770,Z5454,Z1770,Z1770⟩,⟨(R u64 Z2452 64),(R Z6210 u116 116),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z292,Z3595,(R Z7259 u116 116),Z292⟩,⟨Z1201,(R (R Z4919 u12 12) u76 76),Z1201,Z1201⟩,⟨Z1966,Z5593,Z1966,Z1966⟩,⟨(R (R Z2652 u20 20) u60 60),Z6468,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z504,Z3816,(R Z7516 u116 116),Z504⟩,⟨Z1362,(R (R (R Z4999 u12 12) u60 60) u76 76),Z1362,Z1362⟩,⟨(R u34 Z2156 34),(R (R Z5825 u60 60) u103 103),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u64 Z2851 64),Z6726,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4132,(R Z7806 u116 116),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1497 93),Z5110,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2294 u76 76),Z6048,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3047 u127 127),Z6924,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3430,Z7114,(R Z87 u98 98)⟩,⟨Z1119,Z4576,Z1119,Z1119⟩,⟨(R u34 Z1820 34),Z5492,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2508 113),(R Z6272 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z320,Z3649,Z7324,Z320⟩,⟨(R u84 Z1238 84),(R (R (R Z4936 u12 12) u76 76) u127 127),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1995,(R Z5679 u127 127),Z1995,Z1995⟩,⟨Z2753,Z6514,Z2753,Z2753⟩⟩,⟨⟨Z550,Z3873,(R Z7553 u116 116),Z550⟩,⟨Z1394,(R (R Z5015 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2199,(R (R Z5861 u60 60) u127 127),Z2199,Z2199⟩,⟨(R (R Z2891 u116 116) u128 128),Z6809,(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4188 u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1529 93),(R Z5182 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),(R Z6078 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6971,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,Z7150,(R u65 Z125 65)⟩,⟨Z1146,Z4694,Z1146,Z1146⟩,⟨Z1836,Z5523,Z1836,Z1836⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6371,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3716,Z7345,(R u8 Z365 8)⟩,⟨Z1307,(R (R Z4967 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u8 Z2043 8),(R Z5726 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2777,Z6588,Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4054 u12 12) u76 76),Z7653,(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z5031 u12 12) u76 76) u103 103),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2230,Z5966,Z2230,Z2230⟩,⟨Z2973,Z6861,Z2973,Z2973⟩⟩,⟨⟨(R u84 Z967 84),Z4329,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1567 29),Z5253,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2337 45),Z6115,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3237,(R Z7010 u116 116),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R Z7062 u116 116),(R u65 Z22 65)⟩,⟨(R (R u84 Z1037 84) u116 116),Z4402,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5421,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2395 45),Z6162,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z244,Z3547,Z7208,Z244⟩,⟨Z1183,(R (R Z4907 u12 12) u76 76),Z1183,Z1183⟩,⟨(R u34 Z1925 34),(R Z5564 u103 103),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u49 Z2590 49),Z6430,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,Z3765,Z7497,Z455⟩,⟨Z1348,(R (R Z4987 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u109 Z2110 109),(R Z5791 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2836 u103 103),Z6678,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4106 u12 12) u76 76),(R Z7776 u116 116),(R Z748 u16 16)⟩,⟨(R u93 Z1484 93),(R (R (R Z5051 u12 12) u60 60) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2270,Z6016,Z2270,Z2270⟩,⟨Z3015,Z6905,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3393,Z7098,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1095,Z4534,Z1095,Z1095⟩,⟨(R Z1788 u33 33),Z5460,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2472,Z6224,Z2472,Z2472⟩⟩,⟨⟨(R Z296 u72 72),Z3615,(R Z7279 u116 116),(R Z296 u72 72)⟩,⟨(R u8 Z1209 8),(R (R Z4924 u12 12) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1974,(R Z5627 u103 103),Z1974,Z1974⟩,⟨(R u113 Z2708 113),Z6476,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3839,(R Z7533 u116 116),(R Z509 u76 76)⟩,⟨Z1369,(R (R Z5003 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2174,(R (R Z5834 u103 103) u127 127),Z2174,Z2174⟩,⟨Z2856,Z6739,Z2856,Z2856⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4146,(R Z7821 u116 116),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),(R Z5126 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),Z6055,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3051 u127 127),Z6950,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,Z7121,(R u1 Z91 1)⟩,⟨Z1131,Z4602,Z1131,Z1131⟩,⟨Z1824,(R Z5500 u60 60),Z1824,Z1824⟩,⟨(R u113 Z2512 113),Z6284,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3672,Z7328,(R Z347 u72 72)⟩,⟨(R Z1251 u72 72),(R (R Z4955 u12 12) u76 76),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2000,(R Z5695 u60 60),Z2000,Z2000⟩,⟨Z2762,Z6524,Z2762,Z2762⟩⟩,⟨⟨Z557,Z3878,Z7571,Z557⟩,⟨Z1406,(R (R Z5019 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2211,(R (R Z5867 u60 60) u127 127),Z2211,Z2211⟩,⟨(R u113 Z2921 113),Z6822,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z924 84),Z4216,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1533 93),(R Z5190 u60 60),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2324 109),Z6082,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6976 u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,Z7163,(R u65 Z129 65)⟩,⟨Z1152,Z4704,Z1152,Z1152⟩,⟨Z1851,Z5530,Z1851,Z1851⟩,⟨(R u49 Z2529 49),(R Z6379 u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3726,Z7363,(R (R u8 Z374 8) u16 16)⟩,⟨Z1316,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1316,Z1316⟩,⟨(R u8 Z2048 8),(R Z5735 u60 60),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2781,(R Z6608 u116 116),Z2781,Z2781⟩⟩,⟨⟨Z671,(R (R Z4070 u12 12) u76 76),Z7662,Z671⟩,⟨(R u84 Z1444 84),(R (R (R (R Z5035 u12 12) u76 76) u103 103) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2235,Z5980,Z2235,Z2235⟩,⟨Z2983,(R Z6869 u116 116),Z2983,Z2983⟩⟩,⟨⟨(R u84 Z971 84),(R Z4338 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1581 93),(R Z5282 u60 60),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2357 109),Z6124,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3272 64),(R Z7016 u116 116),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,Z7083,(R u65 Z26 65)⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z4412 u60 60),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u34 Z1726 34),Z5426,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u109 Z2409 109),Z6180,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3574,Z7215,(R u8 Z262 8)⟩,⟨Z1191,(R (R Z4911 u12 12) u76 76),Z1191,Z1191⟩,⟨(R u34 Z1937 34),(R Z5574 u60 60),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2614 113),Z6440,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z476,Z3793,Z7505,Z476⟩,⟨Z1352,(R (R Z4991 u12 12) u76 76),Z1352,Z1352⟩,⟨(R u109 Z2122 109),(R Z5801 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,Z6714,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4112 u12 12) u60 60) u76 76),(R Z7783 u116 116),(R u80 Z757 80)⟩,⟨(R u93 Z1488 93),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2276,Z6024,Z2276,Z2276⟩,⟨(R Z3021 u60 60),Z6910,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3401,Z7102,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1102,(R Z4542 u60 60),Z1102,Z1102⟩,⟨Z1811,Z5466,Z1811,Z1811⟩,⟨(R Z2482 u128 128),Z6244,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z300,Z3632,Z7311,Z300⟩,⟨(R u8 Z1221 8),(R (R Z4928 u12 12) u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1980,Z5643,Z1980,Z1980⟩,⟨Z2731,Z6484,Z2731,Z2731⟩⟩,⟨⟨Z524,Z3850,Z7541,Z524⟩,⟨Z1376,(R (R Z5007 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2185,(R Z5846 u127 127),Z2185,Z2185⟩,⟨Z2869,Z6755,Z2869,Z2869⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4160 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),Z5158,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2312 45),Z6066,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3094,Z6954,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,Z7138,(R u1 Z101 1)⟩,⟨Z1137,(R Z4612 u60 60),Z1137,Z1137⟩,⟨Z1828,Z5504,Z1828,Z1828⟩,⟨(R u113 Z2516 113),Z6354,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3680,Z7335,(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1267 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2032,(R Z5702 u60 60),Z2032,Z2032⟩,⟨Z2769,Z6572,Z2769,Z2769⟩⟩,⟨⟨(R Z562 u76 76),Z3882,(R Z7599 u116 116),(R Z562 u76 76)⟩,⟨Z1410,(R (R Z5023 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2215,Z5907,Z2215,Z2215⟩,⟨(R u113 Z2934 113),Z6848,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z929,(R Z4244 u60 60),Z929,Z929⟩,⟨Z1553,Z5216,Z1553,Z1553⟩,⟨Z2329,Z6092,Z2329,Z2329⟩,⟨(R u64 Z3169 64),Z6980,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3506,Z7176,(R (R Z165 u12 12) u20 20)⟩,⟨Z1160,Z4714,Z1160,Z1160⟩,⟨(R (R Z1867 u98 98) u116 116),Z5536,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u113 Z2553 113),Z6392,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3733,(R Z7371 u116 116),(R (R u8 Z379 8) u16 16)⟩,⟨Z1323,(R (R Z4975 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2067,(R Z5742 u127 127),Z2067,Z2067⟩,⟨Z2785,Z6616,Z2785,Z2785⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4082 u12 12) u76 76),Z7671,(R Z695 u16 16)⟩,⟨Z1452,(R (R (R Z5039 u12 12) u60 60) u76 76),Z1452,Z1452⟩,⟨Z2239,Z5988,Z2239,Z2239⟩,⟨Z2987,Z6884,Z2987,Z2987⟩⟩,⟨⟨Z981,Z4354,Z981,Z981⟩,⟨(R u93 Z1593 93),(R Z5290 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2361 109),Z6138,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3279 64),Z7028,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,Z7049,(R u1 Z6 1)⟩,⟨(R u84 Z1020 84),(R Z4366 u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1627 u16 16),(R Z5302 u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2381,(R Z6148 u116 116),Z2381,Z2381⟩⟩,⟨⟨(R u1 Z207 1),Z3534,Z7184,(R u1 Z207 1)⟩,⟨Z1169,(R Z4724 u60 60),Z1169,Z1169⟩,⟨(R u45 Z1873 45),Z5547,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2576 49),Z6414,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z429,Z3741,Z7489,Z429⟩,⟨Z1333,(R (R Z4980 u12 12) u76 76),Z1333,Z1333⟩,⟨(R (R Z2079 u72 72) u103 103),Z5754,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2797,(R Z6654 u116 116),Z2797,Z2797⟩⟩,⟨⟨(R u80 Z711 80),(R (R (R Z4092 u12 12) u76 76) u103 103),(R Z7712 u116 116),(R u80 Z711 80)⟩,⟨(R u29 Z1470 29),(R (R (R Z5044 u12 12) u60 60) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2244,Z6002,Z2244,Z2244⟩,⟨Z2994,Z6892,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,(R Z7089 u116 116),(R u65 Z31 65)⟩,⟨(R u29 Z1062 29),Z4450,(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5441,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2440,Z6190,Z2440,Z2440⟩⟩,⟨⟨Z283,Z3589,Z7234,Z283⟩,⟨Z1198,(R (R Z4916 u12 12) u76 76),Z1198,Z1198⟩,⟨Z1960,(R Z5580 u127 127),Z1960,Z1960⟩,⟨(R Z2649 u60 60),Z6462,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z492,Z3800,Z7513,Z492⟩,⟨Z1357,(R (R Z4996 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u34 Z2150 34),Z5812,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u64 Z2845 64),Z6723,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z807 80),Z4122,(R Z7803 u116 116),(R u80 Z807 80)⟩,⟨(R u93 Z1493 93),Z5093,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2290 u76 76),Z6038,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3034,Z6918,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3418,Z7110,(R u65 Z66 65)⟩,⟨Z1116,Z4556,Z1116,Z1116⟩,⟨(R Z1817 u103 103),(R Z5478 u60 60),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6260,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3642,Z7318,(R u8 Z308 8)⟩,⟨(R u84 Z1232 84),(R (R Z4933 u12 12) u76 76),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1989,(R Z5671 u127 127),Z1989,Z1989⟩,⟨Z2749,Z6506,Z2749,Z2749⟩⟩,⟨⟨(R Z535 u12 12),Z3861,Z7548,(R Z535 u12 12)⟩,⟨Z1386,(R (R Z5012 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2191,(R Z5856 u127 127),Z2191,Z2191⟩,⟨(R (R Z2888 u116 116) u128 128),Z6771,(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨Z883,Z4182,Z883,Z883⟩,⟨(R u29 Z1510 29),(R Z5170 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2317 109),Z6074,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3103 u116 116) u128 128),Z6964,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,Z7145,(R u65 Z116 65)⟩,⟨Z1143,(R (R Z4640 u60 60) u103 103),Z1143,Z1143⟩,⟨(R u34 Z1833 34),Z5516,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2522,Z6368,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z359 8),Z3691,Z7340,(R u8 Z359 8)⟩,⟨(R u93 Z1293 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2038,Z5711,Z2038,Z2038⟩,⟨Z2774,Z6582,Z2774,Z2774⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3889,Z7614,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R (R Z5028 u12 12) u76 76) u127 127),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2224,Z5960,Z2224,Z2224⟩,⟨(R Z2967 u60 60),Z6858,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z958 u20 20),Z4316,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1564 29),Z5233,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2334 45),Z6108,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3208 u128 128),Z7002,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,Z7057,(R u65 Z19 65)⟩,⟨(R u84 Z1027 84),Z4388,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u80 Z1646 80),(R Z5310 u60 60),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2386 45),Z6154,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3542,Z7204,(R u65 Z232 65)⟩,⟨Z1178,(R Z4732 u127 127),Z1178,Z1178⟩,⟨(R u109 Z1906 109),(R Z5558 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),Z6424,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3761,Z7494,(R u65 Z446 65)⟩,⟨Z1343,(R (R Z4984 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2083,Z5770,Z2083,Z2083⟩,⟨Z2820,(R Z6668 u116 116),Z2820,Z2820⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4101 u12 12) u76 76),Z7771,(R Z745 u16 16)⟩,⟨(R u29 Z1474 29),(R (R (R Z5048 u12 12) u60 60) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6010,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2998,Z6896,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3384,Z7093,(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),Z4520,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1773,Z5457,Z1773,Z1773⟩,⟨(R Z2457 u16 16),(R Z6212 u116 116),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z293,Z3596,(R Z7266 u116 116),Z293⟩,⟨Z1203,(R (R (R Z4920 u12 12) u76 76) u127 127),Z1203,Z1203⟩,⟨(R Z1971 u98 98),Z5618,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6470 u116 116),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R Z506 u76 76),Z3823,Z7520,(R Z506 u76 76)⟩,⟨Z1364,(R (R Z5000 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2159,(R (R Z5827 u103 103) u127 127),Z2159,Z2159⟩,⟨Z2852,Z6729,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4134,Z7808,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1498 93),Z5113,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2297 45),Z6050,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3048 u127 127),(R Z6926 u116 116),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3451,Z7115,Z88⟩,⟨Z1120,Z4584,Z1120,Z1120⟩,⟨(R u34 Z1821 34),(R Z5496 u60 60),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2509 113),Z6274,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z326,Z3651,Z7325,Z326⟩,⟨(R u84 Z1240 84),(R (R Z4952 u12 12) u76 76),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1996,(R Z5682 u103 103),Z1996,Z1996⟩,⟨Z2754,Z6516,Z2754,Z2754⟩⟩,⟨⟨Z551,Z3874,(R Z7554 u116 116),Z551⟩,⟨Z1395,(R (R Z5016 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2206,(R Z5863 u60 60),Z2206,Z2206⟩,⟨(R (R Z2892 u116 116) u128 128),Z6810,(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨(R u84 Z921 84),Z4194,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1530 93),(R Z5184 u60 60),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2321 109),(R Z6079 u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6973,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R Z7152 u116 116),(R u65 Z126 65)⟩,⟨Z1147,Z4696,Z1147,Z1147⟩,⟨Z1837,Z5527,Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z6372,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3718,Z7346,(R u8 Z366 8)⟩,⟨Z1309,(R (R Z4968 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2044,(R Z5727 u103 103),Z2044,Z2044⟩,⟨Z2778,Z6592,Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4062 u12 12) u76 76),(R Z7654 u116 116),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1440,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1440,Z1440⟩,⟨Z2231,Z5968,Z2231,Z2231⟩,⟨Z2975,(R Z6863 u116 116),Z2975,Z2975⟩⟩,⟨⟨(R u84 Z968 84),Z4332,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1568 29),(R Z5260 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2338 45),Z6118,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3266 64),Z7011,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,Z7063,(R u65 Z23 65)⟩,⟨(R (R u84 Z1038 84) u116 116),Z4404,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5422,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2396 45),Z6164,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z247,Z3564,(R Z7209 u116 116),Z247⟩,⟨Z1184,(R (R Z4908 u12 12) u76 76),Z1184,Z1184⟩,⟨(R u34 Z1931 34),(R (R Z5565 u103 103) u127 127),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u49 Z2591 49),Z6432,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z3767,Z7501,Z459⟩,⟨Z1349,(R (R (R Z4988 u12 12) u60 60) u76 76),Z1349,Z1349⟩,⟨(R u109 Z2115 109),(R (R Z5793 u60 60) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6680,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z750,(R (R Z4108 u12 12) u76 76),Z7777,Z750⟩,⟨(R u93 Z1485 93),(R (R Z5052 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2271,Z6018,Z2271,Z2271⟩,⟨Z3017,Z6906,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3395,Z7099,(R u1 Z41 1)⟩,⟨Z1096,Z4536,Z1096,Z1096⟩,⟨(R Z1789 u33 33),(R Z5461 u60 60),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u80 Z2474 80),Z6228,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R Z297 u72 72),Z3617,Z7307,(R Z297 u72 72)⟩,⟨(R u8 Z1211 8),(R (R Z4925 u12 12) u76 76),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1975 u98 98),(R Z5630 u103 103),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2713 113),Z6478,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z510,Z3843,Z7537,Z510⟩,⟨Z1370,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1370,Z1370⟩,⟨Z2178,(R (R Z5835 u60 60) u103 103),Z2178,Z2178⟩,⟨(R u64 Z2857 64),Z6740,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4148,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1502 29),Z5142,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2303 45),Z6056,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3081,Z6951,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,(R Z7122 u116 116),(R u1 Z92 1)⟩,⟨Z1133,Z4606,Z1133,Z1133⟩,⟨Z1825,Z5501,Z1825,Z1825⟩,⟨(R u113 Z2513 113),Z6288,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3675,Z7329,(R (R Z348 u72 72) u103 103)⟩,⟨Z1254,(R (R Z4956 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2001,Z5698,Z2001,Z2001⟩,⟨Z2763,Z6526,Z2763,Z2763⟩⟩,⟨⟨(R Z559 u76 76),Z3879,Z7579,(R Z559 u76 76)⟩,⟨Z1407,(R (R (R Z5020 u12 12) u76 76) u127 127),Z1407,Z1407⟩,⟨Z2212,(R Z5868 u127 127),Z2212,Z2212⟩,⟨(R u113 Z2927 113),(R Z6823 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z925 84),(R Z4224 u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1534 93),(R (R Z5191 u60 60) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2325 109),Z6084,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6977,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,Z7168,(R u65 Z130 65)⟩,⟨Z1154,(R Z4706 u127 127),Z1154,Z1154⟩,⟨Z1853,(R Z5531 u127 127),Z1853,Z1853⟩,⟨(R u49 (R u34 Z2530 34) 49),(R Z6380 u116 116),(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3729,(R Z7364 u116 116),(R (R u8 Z375 8) u16 16)⟩,⟨Z1319,(R (R Z4972 u12 12) u76 76),Z1319,Z1319⟩,⟨(R u8 Z2049 8),Z5738,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2782,Z6610,Z2782,Z2782⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4074 u12 12) u76 76),Z7663,(R Z692 u16 16)⟩,⟨Z1446,(R (R Z5036 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2236,Z5982,Z2236,Z2236⟩,⟨Z2984,(R Z6870 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u84 Z972 84),(R Z4340 u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1582 93),(R Z5286 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2358 109),Z6128,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3273 64),Z7017,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,Z7084,(R u65 Z27 65)⟩,⟨Z1042,Z4414,Z1042,Z1042⟩,⟨(R u34 Z1729 34),Z5427,(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u109 Z2412 109),Z6182,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3575,Z7223,(R u8 Z263 8)⟩,⟨Z1193,(R (R Z4912 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u34 Z1943 34),(R Z5576 u127 127),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2615 113),Z6444,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z478,Z3794,(R Z7506 u116 116),Z478⟩,⟨Z1353,(R (R Z4992 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2133,(R Z5804 u60 60),Z2133,Z2133⟩,⟨Z2841,Z6715,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4114 u12 12) u76 76),(R Z7784 u116 116),(R u80 Z758 80)⟩,⟨(R u93 Z1489 93),(R (R (R Z5056 u12 12) u76 76) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2279,Z6030,Z2279,Z2279⟩,⟨(R Z3023 u60 60),(R Z6911 u116 116),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3410,Z7103,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1107,(R Z4544 u60 60),Z1107,Z1107⟩,⟨(R Z1812 u103 103),(R Z5470 u60 60),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2490 49),Z6246,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3633,Z7312,(R u8 Z302 8)⟩,⟨(R Z1223 u20 20),(R (R (R Z4929 u12 12) u76 76) u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1982,(R Z5644 u60 60),Z1982,Z1982⟩,⟨Z2734,Z6486,Z2734,Z2734⟩⟩,⟨⟨Z528,Z3854,Z7542,Z528⟩,⟨Z1380,(R (R Z5008 u12 12) u76 76),Z1380,Z1380⟩,⟨(R Z2186 u98 98),(R Z5850 u60 60),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2870,Z6756,Z2870,Z2870⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4170,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),Z5159,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),Z6068,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3099 u116 116) u128 128),Z6957,(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3463,(R Z7139 u116 116),(R u1 Z102 1)⟩,⟨Z1138,Z4616,Z1138,Z1138⟩,⟨(R u34 Z1829 34),(R Z5505 u127 127),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2517 113),Z6356,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3682,Z7336,(R Z352 u103 103)⟩,⟨(R u93 Z1281 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2033,(R Z5704 u127 127),Z2033,Z2033⟩,⟨Z2770,Z6574,Z2770,Z2770⟩⟩,⟨⟨(R Z563 u76 76),Z3883,Z7601,(R Z563 u76 76)⟩,⟨Z1411,(R (R Z5024 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2217,Z5935,Z2217,Z2217⟩,⟨(R u113 Z2939 113),Z6849,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z934,Z4246,Z934,Z934⟩,⟨(R u29 Z1554 29),Z5224,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),Z6096,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3183,Z6983,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3527,Z7177,(R u84 Z177 84)⟩,⟨Z1161,Z4716,Z1161,Z1161⟩,⟨(R (R Z1868 u98 98) u116 116),Z5538,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u113 Z2555 113),Z6402,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z406,Z3735,Z7375,Z406⟩,⟨Z1327,(R (R (R Z4976 u12 12) u60 60) u76 76),Z1327,Z1327⟩,⟨Z2068,(R Z5744 u60 60),Z2068,Z2068⟩,⟨Z2786,(R Z6630 u116 116),Z2786,Z2786⟩⟩,⟨⟨Z696,(R (R Z4084 u12 12) u76 76),Z7697,Z696⟩,⟨(R u84 Z1454 84),(R (R Z5040 u12 12) u76 76),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2240,Z5994,Z2240,Z2240⟩,⟨Z2988,Z6885,Z2988,Z2988⟩⟩,⟨⟨Z988,Z4356,Z988,Z988⟩,⟨Z1606,(R (R Z5291 u103 103) u127 127),Z1606,Z1606⟩,⟨(R u109 Z2362 109),Z6140,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3280 64),Z7039,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3319,Z7054,(R u1 Z9 1)⟩,⟨(R u84 Z1021 84),Z4378,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u80 Z1638 80),Z5303,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2383 45),Z6150,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z218,Z3536,Z7186,Z218⟩,⟨Z1170,(R (R Z4726 u60 60) u127 127),Z1170,Z1170⟩,⟨(R u45 Z1885 45),(R Z5548 u60 60),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2577 49),Z6416,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3756,Z7490,(R u65 Z434 65)⟩,⟨Z1335,(R (R Z4981 u12 12) u76 76),Z1335,Z1335⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5764 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2803,(R Z6656 u116 116),Z2803,Z2803⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4094 u12 12) u76 76),Z7714,(R u80 Z712 80)⟩,⟨(R u29 Z1471 29),(R (R Z5045 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2247,Z6004,Z2247,Z2247⟩,⟨Z2995,Z6893,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3361,Z7090,(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),(R Z4458 u60 60),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5442 u127 127),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2446,Z6192,Z2446,Z2446⟩⟩,⟨⟨Z290,Z3591,Z7257,Z290⟩,⟨Z1199,(R (R Z4917 u12 12) u76 76),Z1199,Z1199⟩,⟨Z1964,(R (R Z5585 u60 60) u127 127),Z1964,Z1964⟩,⟨(R (R Z2650 u20 20) u60 60),Z6464,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z502,Z3811,Z7514,Z502⟩,⟨Z1359,(R (R Z4997 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u34 Z2151 34),(R (R Z5815 u60 60) u127 127),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2846,Z6724,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z813 80),Z4124,(R Z7804 u116 116),(R u80 Z813 80)⟩,⟨(R u93 Z1495 93),Z5096,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2291 u76 76),Z6040,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3035,Z6919,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3422,Z7111,(R u65 Z67 65)⟩,⟨Z1117,(R Z4558 u103 103),Z1117,Z1117⟩,⟨Z1818,(R Z5486 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2506 113),Z6264,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3644,Z7320,(R u8 Z309 8)⟩,⟨(R u84 Z1234 84),(R (R (R Z4934 u12 12) u60 60) u76 76),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1990,Z5675,Z1990,Z1990⟩,⟨Z2750,(R Z6510 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R Z536 u12 12),Z3866,Z7550,(R Z536 u12 12)⟩,⟨Z1388,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1388,Z1388⟩,⟨Z2197,(R Z5859 u127 127),Z2197,Z2197⟩,⟨(R Z2889 u116 116),(R Z6773 u116 116),(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨(R Z906 u20 20),Z4184,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1527 93),Z5173,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z6076,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3104 u116 116) u128 128),(R Z6965 u116 116),(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R Z7146 u116 116),(R u65 Z117 65)⟩,⟨Z1144,(R Z4644 u103 103),Z1144,Z1144⟩,⟨(R u34 Z1834 34),Z5521,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2523 49),Z6369,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3710,Z7341,(R u8 Z360 8)⟩,⟨(R u93 Z1299 93),(R (R (R Z4965 u12 12) u76 76) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2039 8),Z5718,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2775,Z6584,Z2775,Z2775⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4050 u12 12) u76 76),Z7638,(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z5029 u12 12) u76 76) u103 103),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2225,Z5962,Z2225,Z2225⟩,⟨(R Z2970 u60 60),Z6859,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z959 u20 20),Z4318,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1565 29),(R Z5234 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2335 45),Z6113,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,(R Z7003 u116 116),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,Z7059,(R u65 Z20 65)⟩,⟨(R u84 Z1029 84),(R Z4392 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u80 Z1649 80),(R (R Z5311 u60 60) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2393 45),Z6156,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3543,Z7206,(R u65 Z233 65)⟩,⟨Z1180,(R (R Z4904 u12 12) u76 76),Z1180,Z1180⟩,⟨(R Z1920 u103 103),(R Z5561 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2588 49),(R Z6426 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3762,(R Z7495 u116 116),(R u65 Z447 65)⟩,⟨Z1345,(R (R Z4985 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u45 Z2084 45),(R Z5776 u60 60),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6674,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4102 u12 12) u76 76),Z7773,(R Z746 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6012,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2999,Z6903,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3385,Z7095,(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),(R Z4522 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1774,Z5458,Z1774,Z1774⟩,⟨(R u80 Z2468 80),Z6214,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R Z294 u72 72),Z3613,(R Z7272 u116 116),(R Z294 u72 72)⟩,⟨(R u8 Z1204 8),(R (R Z4922 u12 12) u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1972 u98 98),Z5620,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6472 u116 116),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R Z507 u76 76),Z3830,Z7531,(R Z507 u76 76)⟩,⟨Z1367,(R (R (R Z5001 u12 12) u76 76) u127 127),Z1367,Z1367⟩,⟨Z2165,(R Z5828 u103 103),Z2165,Z2165⟩,⟨Z2853,Z6735,Z2853,Z2853⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4136,(R Z7818 u116 116),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5114 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2299 45),Z6052,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3049,Z6946,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,Z7116,(R u1 Z89 1)⟩,⟨Z1121,(R Z4588 u127 127),Z1121,Z1121⟩,⟨(R u34 Z1822 34),(R Z5498 u127 127),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2510 113),Z6276,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z340,Z3661,(R Z7326 u116 116),Z340⟩,⟨Z1242,(R (R Z4953 u12 12) u76 76),Z1242,Z1242⟩,⟨Z1998,(R Z5683 u103 103),Z1998,Z1998⟩,⟨Z2755,Z6520,Z2755,Z2755⟩⟩,⟨⟨Z555,Z3875,Z7569,Z555⟩,⟨Z1396,(R (R Z5017 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2209,(R Z5865 u127 127),Z2209,Z2209⟩,⟨(R u49 Z2895 49),Z6820,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z922 84),Z4196,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1531 93),Z5185,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),(R Z6080 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6974,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,Z7154,(R u65 Z127 65)⟩,⟨Z1148,(R Z4698 u60 60),Z1148,Z1148⟩,⟨Z1838,Z5528,Z1838,Z1838⟩,⟨(R u49 Z2527 49),(R Z6377 u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3719,(R Z7347 u116 116),(R u8 Z369 8)⟩,⟨Z1310,(R (R Z4969 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u8 Z2045 8),(R (R Z5729 u60 60) u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2779,Z6596,Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4065 u12 12) u76 76),Z7658,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1441 84),(R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2232,Z5974,Z2232,Z2232⟩,⟨Z2976,Z6864,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z969 84),Z4334,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1569 29),(R Z5269 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2339 45),Z6120,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3267 64),Z7012,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,Z7064,(R u65 Z24 65)⟩,⟨(R (R u84 Z1039 84) u116 116),Z4406,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5423 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2397 45),Z6170,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 Z259 8),Z3566,Z7211,(R u8 Z259 8)⟩,⟨Z1186,(R (R Z4909 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u34 Z1935 34),Z5567,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u113 Z2612 113),Z6434,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z465,Z3773,Z7503,Z465⟩,⟨Z1350,(R (R Z4989 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u109 Z2116 109),Z5797,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6704,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4109 u12 12) u60 60) u76 76),Z7778,(R u80 Z755 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z5053 u12 12) u76 76) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2273,Z6020,Z2273,Z2273⟩,⟨Z3018,Z6908,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3397,Z7100,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1099,Z4538,Z1099,Z1099⟩,⟨Z1799,Z5464,Z1799,Z1799⟩,⟨(R u80 Z2476 80),Z6238,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z298,Z3618,Z7308,Z298⟩,⟨(R u8 Z1215 8),(R (R Z4926 u12 12) u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1976 u98 98),(R (R Z5631 u103 103) u127 127),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2714 113),Z6480,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3847,Z7539,(R Z511 u76 76)⟩,⟨Z1374,(R (R Z5005 u12 12) u76 76),Z1374,Z1374⟩,⟨(R Z2183 u98 98),(R (R (R Z5836 u60 60) u103 103) u127 127),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u64 Z2858 64),Z6741,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4154,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),(R Z5145 u60 60),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2304 45),Z6058,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3082,Z6952,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3458,Z7124,(R u1 Z99 1)⟩,⟨Z1134,Z4608,Z1134,Z1134⟩,⟨Z1826,(R Z5502 u127 127),Z1826,Z1826⟩,⟨(R u113 Z2514 113),Z6350,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3677,Z7330,(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2002,Z5700,Z2002,Z2002⟩,⟨Z2764,Z6528,Z2764,Z2764⟩⟩,⟨⟨(R Z560 u76 76),Z3880,Z7597,(R Z560 u76 76)⟩,⟨Z1408,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1408,Z1408⟩,⟨Z2213,Z5874,Z2213,Z2213⟩,⟨(R u113 Z2928 113),Z6831,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z926,Z4236,Z926,Z926⟩,⟨(R u93 Z1535 93),Z5208,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2326 109),Z6086,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6978,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3503,Z7174,Z141⟩,⟨Z1155,(R Z4708 u127 127),Z1155,Z1155⟩,⟨Z1862,Z5532,Z1862,Z1862⟩,⟨(R u49 Z2531 49),Z6382,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3730,Z7365,(R (R u8 Z377 8) u16 16)⟩,⟨Z1321,(R (R Z4973 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u8 Z2050 8),Z5739,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2783,Z6612,Z2783,Z2783⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4078 u12 12) u76 76),(R Z7667 u116 116),(R Z693 u16 16)⟩,⟨(R u84 Z1448 84),(R (R Z5037 u12 12) u76 76),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2237,Z5984,Z2237,Z2237⟩,⟨Z2985,(R Z6871 u116 116),Z2985,Z2985⟩⟩,⟨⟨Z979,Z4350,Z979,Z979⟩,⟨(R u93 Z1590 93),(R Z5287 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z6134,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3274 64),(R Z7022 u116 116),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3352,Z7086,(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z4416,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5429,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u109 Z2421 109),Z6184,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z267,Z3581,Z7229,Z267⟩,⟨Z1195,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1195,Z1195⟩,⟨Z1948,Z5577,Z1948,Z1948⟩,⟨(R u113 Z2616 113),Z6452,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3795,Z7508,(R Z480 u12 12)⟩,⟨Z1354,(R (R Z4993 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2136,(R Z5806 u127 127),Z2136,Z2136⟩,⟨(R u64 Z2842 64),Z6718,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4116 u12 12) u76 76),(R Z7785 u116 116),(R u80 Z759 80)⟩,⟨(R u93 Z1490 93),Z5067,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2280,Z6034,Z2280,Z2280⟩,⟨Z3028,Z6912,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3412,Z7105,(R u65 Z62 65)⟩,⟨Z1108,Z4546,Z1108,Z1108⟩,⟨(R Z1813 u103 103),Z5471,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2492 49),Z6248,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3637,Z7313,(R u8 Z303 8)⟩,⟨(R u84 Z1228 84),(R (R Z4930 u12 12) u76 76),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1983,(R Z5646 u127 127),Z1983,Z1983⟩,⟨Z2742,Z6488,Z2742,Z2742⟩⟩,⟨⟨Z531,Z3855,Z7543,Z531⟩,⟨Z1381,(R (R (R Z5009 u12 12) u60 60) u76 76),Z1381,Z1381⟩,⟨(R Z2187 u98 98),(R (R Z5851 u60 60) u127 127),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2876,Z6760,Z2876,Z2876⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4174,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),Z5160,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),Z6069,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3100 u116 116) u128 128),Z6959,(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3464,Z7140,(R u1 Z103 1)⟩,⟨Z1139,(R Z4618 u127 127),Z1139,Z1139⟩,⟨(R u34 Z1830 34),(R Z5506 u60 60),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2518 113),Z6358,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3684,(R Z7337 u116 116),(R u8 Z354 8)⟩,⟨(R u93 Z1286 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2034 8),(R Z5705 u60 60),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2771,Z6576,Z2771,Z2771⟩⟩,⟨⟨Z564,Z3884,Z7603,Z564⟩,⟨Z1412,(R (R Z5025 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2219,Z5954,Z2219,Z2219⟩,⟨Z2942,(R Z6850 u116 116),Z2942,Z2942⟩⟩,⟨⟨Z936,Z4248,Z936,Z936⟩,⟨(R u29 Z1555 29),Z5229,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),Z6102,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3205 u128 128),Z6984,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3528,Z7180,(R u84 Z183 84)⟩,⟨Z1165,(R Z4718 u127 127),Z1165,Z1165⟩,⟨(R Z1869 u116 116),(R Z5543 u103 103),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2557 113),Z6404,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3737,(R Z7377 u116 116),(R u1 Z408 1)⟩,⟨Z1328,(R (R Z4977 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2070,Z5748,Z2070,Z2070⟩,⟨Z2787,(R Z6632 u116 116),Z2787,Z2787⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4086 u12 12) u76 76),Z7698,(R u80 Z708 80)⟩,⟨(R u84 Z1457 84),(R (R (R Z5041 u12 12) u76 76) u127 127),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2241,Z5996,Z2241,Z2241⟩,⟨Z2989,Z6887,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4358 u60 60),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u64 Z1615 64),(R Z5295 u60 60),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u109 Z2363 109),Z6142,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3284 64),Z7040,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35181 ok35181)
