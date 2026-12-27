import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s39649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 991351) (lf 7674674275065304383502) (lf 57349)) (node (lf 1351843) (lf 109962102112272) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 123155906297886) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 1130511268676403222) (lf 6241755165) (lf 6241755165))) (node (node (lf 13355901063) (lf 991329) (lf 792723704437309462) (lf 13355901063)) (node (lf 7181033515) (lf 13423108168) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874249) (lf 954858784151945262) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852630117) (lf 1130538759554515012) (lf 7852630117) (lf 7852630117))) (node (node (lf 81604190059559036492267526) (lf 3309863) (lf 7231952429390097743908) (lf 81604190059559036492267526)) (node (lf 11879702701) (lf 900805692213133328) (lf 11879702701) (lf 11879702701)) (node (lf 61028197556295) (lf 139652204838996) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315693613) (lf 891809492369981448) (lf 7315693613) (lf 7315693613))) (node (node (lf 12282159251) (lf 3293529) (lf 1098986073030033476) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 9297870667660967264284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 1098963530357309448) (lf 65426780905495) (lf 65426780905495)) (node (lf 112434676557187076642734132) (lf 8560117989505461846028) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 1597575) (lf 136905775456441) (lf 8707800029585975410702) (lf 1597575)) (node (lf 125906229502117) (lf 13087506460) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 9298122870339612098590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338079) (lf 882796796832153638) (lf 6510338079) (lf 6510338079))) (node (node (lf 13490004101) (lf 3547567) (lf 8781397859094644441110) (lf 13490004101)) (node (lf 97318390292621) (lf 15033172003) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044949476249731208) (lf 139650057355316) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9003074085041038983332) (lf 1130537662458789992) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1224988445433233416) (lf 3408183) (lf 9002947946860493013028) (lf 1224988445433233416)) (node (lf 31339638464533) (lf 1116988373152940048) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465169) (lf 963880277192065096) (lf 5436465169) (lf 5436465169)) (node (lf 1135037413930401964) (lf 8781532959386884407304) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1515671) (lf 3211625) (lf 7305793459875714990136) (lf 1515671)) (node (lf 499755) (lf 10469621788) (lf 499755) (lf 499755)) (node (lf 5839167561) (lf 936833944040112140) (lf 5839167561) (lf 5839167561)) (node (lf 9298276040563618513108) (lf 9076861010750892507148) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 4630683653) (lf 2056427) (lf 6125057704176870785044) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 89620801503262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687948871) (lf 117659287601196) (lf 56630687948871) (lf 56630687948871)) (node (lf 794705) (lf 138001864065092) (lf 794705) (lf 794705))) (node (node (lf 15944059559941) (lf 3358995) (lf 8560172038198548529174) (lf 15944059559941)) (node (lf 8707709974640019669132) (lf 109962102161480) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59929625468997) (lf 9150485880549023481910) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257831) (lf 7674476113383164837896) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 3195205) (lf 7674728331454972461094) (lf 1220629)) (node (lf 134702322458773) (lf 638992) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 9372062998708729348180) (lf 14430150867) (lf 14430150867)) (node (lf 139654017630382) (lf 6051171644292049518604) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 33537050976269) (lf 3309941) (lf 8707755023276515573828) (lf 33537050976269)) (node (lf 1564827) (lf 9150539909450900865052) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 96766552924174) (lf 761931) (lf 761931)) (node (lf 65427854778423) (lf 8707538820807587446798) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 2617319431) (lf 140204310388927) (lf 1044931880506163220) (lf 2617319431)) (node (lf 15637717129) (lf 11678277678) (lf 15637717129) (lf 15637717129)) (node (lf 57729259987013) (lf 819750794927980590) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 891813891691561016) (lf 1876131) (lf 1876131))) (node (node (lf 112711552966797) (lf 3359007) (lf 792724804888477732) (lf 112711552966797)) (node (lf 97318524477583) (lf 139651063988302) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960662733) (lf 116561923440716) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638241481) (lf 7231799291609604079624) (lf 15638241481) (lf 15638241481))) (node (node (lf 14295670933) (lf 3359055) (lf 9076734924254977064998) (lf 14295670933)) (node (lf 93694038668630720082395158) (lf 136347495546896) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319253) (lf 96767426232328) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 7231862344203410636812) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551816850382935736334) (lf 3539325) (lf 9003074066341757288518) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 8264925058224903012382) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 96767426330644) (lf 1826971) (lf 1826971)) (node (lf 135805995245751) (lf 7674593210272011567118) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 155655) (lf 8121147449) (lf 7305793436785970806798) (lf 155655)) (node (lf 1351717) (lf 112155286855696) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 7896107270340352737310) (lf 565315) (lf 565315)) (node (lf 16980386013) (lf 1130534358420930582) (lf 16980386013) (lf 16980386013))) (node (node (lf 40133315338247) (lf 3195139) (lf 7674584207470803320854) (lf 40133315338247)) (node (lf 11745452171) (lf 13691543628) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 1135002771931119662) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 1130533262130511942) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911371) (lf 3440941) (lf 7305793448880598712356) (lf 96217938911371)) (node (lf 3557187603) (lf 954849988058529808) (lf 3557187603) (lf 3557187603)) (node (lf 100948774286038799349235726) (lf 139652339056726) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 1071953477465128968) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14429708439) (lf 3440987) (lf 1062958375522631750) (lf 14429708439)) (node (lf 171531867463734) (lf 774704903049543708) (lf 171531867463734) (lf 171531867463734)) (node (lf 135804116164759) (lf 698136016963354636) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664576213) (lf 7305793435686459179020) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1335443) (lf 136905708437688) (lf 8707908115977032499214) (lf 1335443)) (node (lf 56628540203047) (lf 918841536836894748) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840344261) (lf 9372080983420424912926) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523604047) (lf 936839992360697894) (lf 8523604047) (lf 8523604047))) (node (node (lf 5033271307) (lf 3260681) (lf 891809493309505558) (lf 5033271307)) (node (lf 97318390243469) (lf 16644333688) (lf 97318390243469) (lf 97318390243469)) (node (lf 7181295691) (lf 9371900851529957670964) (lf 7181295691) (lf 7181295691)) (node (lf 7047274567) (lf 1099008061853302892) (lf 7047274567) (lf 7047274567))) (node (node (lf 1225023080250834952) (lf 3211577) (lf 828759099599945766) (lf 1225023080250834952)) (node (lf 64324987297813) (lf 900818886352863248) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436416017) (lf 9298276015816687157320) (lf 5436416017) (lf 5436416017)) (node (lf 7449927759) (lf 8560181037701221892104) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416360585) (lf 3195245) (lf 7674737348549831868472) (lf 12416360585)) (node (lf 1007679) (lf 136349911810076) (lf 1007679) (lf 1007679)) (node (lf 8120885321) (lf 1062934733606715404) (lf 8120885321) (lf 8120885321)) (node (lf 9298262528114529304756) (lf 7231790287708884205582) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11074084997) (lf 114852565098911132447113276) (lf 7305649324896429572116) (lf 11074084997)) (node (lf 15637733541) (lf 1116999920575774750) (lf 15637733541) (lf 15637733541)) (node (lf 98531217785703672605851654) (lf 139649520484396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843877) (lf 138002669371472) (lf 843877) (lf 843877))) (node (node (lf 42334217707533) (lf 3195157) (lf 9076680872263355498518) (lf 42334217707533)) (node (lf 61026049810471) (lf 963880284506996808) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827885064449117683724) (lf 9150593966940080570422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781959) (lf 6124958618387998687240) (lf 16577781959) (lf 16577781959))) (node (node (lf 46732801187861) (lf 3342661) (lf 9002893904764476096550) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 16643981328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 698134917183275016) (lf 14430134419) (lf 14430134419)) (node (lf 909417) (lf 8559928838321111941132) (lf 909417) (lf 909417))) (node (node (lf 10478164998020038606868) (lf 3277175) (lf 8560226106682844512324) (lf 10478164998020038606868)) (node (lf 2056371) (lf 9298122869240100470812) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 882790748645785614) (lf 680011) (lf 680011)) (node (lf 113039213253971785714155574) (lf 792723703900438542) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 4764852231) (lf 1148555359906676926) (lf 7231952420594004721684) (lf 4764852231)) (node (lf 15637880969) (lf 1008901980485607470) (lf 15637880969) (lf 15637880969)) (node (lf 44535120453641) (lf 9371765740242601426990) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 1130533261190987832) (lf 1892515) (lf 1892515))) (node (node (lf 918828892453707914) (lf 3490079) (lf 7674593222366639472676) (lf 918828892453707914)) (node (lf 96218744414351) (lf 1117009268907638868) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 138552156323916) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960235) (lf 6125057697579801018376) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957683957892) (lf 3539279) (lf 891813893100847160) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 1135023662652096528) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 1130504670667014152) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 9076536751577721241612) (lf 16309182643) (lf 16309182643))) (node (node (lf 86441664369572064459407374) (lf 3473791) (lf 9003056057440805912656) (lf 86441664369572064459407374)) (node (lf 16980091053) (lf 98966650126366) (lf 16980091053) (lf 16980091053)) (node (lf 2056395) (lf 1130512368053829652) (lf 2056395) (lf 2056395)) (node (lf 135805189939383) (lf 9076545759876487626766) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1106053) (lf 66528306077753) (lf 9076680867865308987406) (lf 1106053)) (node (lf 10773348923200854310916) (lf 116553870237712) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 9371864810638310735902) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 138000521789476) (lf 14832803997) (lf 14832803997))) (node (node (lf 9740205138888510980100) (lf 3293443) (lf 9076536757075279380502) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 1335374) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 109963242962996) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 1130538759688732742) (lf 15638241477) (lf 15638241477))) (node (node (lf 95667109314694) (lf 3408175) (lf 8560181053094384680996) (lf 95667109314694)) (node (lf 16308936883) (lf 11543085072) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 138555109113976) (lf 1712209) (lf 1712209)) (node (lf 130307900154029) (lf 7305739390291907379208) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615985488019) (lf 3318163) (lf 1044949474571255888) (lf 100615985488019)) (node (lf 1515703) (lf 7822203199355556839452) (lf 1515703) (lf 1515703)) (node (lf 135804116066455) (lf 738675560435449868) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028053) (lf 8560181039900245147660) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 872488965) (lf 2056315) (lf 9076870019049658892302) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1135014318951071772) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289221) (lf 98967589650476) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114603743) (lf 1130533259983028262) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624254603) (lf 3244301) (lf 1071953478404653078) (lf 13624254603)) (node (lf 130304007577741) (lf 16912769148) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772246155) (lf 12214452278) (lf 15772246155) (lf 15772246155)) (node (lf 7449927719) (lf 1108015258960576620) (lf 7449927719) (lf 7449927719))) (node (node (lf 82814444134824463330082835) (lf 3391803) (lf 1044931881714122790) (lf 82814444134824463330082835)) (node (lf 93091568025196665124454420) (lf 1135006070465789968) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027423944) (lf 9150548943038434689100) (lf 14027423944) (lf 14027423944)) (node (lf 61030076637231) (lf 9076689871766028861448) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 237595) (lf 3457393) (lf 8560226100085774745656) (lf 237595)) (node (lf 94905178124558540946620442) (lf 900805692616146972) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8120967241) (lf 1130538755796418572) (lf 8120967241) (lf 8120967241)) (node (lf 69827109511255) (lf 6051207674188580175886) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 13221601413) (lf 1139548161054703804) (lf 7231871355800711905300) (lf 13221601413)) (node (lf 12416508041) (lf 11544059948) (lf 12416508041) (lf 12416508041)) (node (lf 118210990497927) (lf 7822338316140471222316) (lf 118210990497927) (lf 118210990497927)) (node (lf 876647) (lf 138004548419692) (lf 876647) (lf 876647))) (node (node (lf 81000834017446539126980612) (lf 3277079) (lf 8781541974282720559126) (lf 81000834017446539126980612)) (node (lf 11142328850567594852390) (lf 112155421147203) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306155323595) (lf 13422411848) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908841) (lf 8559928836122088685576) (lf 1908841) (lf 1908841))) (node (node (lf 12147925139) (lf 3293511) (lf 8707755006783841157158) (lf 12147925139)) (node (lf 31339772796967) (lf 109956397858832) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704933397) (lf 698139315229851656) (lf 5704933397) (lf 5704933397)) (node (lf 7315726417) (lf 792716007184711692) (lf 7315726417) (lf 7315726417))) (node (node (lf 14832345237) (lf 3187075) (lf 9076861041537218084932) (lf 14832345237)) (node (lf 9224227824150015983770) (lf 94568603549726) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 936826796073680910) (lf 1827037) (lf 1827037)) (node (lf 140204444672231) (lf 7674584203072756809742) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 9597689991) (lf 1040509) (lf 9002893894868871446548) (lf 9597689991)) (node (lf 1044936279761125512) (lf 12214362166) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436416069) (lf 116559910174766) (lf 5436416069) (lf 5436416069)) (node (lf 1990851) (lf 891820488761327684) (lf 1990851) (lf 1990851))) (node (node (lf 17043571204107) (lf 3227941) (lf 882802294994272292) (lf 17043571204107)) (node (lf 131403384938639) (lf 1117010368419266646) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 15033172046) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 8707601867903835865096) (lf 16040943787) (lf 16040943787))) (node (node (lf 30238650327047) (lf 3359063) (lf 1071957878195994680) (lf 30238650327047)) (node (lf 135801968418967) (lf 6346391615862070296604) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 1130512367248523272) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867093) (lf 8781397853597086302220) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8191210140077751713934) (lf 3244417) (lf 9076861061328427384936) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 819741998834958366) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 1130534358286712852) (lf 6510321749) (lf 6510321749)) (node (lf 9150697582724241866934) (lf 936845489046421518) (lf 9150697582724241866934) (lf 9150697582724241866934))))) (node (node (node (node (lf 1597573) (lf 991289) (lf 8781541969884674048014) (lf 1597573)) (node (lf 15369347237) (lf 123158389325840) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 1116979577060179998) (lf 1613893) (lf 1613893)) (node (lf 9298167940976408625308) (lf 1062939682415673380) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 1122439) (lf 3416479) (lf 7305658333195195957270) (lf 1122439)) (node (lf 11068532865973856059428) (lf 14227767363) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044949476249747652) (lf 117659824472116) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906676901) (lf 1130537660848177232) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 3375413) (lf 9076689887159191650340) (lf 9346855575561)) (node (lf 1482805) (lf 819750793317302288) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 7896125307828606435400) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 7305793433487435923464) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237141) (lf 3309923) (lf 1107999869354557520) (lf 1237141)) (node (lf 16711622837) (lf 100066027552796) (lf 16711622837) (lf 16711622837)) (node (lf 1108003719927611542) (lf 96766419492876) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641074869) (lf 8707908114877520871436) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1409392645) (lf 1007723) (lf 7231799298206673846292) (lf 1409392645)) (node (lf 12282290311) (lf 10603749406) (lf 12282290311) (lf 12282290311)) (node (lf 8412670170696942895236) (lf 109962706092076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587295) (lf 101166882185272) (lf 17114587295) (lf 17114587295))) (node (node (lf 1155085) (lf 3408145) (lf 7305739397988488773654) (lf 1155085)) (node (lf 6936768500368374268044) (lf 17046683715) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 136351656640566) (lf 42336231399437) (lf 42336231399437)) (node (lf 108203214782563847118569510) (lf 792710509358055432) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 12013723795) (lf 3522875) (lf 7231952430489609371686) (lf 12013723795)) (node (lf 101716973625493) (lf 963870381587218448) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 1144030862041055310) (lf 1728595) (lf 1728595)) (node (lf 139654017663206) (lf 8781695088973470040072) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1302683) (lf 3424627) (lf 9076861034940148318264) (lf 1302683)) (node (lf 1548443) (lf 9371864809538799108124) (lf 1548443) (lf 1548443)) (node (lf 1549304248285167688) (lf 738668406630473742) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 69826975260727) (lf 7231799294908138962958) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 7231862348606289805445) (lf 2089087) (lf 828759098391986196) (lf 7231862348606289805445)) (node (lf 11879620745) (lf 918828892922937388) (lf 11879620745) (lf 11879620745)) (node (lf 8486466154191170060422) (lf 9298276000423524368428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 138005085290612) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835723) (lf 3440925) (lf 8781587010278994346006) (lf 112711552835723)) (node (lf 97318524510375) (lf 1144026468625399884) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886871693) (lf 136352864600136) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016103) (lf 8707529810309797806088) (lf 16712016103) (lf 16712016103))) (node (node (lf 12147990677) (lf 3391821) (lf 8560226090190170095654) (lf 12147990677)) (node (lf 31339772698647) (lf 1117002666804314128) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 738675560167014408) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 9002686724887965515788) (lf 1990771) (lf 1990771))) (node (node (lf 8117414155484147122316) (lf 3416479) (lf 9002947965552190685254) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 9371720695450234617886) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 1071941932995690510) (lf 1810587) (lf 1810587)) (node (lf 136905775440055) (lf 792724803412082702) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 10134610055) (lf 1040481) (lf 9002902902068126203924) (lf 10134610055)) (node (lf 3154485291) (lf 1116992771199623222) (lf 3154485291) (lf 3154485291)) (node (lf 4899512329) (lf 138550143057966) (lf 4899512329) (lf 4899512329)) (node (lf 7315726437) (lf 1062957274601717828) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603766799) (lf 3162407) (lf 1062946280089419812) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 1144052856904466556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806791) (lf 117661971955796) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389501035) (lf 7305658325498614562824) (lf 8389501035) (lf 8389501035))) (node (node (lf 10256777044239291965458) (lf 3178841) (lf 936856486444400708) (lf 10256777044239291965458)) (node (lf 9076653869361651925158) (lf 711654508266242076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839151175) (lf 1062934733338279944) (lf 5839151175) (lf 5839151175)) (node (lf 68727329169461) (lf 1098975075497836556) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1843357) (lf 1335312) (lf 1843357) (lf 1843357)) (node (lf 8523341871) (lf 112160789856286) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 96767426347030) (lf 6241820749) (lf 6241820749)) (node (lf 66528440393833) (lf 1098975075632054286) (lf 66528440393833) (lf 66528440393833)))))) (node (node (node (node (node (lf 155653) (lf 8121147449) (lf 8560117990604973473806) (lf 155653)) (node (lf 1368227) (lf 109955995164688) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 136350046027806) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 1130512368188047382) (lf 8389369885) (lf 8389369885))) (node (node (lf 13356032135) (lf 1729451534465302624) (lf 6789140491931134230550) (lf 13356032135)) (node (lf 11745468587) (lf 13422362691) (lf 11745468587) (lf 11745468587)) (node (lf 7047028745) (lf 963865983540903982) (lf 7047028745) (lf 7047028745)) (node (lf 7315693637) (lf 1044943975603830854) (lf 7315693637) (lf 7315693637))) (node (node (lf 81605370651179753903570950) (lf 3326247) (lf 7305739405685070168100) (lf 81605370651179753903570950)) (node (lf 11879694508) (lf 85767141687312) (lf 11879694508) (lf 11879694508)) (node (lf 43435743043599) (lf 123159664394326) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 936845488643768328) (lf 8389501005) (lf 8389501005))) (node (node (lf 14429642899) (lf 3342681) (lf 1107993272284790852) (lf 14429642899)) (node (lf 1515577) (lf 6715389547731715719196) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 1130537656016338952) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028083) (lf 8707691942095406694412) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1204363) (lf 136905641238713) (lf 8781587005880947834894) (lf 1204363)) (node (lf 8412526040113556504708) (lf 900809546141335580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 9150593953745941037086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376054863) (lf 1130511269750145062) (lf 6376054863) (lf 6376054863))) (node (node (lf 1646729) (lf 3383707) (lf 9002758787979561713686) (lf 1646729)) (node (lf 130304007577771) (lf 15033720928) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 7822338320538517733428) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1130538761970434152) (lf 1892455) (lf 1892455))) (node (node (lf 10035389073414974177288) (lf 3424567) (lf 9076734923155465437220) (lf 10035389073414974177288)) (node (lf 64325255864357) (lf 1135002771930857488) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 1008916274136858696) (lf 6510223437) (lf 6510223437)) (node (lf 9298226494919463764140) (lf 9002893888271801679880) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12416376969) (lf 3260777) (lf 8560172056890246201400) (lf 12416376969)) (node (lf 516147) (lf 116558702215196) (lf 516147) (lf 516147)) (node (lf 8120885333) (lf 936825696562053132) (lf 8120885333) (lf 8120885333)) (node (lf 9298276040563618513076) (lf 6051198666989325418510) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 4630814725) (lf 2072701) (lf 792723704303091732) (lf 4630814725)) (node (lf 11879637157) (lf 954849988058832926) (lf 11879637157) (lf 11879637157)) (node (lf 47834057990151) (lf 123156845821996) (lf 47834057990151) (lf 47834057990151)) (node (lf 15101321425) (lf 108863463579718) (lf 15101321425) (lf 15101321425))) (node (node (lf 24740152582149) (lf 3391763) (lf 8707745990788493377558) (lf 24740152582149)) (node (lf 8707709976289488437388) (lf 109964249645128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 963870381587415094) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 8559919828922833928200) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004465171) (lf 3227973) (lf 8560172046994641551398) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 14227767312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 9372063005305799114848) (lf 16309199059) (lf 16309199059)) (node (lf 1144045712696983726) (lf 792711609138135052) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51129237020685) (lf 3162487) (lf 8781541999571487998020) (lf 51129237020685)) (node (lf 2056383) (lf 9371900838335818137628) (lf 2056383) (lf 2056383)) (node (lf 1007709) (lf 96767426281486) (lf 1007709) (lf 1007709)) (node (lf 113039213253971786519593046) (lf 8781325797102559870990) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 4764803079) (lf 1148555360443678942) (lf 1071953478270435348) (lf 4764803079)) (node (lf 12416589961) (lf 11677491246) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 7896026214343152943150) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 1130512370469748792) (lf 1925351) (lf 1925351))) (node (node (lf 774704907278172292) (lf 3408159) (lf 6789149506826970382372) (lf 774704907278172292)) (node (lf 131403519221927) (lf 963886874261880899) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301325) (lf 117661435084876) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712016073) (lf 7305586267904576503816) (lf 16712016073) (lf 16712016073))) (node (node (lf 99516339626117) (lf 3408207) (lf 8707908129171172032550) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 138546787237904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 96766151057416) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 7305649320498383061004) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960965571011592206) (lf 3359103) (lf 9076861042636729712710) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 9150368773764572102686) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 96766956363796) (lf 1728715) (lf 1728715)) (node (lf 140204310323415) (lf 8560036925811680657422) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 286727) (lf 8121131113) (lf 7674728318260832927758) (lf 286727)) (node (lf 29140078338053) (lf 112163272884240) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 7822338308443889827870) (lf 581699) (lf 581699)) (node (lf 15101304989) (lf 1130537656955863062) (lf 15101304989) (lf 15101304989))) (node (node (lf 40133315338245) (lf 3219847) (lf 8560027923010472411158) (lf 40133315338245)) (node (lf 15772016811) (lf 13690830915) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 1144009971320078382) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 1130534361642156102) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938911367) (lf 3457325) (lf 7674728330355460833316) (lf 96217938911367)) (node (lf 3691405331) (lf 1116979577059786768) (lf 3691405331) (lf 3691405331)) (node (lf 100949364581849158054887438) (lf 136354475212896) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 110016824868412175078228012) (lf 1098975075229401096) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12282159239) (lf 3473755) (lf 1071965574777389126) (lf 12282159239)) (node (lf 171531867463732) (lf 9371720694350722990108) (lf 171531867463732) (lf 171531867463732)) (node (lf 135804653068487) (lf 698139315498287116) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664576181) (lf 7674728317161321299980) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1597587) (lf 1121531563521933496) (lf 8781695092272004923406) (lf 1597587)) (node (lf 10846928735012479320070) (lf 89620667285532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713432342661) (lf 95669054717996) (lf 112713432342661) (lf 112713432342661)) (node (lf 6375989279) (lf 1130517866820010022) (lf 6375989279) (lf 6375989279))) (node (node (lf 2885804043) (lf 3293449) (lf 936845489583292438) (lf 2885804043)) (node (lf 130304007577765) (lf 16643981379) (lf 130304007577765) (lf 130304007577765)) (node (lf 99740291179273090748661770) (lf 9372062981116543303732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274535) (lf 1130537662727225452) (lf 7047274535) (lf 7047274535))) (node (node (lf 1204243) (lf 3277113) (lf 882802295128490022) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 98961281417232) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223377) (lf 9372062992111659581512) (lf 6510223377) (lf 6510223377)) (node (lf 8523735119) (lf 8707754990291166740488) (lf 8523735119) (lf 8523735119))) (node (node (lf 1515657) (lf 3244397) (lf 8560181064089500958776) (lf 1515657)) (node (lf 417835) (lf 138548935098396) (lf 417835) (lf 417835)) (node (lf 6510256201) (lf 1130533258238197772) (lf 6510256201) (lf 6510256201)) (node (lf 9298276040562678857908) (lf 7305577264003856629774) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 13221568645) (lf 139104664527069) (lf 7674584206371291693076) (lf 13221568645)) (node (lf 12416589991) (lf 1135014319085289502) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821732469624815622) (lf 7527172396562072010796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942181) (lf 127555161251944) (lf 942181) (lf 942181))) (node (node (lf 42334217805837) (lf 3277077) (lf 7674737329858134196246) (lf 42334217805837)) (node (lf 34637770711055) (lf 1135017070347386952) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 9298276005921082507318) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 792711608869699592) (lf 16577781927) (lf 16577781927))) (node (node (lf 10182981046450943836164) (lf 3162439) (lf 9076680881059448520742) (lf 10182981046450943836164)) (node (lf 9002857884217955877012) (lf 16912449552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8929188018558074372242) (lf 1130480481410842632) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7449944145) (lf 9002650696090946486284) (lf 7449944145) (lf 7449944145))) (node (node (lf 10478164998020038606860) (lf 3309943) (lf 8707800059272789360708) (lf 10478164998020038606860)) (node (lf 1400987) (lf 9298275991627431346204) (lf 1400987) (lf 1400987)) (node (lf 1007699) (lf 1130511268139532302) (lf 1007699) (lf 1007699)) (node (lf 140204444672243) (lf 6789140487533087719438) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 2617434119) (lf 1148553160883421374) (lf 7305739396888977145876) (lf 2617434119)) (node (lf 828759099600830600) (lf 819754099167117364) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7047028807) (lf 109962840309806) (lf 7047028807) (lf 7047028807)) (node (lf 1990891) (lf 1130534360702631992) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980775231620) (lf 3522847) (lf 8560036937906308562980) (lf 7527046286980775231620)) (node (lf 131403384971431) (lf 1135023667417153620) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 139651667968076) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 792723703497785352) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 3391829) (lf 936849889374634040) (lf 1237015)) (node (lf 135802102669479) (lf 1117010363385823248) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 882790748243132424) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056519836713138) (lf 792724803277864972) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546511) (lf 3506559) (lf 9076861048134287851600) (lf 10671546511)) (node (lf 16980091037) (lf 8264952079822667284510) (lf 16980091037) (lf 16980091037)) (node (lf 1663131) (lf 1130517865612050452) (lf 1663131) (lf 1663131)) (node (lf 9372063017957968363734) (lf 828759097989333006) (lf 9372063017957968363734) (lf 9372063017957968363734))))) (node (node (node (node (lf 1138821) (lf 8121131065) (lf 7674737325460087685134) (lf 1138821)) (node (lf 10773348927598900822020) (lf 117653516083216) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630403) (lf 954849988058923038) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 882795697320525860) (lf 16980353229) (lf 16980353229))) (node (node (lf 1188989884648439812) (lf 3318163) (lf 792724803948953622) (lf 1188989884648439812)) (node (lf 59926403964941) (lf 639043) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455598217) (lf 112162266251316) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 1130531063778312272) (lf 15638241445) (lf 15638241445))) (node (node (lf 95668115988618) (lf 3457327) (lf 8707755005684329529380) (lf 95668115988618)) (node (lf 12282388627) (lf 900814488306286608) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412365) (lf 139654620758136) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590605) (lf 7674674271766769500168) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615985488007) (lf 3514795) (lf 1062963873080770640) (lf 100615985488007)) (node (lf 16711622839) (lf 8264925057125391384604) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951430) (lf 747682759690207244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028021) (lf 8707754992490189996044) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1409359877) (lf 1024123) (lf 6051207677487115059220) (lf 1409359877)) (node (lf 12282355879) (lf 1144021518205829148) (lf 12282355879) (lf 12282355879)) (node (lf 8412670172896167502018) (lf 7379508371979579588652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321375) (lf 1130534359494672422) (lf 15101321375) (lf 15101321375))) (node (node (lf 11476787339) (lf 3162383) (lf 1098975076168925206) (lf 11476787339)) (node (lf 103915460010125) (lf 16912449603) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053954476615417994) (lf 116560447045686) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798663) (lf 1130538762238869612) (lf 7986798663) (lf 7986798663))) (node (node (lf 10134659219) (lf 3440955) (lf 1062946280223637542) (lf 10134659219)) (node (lf 99517816152213) (lf 12214255632) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034097868) (lf 9371954907919625748556) (lf 15034097868) (lf 15034097868)) (node (lf 69826438094895) (lf 8560226073697495678984) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 253979) (lf 3482023) (lf 9002947957855609290808) (lf 253979)) (node (lf 1564861) (lf 7822320292945868685340) (lf 1564861) (lf 1564861)) (node (lf 12691900407449786155080) (lf 698139315632504846) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 69827109511223) (lf 6124994650483552600078) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 11074183301) (lf 1139548161054572732) (lf 7305658332095684329492) (lf 11074183301)) (node (lf 15637880999) (lf 11543273516) (lf 15637880999) (lf 15637880999)) (node (lf 1035945575462789314) (lf 1116987273641574444) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 942183) (lf 130853696135278) (lf 942183) (lf 942183))) (node (node (lf 81000834017453136196747268) (lf 3326231) (lf 9076689879462610255894) (lf 81000834017453136196747268)) (node (lf 11142328842320922066958) (lf 112163272900684) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912724082829) (lf 116561655005256) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121032777) (lf 8707502788712033533960) (lf 8121032777) (lf 8121032777))) (node (node (lf 14295408787) (lf 3342663) (lf 8781541983078813581350) (lf 14295408787)) (node (lf 34638441930791) (lf 954873077803057168) (lf 34638441930791) (lf 34638441930791)) (node (lf 7852433477) (lf 1130484879457419272) (lf 7852433477) (lf 7852433477)) (node (lf 893009) (lf 7231799293808627335180) (lf 893009) (lf 893009))) (node (node (lf 14832345229) (lf 3219847) (lf 8560226107782356140102) (lf 14832345229)) (node (lf 1548349) (lf 7822194193255813709854) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 1044920335231418382) (lf 1810643) (lf 1810643)) (node (lf 140204444672215) (lf 8560027918612425900046) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 10134560903) (lf 8523849825) (lf 7674737328758622568468) (lf 10134560903)) (node (lf 1044936280432230536) (lf 900827140072210486) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874309) (lf 117659421818926) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 1130512371275055172) (lf 1990819) (lf 1990819))) (node (node (lf 25839664226315) (lf 3260709) (lf 891809494249029668) (lf 25839664226315)) (node (lf 131404458745999) (lf 1117015865977405536) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132620) (lf 16643981390) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 792724803009429512) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832447049751) (lf 3408215) (lf 1098979475960266808) (lf 47832447049751)) (node (lf 135802505322663) (lf 6420178592157042720796) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 936833943771676680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867061) (lf 828759097855115276) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302685) (lf 85766403489808) (lf 9076897090125446414440) (lf 1302685)) (node (lf 4228309023) (lf 7896026205547059920926) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 1130538756333289492) (lf 6510321741) (lf 6510321741)) (node (lf 9372063017957162926262) (lf 1044931880103510030) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 1138823) (lf 8121032761) (lf 9002902898769591320590) (lf 1138823)) (node (lf 12148056197) (lf 783715955829489692) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 1134993975838097438) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 96768164585510) (lf 1826911) (lf 1826911))) (node (node (lf 13490004103) (lf 3449251) (lf 7674593214670058078230) (lf 13490004103)) (node (lf 11068532857727317475340) (lf 14362632278) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 936859236700815496) (lf 123157382692916) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443547845) (lf 1062977065811017832) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898509) (lf 3391797) (lf 8560226089090658467876) (lf 44531361898509)) (node (lf 31339638579237) (lf 11677319184) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523123217) (lf 9150503904843137646664) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135037413930598604) (lf 7674728314962298044424) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10134659209) (lf 3342691) (lf 1108013063494090856) (lf 10134659209)) (node (lf 16711622837) (lf 8264961085922410414108) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553853078) (lf 138000521592844) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664461525) (lf 8781695091172493295628) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483134469) (lf 2072827) (lf 7305586274501646270484) (lf 2483134469)) (node (lf 15503646887) (lf 13087522846) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172895966150788) (lf 112161729380396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843297) (lf 101166881923128) (lf 1843297) (lf 1843297))) (node (node (lf 15944059559947) (lf 3457297) (lf 7674674279463350894614) (lf 15944059559947)) (node (lf 8707709976289488486564) (lf 17047249022) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 138550679928886) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 6789032397843495747592) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161207443) (lf 3350935) (lf 7305739406784581795878) (lf 14161207443)) (node (lf 134702591025317) (lf 1116992771199516688) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 1008923970718318670) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 8781713103371979554824) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269907) (lf 3539315) (lf 9076897063737167347768) (lf 1269907)) (node (lf 2056381) (lf 1116978477548552220) (lf 2056381) (lf 2056381)) (node (lf 1549304248956272712) (lf 738668412469018638) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 65428660084791) (lf 7305586271203111387150) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1105927) (lf 8523800687) (lf 882802293920530452) (lf 1105927)) (node (lf 15637815461) (lf 918841537910636588) (lf 15637815461) (lf 15637815461)) (node (lf 1035945575395639430) (lf 98967723868206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925349) (lf 135251742646390) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049477) (lf 3473693) (lf 9076734915458884042774) (lf 95118293049477)) (node (lf 97318524510351) (lf 116553870327875) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301381) (lf 138551887888456) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257865) (lf 6051207670890045292552) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295474325) (lf 3457357) (lf 8707800042780114944038) (lf 14295474325)) (node (lf 65424767508519) (lf 112155421147152) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726246480931749908) (lf 747682759421771784) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986913395) (lf 6125057699778824273932) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302559) (lf 3441021) (lf 9076734941847163109446) (lf 1302559)) (node (lf 4094009373) (lf 95668115193886) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 1130534357884059662) (lf 1827027) (lf 1827027)) (node (lf 136905775308983) (lf 6789149494732342476814) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 11208351879) (lf 1024121) (lf 8707908119275567382548) (lf 11208351879)) (node (lf 3020251147) (lf 1116999922186387510) (lf 3020251147) (lf 3020251147)) (node (lf 57729259970569) (lf 139649654702126) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 1130533261996294212) (lf 7852597349) (lf 7852597349))) (node (node (lf 43432789811215) (lf 3211559) (lf 1071953479344177188) (lf 43432789811215)) (node (lf 8781505959783715651726) (lf 711654505045000208) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523106831) (lf 123159530176596) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792478797) (lf 8707610875103090622472) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10256777044238822162438) (lf 3211609) (lf 1044942877501489220) (lf 10256777044238822162438)) (node (lf 9076653869361651925142) (lf 7822131141761518780444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986667591) (lf 1130533257969762312) (lf 7986667591) (lf 7986667591)) (node (lf 112434676557187077582389332) (lf 1107982274752593932) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 15033680028) (lf 548880) (lf 15033680028) (lf 15033680028)) (node (lf 8523341855) (lf 10603839518) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 138000521674774) (lf 8389369941) (lf 8389369941)) (node (lf 8121147509) (lf 1107982274886811662) (lf 8121147509) (lf 8121147509)))))) (node (node (node (node (node (lf 548869) (lf 8121147497) (lf 9002839848374808018958) (lf 548869)) (node (lf 1400995) (lf 109964249595920) (lf 1400995) (lf 1400995)) (node (lf 17114325167) (lf 138549069316126) (lf 17114325167) (lf 17114325167)) (node (lf 15101305045) (lf 1130531059885998102) (lf 15101305045) (lf 15101305045))) (node (node (lf 7305658333200028598407) (lf 3162371) (lf 7231862349700968775702) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 13423370312) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 1008901980485697582) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693605) (lf 1130531063107223622) (lf 7315693605) (lf 7315693605))) (node (node (lf 81605370723237347941498886) (lf 3375405) (lf 7674674287159932289060) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 10603446288) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 136353804124246) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389500973) (lf 1044931879700856840) (lf 8389500973) (lf 8389500973))) (node (node (lf 10671546503) (lf 3359067) (lf 936857585956028486) (lf 10671546503)) (node (lf 66524279136309) (lf 94568469331996) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 1107970729612066824) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641320661) (lf 8781478918390379118604) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1335435) (lf 136905708437736) (lf 9002947934765865107470) (lf 1335435)) (node (lf 1368103) (lf 900827138327379996) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 9371954882630858309662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8523604055) (lf 891803996086911014) (lf 8523604055) (lf 8523604055))) (node (node (lf 1138699) (lf 3178761) (lf 828759098526203926) (lf 1138699)) (node (lf 95119232770189) (lf 15033172035) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 1116991671688085556) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 1071986464089030764) (lf 7449944167) (lf 7449944167))) (node (node (lf 1225023080250851340) (lf 3506487) (lf 9076843009546522525732) (lf 1225023080250851340)) (node (lf 64325255864341) (lf 1144009971319816208) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 7896161336625625464904) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135037413527748780) (lf 9076680864566774104072) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1220745) (lf 3309929) (lf 8707746009480191049784) (lf 1220745)) (node (lf 516139) (lf 117658213859356) (lf 516139) (lf 516139)) (node (lf 6510272585) (lf 1044920335097200652) (lf 6510272585) (lf 6510272585)) (node (lf 9298276040563618382004) (lf 6124985643284297842702) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 9463472261) (lf 8389566573) (lf 6789140490831622602772) (lf 9463472261)) (node (lf 12416508069) (lf 963857187447791646) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768226848834) (lf 136350985551916) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15101305041) (lf 138001998282822) (lf 15101305041) (lf 15101305041))) (node (node (lf 24740957921293) (lf 3424531) (lf 8781532967083465801750) (lf 24740957921293)) (node (lf 1433647) (lf 954873077803057187) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 9150548930943806783542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 8707493781512778776584) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190509587) (lf 3260741) (lf 8707745999584586399782) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 14362001424) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 137997836312584) (lf 14295916691) (lf 14295916691)) (node (lf 7449976937) (lf 6789041407241773760524) (lf 7449976937) (lf 7449976937))) (node (node (lf 10478020865789331144716) (lf 3211639) (lf 9002902928456405270596) (lf 10478020865789331144716)) (node (lf 1466539) (lf 8265105201110486532124) (lf 1466539) (lf 1466539)) (node (lf 778323) (lf 96766553710606) (lf 778323) (lf 778323)) (node (lf 113039213253971786519461942) (lf 9076473702282449567758) (lf 113039213253971786519461942) (lf 113039213253971786519461942)))) (node (node (node (lf 1543626759) (lf 1148555360443678910) (lf 1098975076034707476) (lf 1543626759)) (node (lf 15637881009) (lf 13087653934) (lf 15637881009) (lf 15637881009)) (node (lf 5436416071) (lf 8264961095818015064110) (lf 5436416071) (lf 5436416071)) (node (lf 1990887) (lf 1130531062167699512) (lf 1990887) (lf 1990887))) (node (node (lf 918820095354028164) (lf 3440927) (lf 7231871364596804927524) (lf 918820095354028164)) (node (lf 105015240155279) (lf 1008922877850550356) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 123158993305676) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117020816129425608) (lf 8707538817509052563464) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117108525670533) (lf 3440975) (lf 9076861025044543668262) (lf 117108525670533)) (node (lf 93696104703966975552176150) (lf 139646433083408) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510330671253) (lf 138000521560072) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 7674584201973245181964) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960982613777399830) (lf 3383707) (lf 8707908152260916215888) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 9297942726354516951070) (lf 16980091061) (lf 16980091061)) (node (lf 2056403) (lf 138000521658388) (lf 2056403) (lf 2056403)) (node (lf 140204310323383) (lf 8707610878401625505806) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 548871) (lf 991349) (lf 8560172033800502018062) (lf 548871)) (node (lf 55528894341157) (lf 10939383824) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 7896125284738862252062) (lf 614467) (lf 614467)) (node (lf 14832804045) (lf 1130538756467507222) (lf 14832804045) (lf 14832804045))) (node (node (lf 1188959098322862084) (lf 3252619) (lf 8707601875600417259542) (lf 1188959098322862084)) (node (lf 15771984011) (lf 13691805772) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614601) (lf 8265096203806836424750) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 1098987171132375110) (lf 15906709733) (lf 15906709733))) (node (node (lf 783713206178758790) (lf 3506477) (lf 8560172045895129923620) (lf 783713206178758790)) (node (lf 12282405043) (lf 1134993975837704208) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465358) (lf 138553498501216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639757) (lf 1107982274484158472) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14429642887) (lf 3490139) (lf 1098987172541661254) (lf 14429642887)) (node (lf 12416639157) (lf 6715398554930970476572) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 1130484879725854732) (lf 122609976533143) (lf 122609976533143)) (node (lf 134706483601589) (lf 8560172032700990390284) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 7158066364012550996100) (lf 136905708339384) (lf 8781713106670514438158) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 85767142006812) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 125908377215173) (lf 7822203208151649861676) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523603999) (lf 1130531060959739942) (lf 8523603999) (lf 8523603999))) (node (node (lf 5033287691) (lf 3326217) (lf 1044931880640380950) (lf 5033287691)) (node (lf 103915728511117) (lf 16644595832) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772262603) (lf 109963377180726) (lf 15772262603) (lf 15772262603)) (node (lf 7986864231) (lf 1108015258624950299) (lf 7986864231) (lf 7986864231))) (node (node (lf 1543675923) (lf 3309881) (lf 891809494383247398) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 954862082686615568) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 1008918473160114252) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735087) (lf 8781541966586139164680) (lf 8523735087) (lf 8523735087))) (node (node (lf 101165137297544) (lf 3285391) (lf 8707755016679445807160) (lf 101165137297544)) (node (lf 417819) (lf 139648446742556) (lf 417819) (lf 417819)) (node (lf 8120967253) (lf 1071941932861472780) (lf 8120967253) (lf 8120967253)) (node (lf 2023543) (lf 7674512145478718750734) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000375941) (lf 139104664527037) (lf 8781388850795878055956) (lf 10000375941)) (node (lf 11879637129) (lf 1144021518340046878) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768159698950) (lf 7822320301741961707564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827459) (lf 138004279984232) (lf 827459) (lf 827459))) (node (node (lf 80999653353768227677749252) (lf 3162391) (lf 8560181045397803286550) (lf 80999653353768227677749252)) (node (lf 61026049777679) (lf 1144024269602144328) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 9372062982216054931510) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15503777959) (lf 6789041405042750504968) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182981059645083369476) (lf 3211591) (lf 7674737338654227218470) (lf 10182981059645083369476)) (node (lf 9002857885867424645268) (lf 17046683664) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 698136016694919176) (lf 1744981) (lf 1744981)) (node (lf 909393) (lf 7674512144379207122956) (lf 909393) (lf 909393))) (node (node (lf 85837127663780156267462668) (lf 3342711) (lf 8707908145663846449220) (lf 85837127663780156267462668)) (node (lf 2056363) (lf 9372062967922403770396) (lf 2056363) (lf 2056363)) (node (lf 614427) (lf 891797947900542990) (lf 614427) (lf 614427)) (node (lf 136905775538391) (lf 7231862345302922264590) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 4764917767) (lf 9408965512754617893054) (lf 7305793440084505690132) (lf 4764917767)) (node (lf 1044936280432230564) (lf 12080930868) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 4899528713) (lf 112161863598126) (lf 4899528713) (lf 4899528713)) (node (lf 1925315) (lf 1130537659237564472) (lf 1925315) (lf 1925315))) (node (node (lf 918828892453707908) (lf 3178789) (lf 9076545771971115532324) (lf 918828892453707908)) (node (lf 131403384971407) (lf 1008923977362178134) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 14227767374) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 7305649318299359805448) (lf 15906726059) (lf 15906726059))) (node (node (lf 30238650327059) (lf 3424597) (lf 1044936280431722552) (lf 30238650327059)) (node (lf 135802102669463) (lf 1117015860944044048) (lf 135802102669463) (lf 135802102669463)) (node (lf 990909030104334484) (lf 1130511267736879112) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2007157) (lf 7231871351402665394188) (lf 2007157) (lf 2007157))) (node (node (lf 12819095695) (lf 3539327) (lf 9003083079038570184784) (lf 12819095695)) (node (lf 1135011022027194524) (lf 9150395795362336374814) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 9224371956932425629850) (lf 1130531059751780372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372063017957968363702) (lf 882802293517877262) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 1204357) (lf 991337) (lf 8560181040999756775438) (lf 1204357)) (node (lf 12148121765) (lf 123156241842192) (lf 12148121765) (lf 12148121765)) (node (lf 1663171) (lf 963857187447881758) (lf 1663171) (lf 1663171)) (node (lf 14832738461) (lf 936838892849070116) (lf 14832738461) (lf 14832738461))) (node (node (lf 1188989885118226438) (lf 3326211) (lf 6789149499130388987926) (lf 1188989885118226438)) (node (lf 59926403915789) (lf 1597518) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 12080234548) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 1062963871671484496) (lf 16443613413) (lf 16443613413))) (node (node (lf 95668115988614) (lf 3506479) (lf 8781541981979301953572) (lf 95668115988614)) (node (lf 16308953267) (lf 94563234840592) (lf 16308953267) (lf 16308953267)) (node (lf 5436465229) (lf 139654889193596) (lf 5436465229) (lf 5436465229)) (node (lf 139104127590573) (lf 8707691939896383438856) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782210711) (lf 3162467) (lf 1071971072335528016) (lf 118209782210711)) (node (lf 16711622839) (lf 9150368772665060474908) (lf 16711622839) (lf 16711622839)) (node (lf 999917328870719638) (lf 1130494775330652172) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641205973) (lf 8560226075896518934540) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 2483101701) (lf 1040507) (lf 6124994653782087483412) (lf 2483101701)) (node (lf 11745419399) (lf 774708756708950046) (lf 11745419399) (lf 11745419399)) (node (lf 7822338331541218279556) (lf 7527082324569524437036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587351) (lf 1130537658029604902) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624270987) (lf 3244303) (lf 1107982275423682582) (lf 13624270987)) (node (lf 130304812884133) (lf 16913031292) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 117659958689846) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 1130538762373087342) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013707411) (lf 3473723) (lf 1071953479478394918) (lf 12013707411)) (node (lf 134702322573477) (lf 900819985864507408) (lf 134702322573477) (lf 134702322573477)) (node (lf 15034097864) (lf 9372062994310682837068) (lf 15034097864) (lf 15034097864)) (node (lf 140203773485231) (lf 8707800026287440527368) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 221203) (lf 3359091) (lf 9003056044246666379320) (lf 221203)) (node (lf 1548467) (lf 9371846795140289593372) (lf 1548467) (lf 1548467)) (node (lf 1549291054145634376) (lf 1130484879860072462) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 66528440279095) (lf 792716007318929422) (lf 66528440279095) (lf 66528440279095)))) (node (node (node (lf 13221666949) (lf 1139548160517701820) (lf 7674593213570546450452) (lf 13221666949)) (node (lf 15637733513) (lf 900814494413422636) (lf 15637733513) (lf 15637733513)) (node (lf 963880284776317062) (lf 9150539918246993887276) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 843843) (lf 138004682637422) (lf 843843) (lf 843843))) (node (node (lf 95118293049483) (lf 3375389) (lf 8560226081394077073430) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 1008918479804039244) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886871749) (lf 117661166649416) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282196222757368004680) (lf 9002650693891923230728) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 99516339626131) (lf 3293515) (lf 9002902911963730853926) (lf 99516339626131)) (node (lf 34638441930775) (lf 963880277192015888) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704818709) (lf 698140414741495816) (lf 5704818709) (lf 5704818709)) (node (lf 860241) (lf 7674521151578461880332) (lf 860241) (lf 860241))) (node (node (lf 103914386137229) (lf 3375485) (lf 8707800060372300988486) (lf 103914386137229)) (node (lf 4094074925) (lf 7895981169550786134046) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 1130531059349127182) (lf 1810635) (lf 1810635)) (node (lf 140204444672183) (lf 9002749776382260445198) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 11208302727) (lf 1040505) (lf 8560181044298291658772) (lf 11208302727)) (node (lf 1044936280432214152) (lf 954863182198366262) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535120437257) (lf 123156980039726) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 1044942876092203076) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204103) (lf 3309861) (lf 936845490522816548) (lf 17043571204103)) (node (lf 7010555477762724118670) (lf 1135043458626453624) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 16912449614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 6789149491433807593480) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256632915856606773254) (lf 3424599) (lf 1107986675215024184) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 6641539521041959993372) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 1044920334828765192) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528305913909) (lf 882802293383659532) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15100797085) (lf 95668450738192) (lf 9076870070726705397868) (lf 15100797085)) (node (lf 8523341879) (lf 9297978755151535980574) (lf 8523341879) (lf 8523341879)) (node (lf 8389402717) (lf 747682760361295894) (lf 8389402717) (lf 8389402717)) (node (lf 9372058511608756486326) (lf 1062946278613024782) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1204359) (lf 136905775554793) (lf 9076689875064563744782) (lf 1204359)) (node (lf 15369412773) (lf 10940022812) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 1144001175227056158) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338135) (lf 138000521805862) (lf 6510338135) (lf 6510338135))) (node (node (lf 13490004103) (lf 3482023) (lf 8560036930209727168534) (lf 13490004103)) (node (lf 11068532865973856059404) (lf 14362001475) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044945627757707400) (lf 136351522422836) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547813) (lf 1130533264412213352) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898505) (lf 3424565) (lf 8707800041680603316260) (lf 44531361898505)) (node (lf 31339638579221) (lf 95662746484752) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223439) (lf 9371864833728054919240) (lf 6510223439) (lf 6510223439)) (node (lf 1135037413930598572) (lf 8560172030501967134728) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12416376981) (lf 3424615) (lf 1108015262517346412) (lf 12416376981)) (node (lf 2039993) (lf 109961632350236) (lf 2039993) (lf 2039993)) (node (lf 9076798001593970114710) (lf 882790748511567884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 9076842996352382992396) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630618117) (lf 2089211) (lf 7674521155976508391444) (lf 4630618117)) (node (lf 100617059360903) (lf 900809546275553310) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 11543363628) (lf 1630279) (lf 1630279)) (node (lf 6510338129) (lf 138001058758712) (lf 6510338129) (lf 6510338129))) (node (node (lf 24740152582155) (lf 3490065) (lf 8560117995003019984918) (lf 24740152582155)) (node (lf 8707655931444491223180) (lf 918844280247222307) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132727140365) (lf 139650191573046) (lf 51132727140365) (lf 51132727140365)) (node (lf 16577798375) (lf 7231754255613330292744) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161436819) (lf 3547567) (lf 7674674288259443916838) (lf 14161436819)) (node (lf 134702591025301) (lf 13422362640) (lf 134702591025301) (lf 134702591025301)) (node (lf 7718232147) (lf 1117015860944044110) (lf 7718232147) (lf 7718232147)) (node (lf 131407344877742) (lf 9003074032256896827400) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1269899) (lf 3195253) (lf 7674737355146901635140) (lf 1269899)) (node (lf 1564851) (lf 1144000075715428380) (lf 1564851) (lf 1564851)) (node (lf 1549304248956256328) (lf 747682759824424974) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 69826975162423) (lf 7674521152677973508110) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1006706695) (lf 115457101795695841518534718) (lf 891809493175287828) (lf 1006706695)) (node (lf 12416491657) (lf 94568939372588) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 810743595673223214) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 138005219508342) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093893) (lf 3490077) (lf 8707908120375079010326) (lf 112710479093893)) (node (lf 131403519221931) (lf 117653516173379) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323589) (lf 139651399532616) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899593) (lf 6124994647185017716744) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12147925125) (lf 3490125) (lf 8781587019075087368230) (lf 12147925125)) (node (lf 65424767508503) (lf 116553870327824) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319301) (lf 1130494775062216712) (lf 134704470319301) (lf 134704470319301)) (node (lf 111830139851395719213236274) (lf 792723703766220812) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 34636696838159) (lf 3473789) (lf 8707908146763358076998) (lf 34636696838159)) (node (lf 8389107757) (lf 7822203200455068467230) (lf 8389107757) (lf 8389107757)) (node (lf 1827019) (lf 1130538755930636302) (lf 1827019) (lf 1827019)) (node (lf 140204310421719) (lf 7231871352502177021966) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13355835527) (lf 8389599329) (lf 9076861015148939018260) (lf 13355835527)) (node (lf 7181017131) (lf 1144021519950659638) (lf 7181017131) (lf 7181017131)) (node (lf 7047094345) (lf 7896107279136445759534) (lf 7047094345) (lf 7047094345)) (node (lf 7047258181) (lf 1130534361507938372) (lf 7047258181) (lf 7047258181))) (node (node (lf 43433863553039) (lf 3227943) (lf 1098975077108449316) (lf 43433863553039)) (node (lf 8781505959783715618958) (lf 783712100156669968) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232238784527) (lf 136353669906516) (lf 52232238784527) (lf 52232238784527)) (node (lf 68726792478765) (lf 9002758780282980319240) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10256777044239291965446) (lf 3227993) (lf 1062957276011003972) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 8264852999531353325596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839052823) (lf 1071941932593037320) (lf 5839052823) (lf 5839052823)) (node (lf 112434676557187077582258228) (lf 7231952416195958210572) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 303139) (lf 1597456) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 116558836432926) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 1130504671606538262) (lf 6241820701) (lf 6241820701)) (node (lf 66528440393785) (lf 7231952417295469838350) (lf 66528440393785) (lf 66528440393785)))))) (node (node (node (node (node (lf 90119) (lf 66528440295481) (lf 9076626824669780443150) (lf 90119)) (node (lf 1466531) (lf 112161125400592) (lf 1466531) (lf 1466531)) (node (lf 17114325151) (lf 139648580960286) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 1062934734277804054) (lf 15101305037) (lf 15101305037))) (node (node (lf 1122313) (lf 3187075) (lf 7305649325995941199894) (lf 1122313)) (node (lf 15772000427) (lf 13690830883) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 1116988373153202222) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 1062958374113345606) (lf 7852564549) (lf 7852564549))) (node (node (lf 81605370723245044522893318) (lf 3391789) (lf 9076626836764408348708) (lf 81605370723245044522893318)) (node (lf 3691421747) (lf 900806791724777488) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 138552827412566) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315497005) (lf 1062946278210371592) (lf 7315497005) (lf 7315497005))) (node (node (lf 12282224791) (lf 3391835) (lf 1044943977013116998) (lf 12282224791)) (node (lf 1405189058262908980) (lf 7379472334386467536924) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 118211661586583) (lf 1130538755527983112) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320629) (lf 9002839847275296391180) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1597579) (lf 1121531563521933496) (lf 9076734911060837531662) (lf 1597579)) (node (lf 30239724199943) (lf 918820090991370268) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747322053) (lf 9298275992726942973982) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 1130512369261789222) (lf 6376054815) (lf 6376054815))) (node (node (lf 1006739467) (lf 3211529) (lf 882802294054748182) (lf 1006739467)) (node (lf 103915728511141) (lf 15033983072) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167996939) (lf 9298113875234985246772) (lf 5167996939) (lf 5167996939)) (node (lf 7986815079) (lf 1130534364192292972) (lf 7986815079) (lf 7986815079))) (node (node (lf 1225023080250851336) (lf 3178809) (lf 9076861023945032040484) (lf 1225023080250851336)) (node (lf 33538661720085) (lf 12080021520) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436448785) (lf 9150548940839411433544) (lf 5436448785) (lf 5436448785)) (node (lf 1957999) (lf 7674737322161552801800) (lf 1957999) (lf 1957999))) (node (node (lf 1515669) (lf 3342697) (lf 9002893914660080746552) (lf 1515669)) (node (lf 516123) (lf 123155772080156) (lf 516123) (lf 516123)) (node (lf 8120967255) (lf 1130531059214909452) (lf 8120967255) (lf 8120967255)) (node (lf 9150688575524852891828) (lf 792714907807285262) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 10000343173) (lf 8389566525) (lf 7231862348601457147924) (lf 10000343173)) (node (lf 11208532105) (lf 1116982328389730334) (lf 11208532105) (lf 11208532105)) (node (lf 98530627489893313900199942) (lf 138550008840236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709958095056) (lf 114361021718608) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 42333143965709) (lf 3522835) (lf 9002893895968383074326) (lf 42333143965709)) (node (lf 25841409253391) (lf 963880277192015907) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 9371909859828724056118) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 5534662808028219293704) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465157) (lf 3293509) (lf 8781532975879558823974) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 15033171984) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 129752774959212) (lf 16309215443) (lf 16309215443)) (node (lf 909421) (lf 7674485122781442850828) (lf 909421) (lf 909421))) (node (node (lf 10478164980977407000588) (lf 3252619) (lf 9076689904751377694788) (lf 10478164980977407000588)) (node (lf 1466523) (lf 9150548916650155622428) (lf 1466523) (lf 1466523)) (node (lf 778315) (lf 138000521609230) (lf 778315) (lf 778315)) (node (lf 113038991888536552793096246) (lf 6125057700878335901710) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 2617368583) (lf 1148555360443547838) (lf 1107982275289464852) (lf 2617368583)) (node (lf 15637815433) (lf 1008901980485435427) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874311) (lf 9150404811357684154414) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 1062950677531951160) (lf 1892547) (lf 1892547))) (node (node (lf 918828891447050372) (lf 3473695) (lf 7305658340891777351716) (lf 918828891447050372)) (node (lf 131403519221903) (lf 1117009263874179139) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629957) (lf 136353133035596) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 9002686722688942260232) (lf 1925227) (lf 1925227))) (node (node (lf 117110136348821) (lf 3457359) (lf 882806693846089784) (lf 117110136348821)) (node (lf 93696104730988573316399126) (lf 1117009263874179088) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206549) (lf 828747552714588168) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880243) (lf 8707601870102859120652) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399822) (lf 3408255) (lf 8781695128555888640080) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 9371729702649489375262) (lf 12684992669) (lf 12684992669)) (node (lf 1728667) (lf 1130504671472320532) (lf 1728667) (lf 1728667)) (node (lf 140204310192311) (lf 8781397854696597929998) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8121131113) (lf 8781532962685419290638) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 5235040272) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 680003) (lf 9150503881753393463326) (lf 680003) (lf 680003)) (node (lf 16980353237) (lf 96768030367780) (lf 16980353237) (lf 16980353237))) (node (node (lf 9740205138888510980100) (lf 3285391) (lf 8781388851895389683734) (lf 9740205138888510980100)) (node (lf 1417261) (lf 639011) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 9150593962542034059310) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 1130537660177088582) (lf 16443580645) (lf 16443580645))) (node (node (lf 86871016292486) (lf 3359023) (lf 7674737337554715590692) (lf 86871016292486)) (node (lf 12148170899) (lf 1144001175226662928) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929432590) (lf 139653010145376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 7231952413996934955016) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429905047) (lf 3539291) (lf 1107994371796418630) (lf 14429905047)) (node (lf 12416639157) (lf 95667980976156) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068439) (lf 698140415009931276) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104933028069) (lf 7674737324360576057356) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1089541) (lf 136905574121656) (lf 9076861011850404134926) (lf 1089541)) (node (lf 10847144907794593103878) (lf 107212853329948) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 8264925065921484406828) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321431) (lf 1062940781927301158) (lf 15101321431) (lf 15101321431))) (node (node (lf 9597722763) (lf 3195149) (lf 1062946279149895702) (lf 9597722763)) (node (lf 130304812916909) (lf 16912449571) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 112162400469046) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 1108015261108060268) (lf 7449927751) (lf 7449927751))) (node (node (lf 5570207763) (lf 3359035) (lf 936845490657034278) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 1116991671687872528) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 8265096220299510841420) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449731119) (lf 9002902895471056437256) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269787) (lf 3375473) (lf 9002902921859335503928) (lf 1269787)) (node (lf 352283) (lf 7527172387765978988572) (lf 352283) (lf 352283)) (node (lf 8120868937) (lf 1130537656284774412) (lf 8120868937) (lf 8120868937)) (node (lf 66528440377399) (lf 8559955861018387841038) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 11074117765) (lf 1139548161054703836) (lf 792724803814735892) (lf 11074117765)) (node (lf 15637815463) (lf 783720904101576748) (lf 15637815463) (lf 15637815463)) (node (lf 127008023060679) (lf 918828887218683948) (lf 127008023060679) (lf 127008023060679)) (node (lf 827427) (lf 129754184507500) (lf 827427) (lf 827427))) (node (node (lf 81000833945388945089052676) (lf 3211543) (lf 8707754997987748134934) (lf 81000833945388945089052676)) (node (lf 11142112669538808283150) (lf 112161125417036) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912724082885) (lf 112163608428616) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266164902) (lf 7305550239107557474312) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537312403) (lf 3260743) (lf 8560181054193896308774) (lf 10537312403)) (node (lf 1499191) (lf 918844280247222288) (lf 1499191) (lf 1499191)) (node (lf 5704933445) (lf 1130481580922486792) (lf 5704933445) (lf 5704933445)) (node (lf 893033) (lf 6051207673089068548108) (lf 893033) (lf 893033))) (node (node (lf 10537312397) (lf 3449251) (lf 9003074065242245660740) (lf 10537312397)) (node (lf 2056347) (lf 6715389548831227346974) (lf 2056347) (lf 2056347)) (node (lf 104576584825608356753915930) (lf 936833944174329870) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775538359) (lf 7305649321597894688782) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 4765048839) (lf 8523849849) (lf 8560172037099036901396) (lf 4765048839)) (node (lf 1044931881714614408) (lf 12215148598) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259986953) (lf 11677581358) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 1130538758749208632) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3195173) (lf 828759099465728036) (lf 1171471)) (node (lf 105015105872015) (lf 1117010363385823299) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 14362001486) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 7674584199774221926408) (lf 16040943819) (lf 16040943819))) (node (node (lf 47830836371475) (lf 3539285) (lf 1062950678941237304) (lf 47830836371475)) (node (lf 135801968418983) (lf 1135043453861691408) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098999269653364884) (lf 891797947497889800) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329415221) (lf 7674593209172499939340) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14966579343) (lf 3211649) (lf 9003074085033454960744) (lf 14966579343)) (node (lf 1564735) (lf 100066161770526) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1062934734143586324) (lf 1810525) (lf 1810525)) (node (lf 9372063017957968232630) (lf 891809492772634638) (lf 9372063017957968232630) (lf 9372063017957968232630))))) (node (node (node (node (lf 1335429) (lf 8121032761) (lf 8707754993589701623822) (lf 1335429)) (node (lf 11611185285) (lf 123151745310736) (lf 11611185285) (lf 11611185285)) (node (lf 1728707) (lf 1008893184392675358) (lf 1728707) (lf 1728707)) (node (lf 16980353181) (lf 1130517866685792292) (lf 16980353181) (lf 16980353181))) (node (node (lf 1188989885118226436) (lf 3350935) (lf 7231871356900223533078) (lf 1188989885118226436)) (node (lf 11068316684945203691532) (lf 14228414548) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035209) (lf 116560312827956) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 1130533262801600592) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206178758790) (lf 3522863) (lf 9002902910864219226148) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 810743593928343568) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523155985) (lf 7822338331533634011208) (lf 44535523155985) (lf 44535523155985)) (node (lf 130307497500845) (lf 9002839845076273135624) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7896026205551422750854) (lf 3195235) (lf 1098992670099800144) (lf 7896026205551422750854)) (node (lf 1515701) (lf 98966515908636) (lf 1515701) (lf 1515701)) (node (lf 1108007568553951382) (lf 96767426265100) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641205941) (lf 8707800028486463782924) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 4630585349) (lf 1007731) (lf 792716007721582612) (lf 4630585349)) (node (lf 15503581351) (lf 10940039198) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 9150404810258172526636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967038111) (lf 1130538757541249062) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3375377) (lf 7231952421693516349462) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 17046986878) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 123157516910646) (lf 44535388921869) (lf 44535388921869)) (node (lf 6912794663) (lf 1130538762775740532) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161191059) (lf 3506491) (lf 1107982276497424422) (lf 14161191059)) (node (lf 134702322573461) (lf 100060793061392) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 1117009263874179150) (lf 123159329734856) (lf 123159329734856)) (node (lf 140203773452463) (lf 8707908112678497615880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286299) (lf 3391859) (lf 9076843020541638803512) (lf 1286299)) (node (lf 1548459) (lf 918820091125661724) (lf 1548459) (lf 1548459)) (node (lf 1549304248956272724) (lf 698140415144149006) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 66528440148023) (lf 6789077437138304417806) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 13221798021) (lf 9335178535360133824700) (lf 8560036929110215540756) (lf 13221798021)) (node (lf 12416589989) (lf 900827139401121836) (lf 12416589989) (lf 12416589989)) (node (lf 1035937878814244998) (lf 9150593961442522431532) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 106994141370981130044981282) (lf 134152231018612) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112710479093899) (lf 3391773) (lf 8707800033984021921814) (lf 112710479093899)) (node (lf 11142328850567594819598) (lf 1135019269370642508) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 112713566560397) (lf 123158724870216) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835915977) (lf 792714907404632072) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10537312389) (lf 3375437) (lf 9076689888258703278118) (lf 10537312389)) (node (lf 65425170178103) (lf 1008916274136809488) (lf 65425170178103) (lf 65425170178103)) (node (lf 7852433429) (lf 1130485978969063432) (lf 7852433429) (lf 7852433429)) (node (lf 1657385143260479568) (lf 8781325796003048243212) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 121506572181645) (lf 3391869) (lf 8781587036667273412678) (lf 121506572181645)) (node (lf 4094074909) (lf 9150359766565317345310) (lf 4094074909) (lf 4094074909)) (node (lf 2056413) (lf 1062934733740933134) (lf 2056413) (lf 2056413)) (node (lf 136905775440087) (lf 9076536752677232869390) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 13355786375) (lf 8523817057) (lf 8707754996888236507156) (lf 13355786375)) (node (lf 1400875) (lf 963877534855512118) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 136351119769646) (lf 7047028805) (lf 7047028805)) (node (lf 1876069) (lf 1130531062973005892) (lf 1876069) (lf 1876069))) (node (node (lf 25839664226311) (lf 3326245) (lf 1044931881579905060) (lf 25839664226311)) (node (lf 8781505959783715651750) (lf 1144050657881211000) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 17046683726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 7231871349203642138632) (lf 1941613) (lf 1941613))) (node (node (lf 10256777031044682629126) (lf 3490135) (lf 891820490170613828) (lf 10256777031044682629126)) (node (lf 7010591510958326464662) (lf 86871887822876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1130531058946473992) (lf 1761367) (lf 1761367)) (node (lf 68727329300533) (lf 936845488912203788) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1843359) (lf 100060054863888) (lf 9076897092324469669996) (lf 1843359)) (node (lf 4228243487) (lf 109961766567966) (lf 4228243487) (lf 4228243487)) (node (lf 6510321693) (lf 1130494776001740822) (lf 6510321693) (lf 6510321693)) (node (lf 2039929) (lf 1071953477867782158) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1335431) (lf 136905775554745) (lf 8560226076996030562318) (lf 1335431)) (node (lf 99517413499013) (lf 10469531676) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 9298113863140357341214) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338127) (lf 1130504672680280102) (lf 6510338127) (lf 6510338127))) (node (node (lf 1122437) (lf 3514795) (lf 8707610882799672016918) (lf 1122437)) (node (lf 11068532865973856010252) (lf 14362894422) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044949476249747592) (lf 138550545711156) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15369543845) (lf 1130534363923857512) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361882121) (lf 3359031) (lf 8781587017975575740452) (lf 44531361882121)) (node (lf 29140480991253) (lf 954858784151683088) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412305) (lf 954873077803106376) (lf 53331750412305) (lf 53331750412305)) (node (lf 1067481769849749676) (lf 8707745983091911983112) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237129) (lf 3178857) (lf 1108016362028974190) (lf 1237129)) (node (lf 516157) (lf 112160655638556) (lf 516157) (lf 516157)) (node (lf 6510272597) (lf 891797947766325260) (lf 6510272597) (lf 6510272597)) (node (lf 139104664330421) (lf 8781713105571002810380) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483200005) (lf 2056435) (lf 8559964871516177481748) (lf 2483200005)) (node (lf 127005875364007) (lf 900827138461597726) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 116559775957036) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510321745) (lf 107763951951940) (lf 6510321745) (lf 6510321745))) (node (node (lf 42334217674763) (lf 3522833) (lf 7305793441184017317910) (lf 42334217674763)) (node (lf 8707709976289488486540) (lf 918844288233209928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162573) (lf 7896107283534492270646) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 7305541231908302716936) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 3178821) (lf 7305793449980110340134) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 13690830864) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839151123) (lf 1144050653250650190) (lf 5839151123) (lf 5839151123)) (node (lf 139654017663150) (lf 9076861008551869251592) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1286173) (lf 3277173) (lf 8560181070686570725444) (lf 1286173)) (node (lf 1564843) (lf 8265096193911231774748) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 1130494775464869902) (lf 778333) (lf 778333)) (node (lf 69826975031351) (lf 8559964868217642598414) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1543577607) (lf 140204310388959) (lf 936845489449074708) (lf 1543577607)) (node (lf 15637880997) (lf 94563235029036) (lf 15637880997) (lf 15637880997)) (node (lf 4899528773) (lf 100067235512366) (lf 4899528773) (lf 4899528773)) (node (lf 1876163) (lf 1130511270958104632) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835717) (lf 3522845) (lf 9076861016248450646038) (lf 112711552835717)) (node (lf 105015240155303) (lf 138551552344142) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 13690847308) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016101) (lf 792716006916276232) (lf 16712016101) (lf 16712016101))) (node (node (lf 14295408773) (lf 3539277) (lf 9002947947960004640806) (lf 14295408773)) (node (lf 65424633159703) (lf 117653516173328) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 96766150270984) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 6789140486433576091660) (lf 16577896691) (lf 16577896691))) (node (node (lf 52228882882575) (lf 3506557) (lf 8781695123058330501190) (lf 52228882882575)) (node (lf 8389107741) (lf 7895990176750040891422) (lf 8389107741) (lf 8389107741)) (node (lf 2056415) (lf 1130494775867523092) (lf 2056415) (lf 2056415)) (node (lf 140204310421687) (lf 7305658328797149446158) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11208417415) (lf 1024097) (lf 6125057705276382412822) (lf 11208417415)) (node (lf 3154468875) (lf 13422362659) (lf 3154468875) (lf 3154468875)) (node (lf 5436416009) (lf 8265060175009817395246) (lf 5436416009) (lf 5436416009)) (node (lf 7047258149) (lf 1098986071620747332) (lf 7047258149) (lf 7047258149))) (node (node (lf 43433863667727) (lf 3260711) (lf 1107982276363206692) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 10469212176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806735) (lf 138552693194836) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389501029) (lf 882802293115224072) (lf 8389501029) (lf 8389501029))) (node (node (lf 10671546515) (lf 3277145) (lf 1071964475265761348) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 9150296715071022415900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7986667543) (lf 1130534357481406472) (lf 7986667543) (lf 7986667543)) (node (lf 112434528969722038816768052) (lf 7674674273965792755724) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 319523) (lf 109955994902544) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 117658348077086) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 882790749182656534) (lf 8389369933) (lf 8389369933)) (node (lf 8121147497) (lf 7305739393590442262542) (lf 8121147497) (lf 8121147497)))))))
set_option maxRecDepth 524288 in
private def p39649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143c3d6872710ca49624d7c60907ca267641d88549213003400085bd24d2107a44ec9d312811f06044805f00c2018c006800108422504445897b0f8216ea35cc32d07ea1ae444589ef11051f064ce87c10f76265235cc5550aa612a425c85c90b8e170425183ef074a0e8c1cf811f011202e402f806100c601740068007000222bc4a080d308421a0c345829924f2242448588a31136227448f8961123a236c1b2850f135e1eb435c4a49866249344b84a4792c225c493887270a1d26de1f988a10c6a18e45ff4967913a259a483c9d9120d25d61d4839f0112017c031896112ca228c44d89d512ea21242c1855324d926761b28a470b0525ce44d89748d731c9c4329256865b18ec25484b90b92171c2e084a307e60fd41f783a7074a0e7c08f80890172017c031805d001a001c000888124ea228c46a8905123221fc19689af06ae25cc35c8553083e49b44a089430b06222c4468975125222c444d838b01a62594191850f0e8e0a624b9c4190112017c031805d039205042aa926d0b0625d444d89650a1e1c9c930883d10d217442ed863909ea15b460546b9883249744b9883d08320fbc1d483a300be0184031805d00b6219c43487270d86143c4b189651132226c4db8975133a1d742c18a490a662f243a786830d7226525e4d1d521ae104c2c8845a949313d4606861517961f4c5e449af8746022402f8061001a00044d785530d0e107c9368945111e26fc3bd86530f7649cc1b28a4792ee264c49249af88320e8c1cf808900be0184031805d001a002c004800124ee0fcc1fa83a7073e072492e88a112e7174431c84f517f1228641e83ef0746219c43487ad0e4e0d942878923139e2592196c5c124ea228c43f890511aa02242e385c9097212a444083a7074a0e8c1cf805f00c2003400380010dee0cb42a98687083e49b44a18945111a223c45889bf0ef61e0432987bb24e625dc44f892506ca0c9419181c90532034a196d275114621fc4d7891911aa022408f85c70b9212e4440841907e60fd41f783a9074e0e8c1cf805f00c601740068009000234d441e832d06ae25cc0a08555083e49b44a28583111e25d4465889b02962594450850f0e4e21a42e885db0c7215b460f8c0b0e322f4a4b9c3830c7612a425c85c90b8e170408f808900be018c02e8087001a001c00081c9148e167c2c1841f12e625d44a089431132226c445888d136e259449488b10eba143c1c580d30e520cc41068994948f12e45ea8bf917fe20f431a886710d21f4c3ee87e30dd2309c5248a470e2619d25eac83d0dee12e425184190172003400380010c7221a439386e90eae1b4433e84211286223445880d3051e2f54299871f09421a544178d1a97ab20f431c88690dd2219c36181b917aa34443e98d0697ab1c4c30992250bda13bc3b285350cea12742c28a9a865b047c25c88d5120a246437b89af07460e7c044806300ba021c006800b001200045ea841f128625144a3888d111e224c45888cb11ea0cb493cc919120a235425c85c1074e0e941d1839f000e00040e4832f01a6347414c4bd58dee12e42e08419074e0e941d1839f001a001c00085550b3e07241978d1d0532034c458888d1286108433e87570e4e2f5293bc555083e25144a3888f1126232c47a832d829a052c19688a10d16084293ac11f0b8e12e4251841907ea02e402f806300ba25844b8850f0e4e21fc938925724c149ce044805f00c6154c343926d132a1eec2c152718b92171c1f983ef107a219443487ad0c6a18e42c18bfea4bb496c603525787e60fd469ac39f00c6017492e8c069a3b003400580010d1610841098c21928e264447a4c0d8c2613d25eac63b07de0e941cf86f710fe0a6468e883d10d218d431c8c2117aa1c646064d1da4ae14cc69a8d1d24df1b8c250526d801a000420f926b8b7249a64a0926793a625ea932c3a707460e7c19881c924c724744e788d8932b003400580010842195c4ca893ea4b34964930cceb24bf13d43098d14a4bb496492dc1f3175949664508ceb24af345438c8c4898531b8c4164865907a21925eccc290e322f6292ac00d000219f421086d524a725044e989a0a4a3206c4028364a49f06e40de810e914303148ff81250b7e170445f88a10a1149364f28918a4970a0c17b52498d7a1b92923c2830e2e086415d52458cca19ac39c52438cb2196c39c5241a402277a91fc6c30fd926c644e89b0a47b0f1417f523b840a081c1e8523987b603148ff8125246f170445f850d114322844b4523585060afa919c0ef05fd48c625785eca45f20ec1f4871910ad48b603c810ea457227445d812491af276446b48bd913e22f2914c3e105060c0410a922709ca0aea913c21507c20ae248dc9d91235489620a84170bd9488e5028a010059488606f821f0581487e0408456a43b1c1414e521b861a486614183e107a1485e0d886030391480e2df9202a42b2d4407f8b06a4270f8410a82c0a4230c1c1b1520f8d3610e2906c8ed0e83274447c473f8e7e198c3a041138226006c08a49179142245a905c9e9122726cc489490f93ca243a904c5410add275e4ec89d6a40f01c408748e193ca2382902c9eb11d3264c47449e393ca278a901c5c10a1926564e88994a403227c46e51ff836203140e591fd824a47ee46b89d9117147e6336866b0cb615742a580150875) (ReplayFast.packedGroup 6 0x300451d8a37136a07641f589b790fe30124dac42b036e06640a7802d051212bc4db80b6924b0fcc5bb8bf90c2a06dc1d18c0107e22f6c1ab887f180a0fac0ec8199212e247e1708fb8914302e44ed88a118f631ac5308a65185618e40f98b8f018e31b448f842b124a26d44bbc83d04821b1c365886c924b06e40f5817f005a0a144f7491f92ee425c49290be9143292448f88a10822277c523d0a9212627c6366845693bf07ac0c484551fdd276e06289f11142276c4ef49f183e62e724edc0c5177249724dbc2e1136b426c242909892ef07ac0c4900912ee3f724b8c20304810d5e8bb90a7082606841ab48a1923e25840f588a092c342ac24290a8923f3fb40f590a691433fc42428fee86af45dc89590a722ce1b341ab845b0b22460a14cc3f307e2047c044805d00b6106414c88a101720e8c06381f717ee2f6c5e88bf90a5a0c0444f88a39fe212bc08748a1818a0e8e0fb81f916ed0a6614c83f307462fea44cc28311410e8e1f8829918de07cc04483f30532226408f80b91742031c1d148a186020bea1d1c419010e334454a8cf1152230f466f85f705060c049138c95074605040a48ced0c1a15d42b687610bc613d438c87110e2e19d43d186d7046e0e7413943a3874e0e8c1cf805f00ba072446a88a3123e27c402f806100c607ac85590a92126122c17890ad136e42c244cc0c512e10a66523829907e6047c05c806300ba226460081fb17a226d40db83e717fa18440ad81d891330a6420c83f107520e9c1cf811f00c601744508c750c3e26d40f9850918e22e3c4b08963018e17dc451889918da23544c3860d17912286523829907ea0fbc08f805f00c2018c02e808700b6276c0638a4917a622845538bd51f6a3fbc7ec818912ed2f5631c883d03d6424c1788868914318e441e83ef074e0e7c30f85f70a12258443388691142228c361838311aa07240a081ad03d606244418fee97a710641d483a7073e343c675861f136a17dc2848d0112c2258c30688a3113223544c38bc98392173c0a085390ad929265248bb98c7220f40dc886710d21b0c17382e303e23f7c0c4888294930c0462449db85320fcc1f883f5023e022405c805f00c2018c02e808724ba276c25a8639083207cc5d38b9d0c3e228440c853324de2ea2523c29907e60fc41fa811f011202e406280c913b701740318a4713b64972523c41907520e9c6008bf916ee187c4da8615036e14245fe896302b622640ec856d130e0fac29c8c050bea173a4edc9db13bf07cc5c749db93be017c031805d00b60034004800103e62e9c5108a1d136a2e8c20f8945111e232c0a589db13e33ed40cc8fa693b707ac08489db206d277e31c89de93df12bc05b49df83720fbc02f806100c6017402d800d001200040f98ba7144228744da8ba3083e251444788cb0296277c0f8818903323eac4bb8fa493bf07ac08482e1206a276e0a9815f005926de928838a8f6b0034003800101a61ed420f49b587520e9c30f85f10a12258c44c89870a9e173a4d5c60d0ad925d636488838826116a14cc419011202e425184b90532220c66f889f19a1220e14c8cf109720a6405c89750946106466f8c3d10fe220c67a4995882625de366845a92eb031414c83f312e32fec0f98ba092cb080c492c6cd048124664a089d31251227e303852d09dd226e1c28d1c91071c6460647c1902e1d5a3dac943138e22c21c5c6a524a90a661c5887b05311ebe4f289608d732514254c9ad11950d964e389aa865b1d7c3d04299871620641c5832d095212e42e485c70b820e8c08f80890d720a641d383a3073e017c0308063001a00044008365123e2494451889f11aa25dc0e485830aaa107c93485b48e53499c46446b980be0184031805d0d061ae41b28923113625943a3850e8d731ebc3da899485330e2c19684b90b92171c251841907e60fd41d283a3073e047c04480b900be0184031805d10020d9448f89251146227c482891912ee1ae42c1888b136e25ec2da85530aaa0cbc68e82990f821ca492f47c19a6630440fa8bb88e53496c5ec46b9874a0e7c00680070002277a1c5c6b906ae022425c832d1212154c2aa84a90b92171c2e0811f001a002c00380010f821ca43418705084225044a18947111622344498929116223d41c580d304224992394c0891212154c2aa83a907460e7c02f806300ba21244ba89d513b6143c451889b0e5225c44da891d0b061d744f747c1873e0e8c254832d0d720d5c44187c093df16ec4ca89810d16224c198897d925a0e2a441c089097224242a985550b92171c02f8063001a000434184211282250c445888d125225ec4d5838b0b761c2c2c1829514911f0635c8357011212e419689090aaa17242e385c107ea0e9c1cf805f00c61f040e488d5114625c42c185bb110625f44e389f08f8312e41f983f5074a0e7c08f808900be018c02e800d000e000492e87c11146241444189ef1116277e457894101a6108434582988f83171c52346b98746171c2e484b909520cb43e086870d06022448485550b820fd41f783a9074e0e7c08f805f00c2018c02e86b9109227544ef88a3113e247c4b088dd06ca143c0e487ad0e4e21945d681f91a1d1ae61d185c709720cb404489090aaa1704251841907ea0fbc1d3839f023e02e402f806100c6017435c81c911aa228c48f896106ca)) (q (ReplayFast.packedGroup 6 0x48c290ab225e104c0cc81a10d9a417c8b588b108b6155425085770b2209248cc90f510121a2c2dc926908450a6600386b9053214c402e806300c2017c16c848b05be3ecc7df82e30e923f0a16fc05f00c20b9c17090a10e92427216ccfbb05c2426214cc6b9000e06640d085330c7607e432286430a6210641a7806100c601740438299093a0b641278fde85b30224030806300b60b9492782e705c2043c605915320a6389c89d80230aaa17b44348819032e24242c48541018e455c42d8bc2853310641a7806100ba021c02d841309161ed414c81971142116c01181bb027636fc33184b30bd90a6602d8061069e1ed42098419011201740c185910b0e20b42b682991fb63e947f18fe91036155449280c717810a6620c8299023e022405c805f00c60174043805b04060b7c17182d910d60c041218059005a06f405b84a313de031c0648b71171527be17189ef183e400c5ec8fae93df249481889ef200d1ed620c82e5249e0b9c170810f1816008c0cb85910b0e21ac416856d0bda38cc70f8e2d1c6e377c40d885b0aaa350235cc007069e022402f806100c6017402d8bd30d7214bc523863b03f219143218199034228ec7f78e4520ba1ed40878c0b0bda15540638023176615040cb4a3b80b6104c22a88b10d7e0d5a35cc05d00be018403186b92152303484948a3935a25fa44dc763062d1ae61a7808900c606640d08a490c76191432186b90f6a031c06488a28d730224030805d00b6104c2458357032e116c01186cd021e3f621abc05b17a615dc2c8858706ae031c35c85ed1816226a35ccde50d7239321abc05b17a60d5c5ea85ed1476302e05a810e9493001c299489b9f4e3fcc35cc5550cfa00340048001084625044a2888b111e25ec46585b90296206c82c4357a0c245b48cd8555101249b2003c419023e017c030806300ba021c02d800706ae1ae44a181eb0312226c80989df882611524a1cfbd05c2426a44dc1eb031222847f046b98d7242aa1abc1f70a6a12d420c808900be0184031805d010e016c44d894306ae100c0dc82e103e218dc450494388320224030806300ba021c02d81eb031206844508fdf1fb6104c245845b1fc61a8c40d9254914308dc127889f9106127244dc08900be0184031805d00b6228435cc1eb03123fbc4ca8fd8800f106408f80890172017c02e805b000e0a3c06286b903f2181c44d84ef0bc612bc0878fbd03323eb42b685551745226e2968b9c8d731064044806100c6017402d81fb0c2a1ae444f84ef095e043c8098fe10d9a226c458489f8a6a07ec25a834f0112017c030806300ba226c44f8357a1323ecc24582e7213a0d5c850489f8c2a06dc25a8419011201840318087033206840ec83bb07c6227c829849d22762f6468d489f810e016c209848b04e2080444f845b032e196400a8222913f18540db84b50112018402e805b0b1a16442c385ed095e043c7f189251fd1226e25a84190112017c02e808700b6080c17182e10496093c1218237113e3efc7e18fb11f6e226c1c5489f8c2a06dc0cc81d900b212741dd841308b6060c2c68587246200b235cc4b500be1ae444f85349163104c22b489f83f612d402f806100c6017444f88a1a152424c4508fb4913f18540db8199034207641dd84b508320184031805d010e277c11b8c0b0c2a06dc25a805b0826122c22d858d0b22161c2f684af021e2922003c11f0172001c303841901120184031805d010e016c44f88b109de1054257810f20263f843668457049e1282458c52d060230e244fc41900c2018c02e805b113e22c48c289f1225d22c602d806300c2017c02e8419113e291c5e986070c7612d43218c3912860a0c26888b12469291e8548413148d250e030806300b606640d087b50826115c22a86cd0b0e38742f648b180be0184031805b07660eec9128a47033206843da8457111b1b1436682f68f6b45a482e88190aaa2422003c4b5023e022405c800d000e00040fd81bf01a61ed4458888d1286108433e868b182127c620989f0982307ec0df84b500be0184031805d00b6309c35c853500be228c608848b033242b2613c1fb0c2a106461384ef095e043c60f8fe0984f14d46138199183e346c84e4c27983e309c68dc48b1857096c8734c278aaa415a60fc2e10486093c7e94c119146122c2aa9060981b3ed424582f1215a1d248584c0ba2d2127482e824921e62f661908d1c97ab249472e4bd3a49e370a5e4c21700592e26011819696e32dc45c481b30c5a07845dcc50914cb259c47348a38832017c0308063010e002c0048001215244b40cc905d093a15540a58249119643cc447868b11e6084244fc89f0a5a228a35cc00d00120004855819920be15540a586b9083d292651d8ff293bf277c8974a3b924a3fea4f7c81b0715277e139848b2259276e41e886892c31ba439c4925900a1a9c92a48a189160bc485690b106af20541c54299823e022402f806100c60174043805b05320fcc1f883f507de0d3c05c88a117ee28ec5ed892517a20a0c180922706ae25845f48199136a2ddc0fd80c717f214b4213905f02922ff24dac1b707ce0ae40ec821900ae1854308843a924b0fc41f98bdb146e2fdc05c828f018a03245bb8bf9036e18544928429085626d44b08199034207641f1822304ea12442439184936b2ddc30a81b70746) (q (ReplayFast.packedGroup 6 0x16c270878d202646148a682e10406090436386c10486092c0cc91d723a6443c8d4905f20e51e36270806100c601743c68fdf16e2018403184e10f1a44b4003900f227d415e208820100ae00b2807c06100c601747ef82e722a6403c321905722a21d148a784910a69403e1a7805b00c2018c02e8fdf03d6043c01181970026302c17391530822389c7129147229e3f9c2a08745201e4542394c06100c601747ef82db05ca0c0439451478822124434888930872435e2a085ec8e530184031913b1c4e38940448087229e09c440d869f04460c64394855722aa0cd419f83d08f1b1384003834f0112018c02e805b00160004101878d0482196433186a30d961b045b890091fde407480a824304963f3c7ff867f100e1b544d0888b11de08441478295202e428e26e871e8f1b1384031805d0f1a3fbc02e806305c640647d5c06300ba06640d08fab1ffe0224031805d049e090c80a8fcf20bf0c84619478d85c20bc4174878ca06305344c089289a37137437a4c3380160004352881b0cfe346a3c6c06309c206848b4819920ba001c8bb8411231639140f58203069e022405c805b021e302c0098023032e40c424886910d82224c21b843909ba15042b7824923121bd487982bd0cea0c8414a878d186540c60318e451c86461c8188fe70c861d148c4905789ba14ca7f3cfe70bd940c620885410e8a4624807c69709ba10ea7f3c64509b614ca270c007069e047c030805d00b613844b28fe716e23f827f3c34f12ca2dc47ee8dbf1b7a3f962428faf882622c422a86590cc616342c388930bda133c2598013086d224e32284db0a5d13864498007023e0224030805d033206842709141225e3f8482a913d03d60b9c8ae8e2b1c52104c1a7805b021e302c0098023032e15dc2c685910b0e45842f688091f533ea47d7915b0e8a456424389089f5f1a5c273843a9f5315342b18729064a457a270c06100ba016c69984e11fba1214030805d00b628ec4588fe30d8a3f9c3a28fe51bb7137429844e188260d3c02d81eb05ce043c6058a3b249e004c01181970b1a161c27084851162196421b84dd09b617b47198e2d1bb31d1471844e1a28e388c8a185ed0e8a191427091449a67104c8958e1b1fb2387424281eb021e302c4588455002619642c68587086e10e430685ec97b312148064893800e047c044805d010e002c000819903422f644498ff11f5a4004171824f0486408c80f8fd110361a94699489380b61b34170917920be224c8c889c1890e22c2394c00900021ca24c0c9d31191224e17082f1232a45ac0f586cd0da209d434f80571036391c724841300b6116c60585770b1a16442c391990bda1d148c984e7087615342b185b9232e2604192867b0eb61dfc44989c097b3016c366800700ba2f64170824f1bb2307c8064dd98d9a02240038bd904860b8417181a1033201743564d359bb637642f646ad8826016c00580011162116c24285911f52403c7fe8fcd20221ab440d8d338cfe0c8468dc6d50426309e60689a097b3016c366805d17b23fb460fc4851161304634f8057086d2f6602d86cd082601740f582f117a628ec60588b108b612142c685871c8245fc8bd85ed0c8a2f563a2917d09c3138429949479322251a5e0c06100be016c08f909b1476427440d84130112155416f82990aee4284465c6c508b5001e003834f023e017c030806300b6232c5e090cb12ca426a5e0c11f01120184031805b033206845e09185229a46a410182410d8e1b0412191d717aa474a5e0c11f0112018402e805b12ca3f8482a913d03d6043401181970aee164416f880922c1232e003834f0112017c030806300b62f0446590a92132080c12086cb0d8e1b04121824b21a64344866908717b242e2465c34f000e2f0402f806100ba016c4b28fb3022202d40118013022607dc0f98a3b213a424c20c80b9010e232c0d3909507164284362873d060614cc374827109ea085430681689197016c1a7896500be018451d909d0cfa424c0448087001a002c0048001035a40d42aa8423128a251c4478893119623d40a580c504222f0e12b907e978306640d08bc116e22f0a16fc5550012000416f4729829a1ca42dc4c0d93a623ba5ecc80711412f5640d8299114215548244bc381120184031805d00b63f7c7d58fff040609042aa86c70d82406414c90149783016c4b284130112018402e805b001a000451d8b711f4a3f6c7f185550cfa206c14c84231fce2504362888b08b625ec5c5c5770b712dc60f5811294931d7c3f8438b8112017c030881b05320e2c4508553098641fc851909f0402014c34c82ab0682088a51dc48b12131afc45848f78cfa003400580090002155414c8423214a25144a38245111e224c84088cb11ea052c062821091431a9433e800b00020e2c36a80c9134e084444bc89711ed02de0de80b68f6b3f9c35cc55505330034000867d0d4a206c3da4007800e1ae414c81f70a651ae608f808900be0184031805d05b2250c0cc81a10d72228480982e12299228602d800d0002104c22a88b10b221a8c36686bf20aa45848ac8555100a21ae33e87b58daa494c21146b98832047c0448061010e016c00480010942126c35f841308b615dc2c8824f20aa44f48b0855510120b7e2dc926d12f6274c06388c902950b6620c805f00c2018c043805b001a) (ReplayFast.packedGroup 6 0x8cc00682990112017c02e878d049e090c7df88a11f61003636684130532017c030806300ba016c7da8a471476116c24290ad0aee429c15a8965022a04440098023001a0b6e40d8805214a0dac85a400d8532017c04490ad11ee40dc352800d114215342a9908121660d040f98168856b0a6402f805d1f6a022417482ef102a1a946fd8df90406495400688a105be130c2a99081206e42bc859805306821a541118233056a0f4409a889a8533047c030806300ba016c14c82db202646148a681eb10d50b6e14c806100c601741b4912d1fbe0b6c8a982e716e10b6e14c806100c60da42c682db103244ec1b6880122ad0b6e14c806100c601741b48fdf03d6016c16d81148ac715742b185ec85b70a64030806306d20b6c0d0913a85b70184031829906d244b42c6800701120b6a19fc63b03f50b6e030806300ba3f7c0f5805b021e018c030819920a60b6c8a78c2b004e004c030806312320c84465913e85b70094009806100c61ae482f913f21ce1a7c3da806100c601747ef82db07fa389c7128319061a27bc1e88557067e45522c6c29900c2018c1b481a12276163c40c858c8b1f016c02e806300c20a641b48fdf03d604522c6c38305320184031805d06d23f7c0f5912d0112016c0878c0b0026008c0128199032e414c2bb82df227e15dc03180611c4e38942c7872886d30a64031805d00b6080c2c68fef1256406417186c7049e090480a836906ea3ffc80e86a7100e018c02e8fef049e4054044800b0002090c7e78bd58cfe26d636a89a1111623bc5c1821092570a64031805d0b1a3eac7f7488786ea29222c6c58d110d232e4f784910d22223e2a68438910f016c0f58b71021e008c11981968b1b016c0f5886b0b1a0a6403181a1103245a22c6c05b03d61634435c2e1022916362bb8299000e022405c80630332068482e82df22ee2dc417482f100c6391472181eb00b6043c60580130b1a163e24891470c8614d22c6c063231645a482e918720be43cc34f918b230e1a9420891691c8a390c2bb8203046e16347f386430b1e463c4358387063207ec4da822290d7249c4958887111e270c4d186ad8f8e192c36a458d8822151c2a086751a3610ea16cc023021d0036006800110d50a6616c811f0112018402e81a105321ab47f0913d103206840cc90550b1a232a5e9c31507a1270630684f2919707ac89e841300b62dc422d810f05ca0b9c32c86690d921afc009802322ba45640cb905f06f243a418687b58602088a2c6c1a1227a066482a857705be45042c3858d0aee07ac7158e290826016c5b8810f18160b9c00985ed1f524572356c1a105b2018402e805b0d5a3f6c3da880910363fa47f1859112511ed616c805d00c21ab40d08fdb03323e9446587b49253104c24586bf08b11ed602e80611b7a36fc209808900b628ec7f2845b1fc63f7436287b491970b6402e80610d5a06647d28dbd1b7e022402d857705be3f947ee46ad8532068416c8061010e016c0f58b71021e302c92782e50026008c01286ad1476104c13883011196270422d8929032d27062c685910b0e17b471688051c6d1ab602d81eb021e0094009829916e20b9451d81a105b2104c003808900c2021c138830111961ab40c7845b125319643648223061a0de2356c05b03d6043c011924f1476302c0d08199032e15dc2c685910b0e17b43568485105a3302465c6450a6618540fd46ad9c460b7c6ef42998342066416c8413023e0224030805d00b644bc894904f1a66155451d913110360a6416f91350aee232a19fc69b00ae0a9c19f822285b30b6436686ac86af303449442d985b20d5c08f808900ba016c4b282e105c6093c121824b2002408c80f8fd10332417c7d642d98d9a1ab41ab811f05b245e402e8ff10d9a001c02d896505e20bbc4e081a10826116c2c68591232a21b48cc916b2322206c48f49ef80120004818838685b30d5c08f808905b10d5e1ab89ee97070a3c18149ef8d9a016c4b286ad8826016c0c7845a86af0d5c366824b0486093c17189ef17a6022402e819900b622c43568bd893df1b34209805b13de116a48cc68b001a00042aa8321084624641c349ef8b220d5c5e9805b147627bc0c7896493df001c044805d031e27ba436c83d10d927be180824b033227bc25a80c7019214cc0fc8b8297a70b845b8435780ba016c1ab8dc71b862f4c7f28fec97a701741ab86cd0112104c02d8a3b08b63fcc2bb85911ff620140cc82df1f4d0d5e366841300ba016c0f58b7118162f4c458845b05e212142c6858706ae45fc72085ed0c8a28ec5ea917a89c326b4495435780b61b34209845b16e20bbc17881eb031e16442c6857700b628ec003808900ba06640d083570bae21b466684e122e2418c8cf880705bd3336830916d2336202416f44e189c2201448fc82d10b63332270d1750d72419a003c34f023e022402f806100c6017402d800b0002001c270891f21963eec85f90a921320b8410182410cb2198c35186cb0d82090c12590d3219a421c85c867f100e1b544d0888b11de084414782952146433a48fc34f00be018402e805b123e42ac84d894312c9247e1a7805f00c2016c3c69097090a22c436290a11bb6247c84f500f8a8210e248fc06100be016c51d874521391e3602f805d00b61b344b28c1f123e429a270c34f023e0224030806300ba)))) (q (q (ReplayFast.packedGroup 6 0x24c8aec99111550dfe364807708b10df61be83bd06fd456603280a7001d232e0fe88caa2af07fc8a349c790ce1d0a45ac9c71169454e0ff822f229b2da404951478d5601ac11851358ebe207c3f851318826114a86cc1ff025a0d64118817b21a723fc868c9ad11a10d3603e845686930d341da8348a18f124434886e48f57175c2e8840110cd1e963ea800c8e4b1eac32e87a48e431c9432d8720a18b0eec1d9886893bb2774485c9b312151dce3b9877519fd42e635486d4a16f23e44a5822f01fa3e92859c27905a942c634f8222a147157c2f650a18dd21cea84fc0af01c542763af87a2a1371d7c34d87a2a12b104434f822302aa059c01680d70875423e1fe8376a0c341848479094a0cf14848335095a0c246c2847c81323d1419e07e872f204534b6290852b0a4e34b2831c93b134d08460fe803b052a0842830c81b101e46ca82fc0af0219415605780e6a09f02bc01647f38ebe1e9a3f7c7ef0cca1fca81fc203206b1b2c12049ed93da24e61d8893d1271248e4e78922a0630aec161828501c9407e05780e4a01f06f40db80e49fff150c3b54fe793a626f216dc0af021d0ad615a82da9fcb0814142802c9fc72f0c04a4fdf80c62f627e0c35b04613eae162873c9f53007c33a4fa58d6e38a620584489bb7203c40d91ba9a8702940884d33881601bc22549bf91e626b44df4d1d861a0f4268dc2030d8e19d25b4c74111492cc61dc85ec965b2da4598877116592da63b9877516d1333604888ef91de30ce4e988a698571d044cf4bd9881611245eac0911787252c4e888a49783007416c4a4789f62d424b6c9cf12d927be0258438936b19d441f87650bd9250e02a843892571024210444588161112493c9d1129524962ec85eb09dd24660fe821091ef20fc47b4473881219f4239842091ef1d842f648cb864219fc01f8212914319f423b86d491370e1c47c89d1124d02ce14180b30219224e3cf8852911712942f984c68313062431b81f081db18e4203886881d303a400980ec910f1494092486b8c1a109c2774855907a18d43f388668f6b06cc1fb80ff03cd1e3641e87cb10cd13363cd87890ce9132626485c109991ca6438887b1a851ae668788711a19186630988548b1f20ec42988550ebe1a5433a458d80aa10d22b3c8a70717003c445888886d31bbc25942ef8b1217b2172c08105c90ba641e87cb10ce176c3b542e588261644364845a85bf164444342dba2da20248cd42b5903620148ba4299880a21b205ac6910865002e33f8210800f0a6402f800700c6018484c90a900ba3eec170824f219a002c86886c70e7a1ba43a790ce80170a6402f800700c6018484c90a9049e4334005824b102e42e2005c29900be001c0318061213242a412790cd0d4a002a044c39510590036200886480170a6402f800700c6018484c90a900ba3eec170824f219a0224005800104862f5484340078532047c044805f00c20174043805b0826001c8558fbd2136250c3668965049e4354121824b211242ec40b800d022a044422d801300463ef40f781ed21b20ad40d6400da1aa1a9433f800b000226d2003c29900be018402e805b001a424c7d98a3b213a001c85086c505ce1cf4374874f213d001e0038061001a0a6402f805b1476205484e400780c2003414c805f00b601747d98a3b213a37dc6fa841305ca045408881ed03de004c05a800705b60b7c84b8485112622c422a85ed0cb2403a172c061001a0a6402f805b00ba3ecc51d909d21260b9400382db05be425c2428ddb0e8a427a16fc05f00c2424c04488a117850b6e030805f00b628ec84e909306fe425436488b1090a425c1c58bc12069001e006829905b6018402f805b1476427484980070112095c83f88a1212e12141ce8cc085b7016c14c805f00c2003451d800701120b6c84b848511623304364882c85b7017c0309095213a424c043838b0359003614c805f00ba016c00682df05b6093c12582ee85b73ed48588a3b05e242b416d896485bf003436684130532022402f805d00b60b7c2b38965049e0ba47e18fbf0e7e116c458873d0fce12143748fc51f723f04261892485d30b7c14c800d00b6017402f8567022202d40598023002604540f781ed0d9a22c4242841308b6493c125824312ca022404381f3035a0ba43f3873f1c12423c1b490c48acf0b841718fc285bf003436684130532017c030806300ba016c7da8a472162116c24282f1214e25941c8829900be02242bb82df206e01747da805b05e204440118013022a07bc0f682b583e60ba43f3873e801b0a6402f800d049e092c15a82ef902a206485e42b5801a0ad4121824f0532022402f805d001600041778fbf1f621a945ea42ef801a016c366824b0486093c14c808900be22c424282ef216e42f4450908285df016c15a8111016a02cc0118013022a07bc0f686cd11621214209845b249e00341258243049e259414c80070112017c177908b1c0a430448c903f06d3008c009805b0d9a104c22d824b03e607dc174836f0b0a0f442f683690c1a14ca1b4c023002605a418c83e51a3a12d430c42ef8532022402f808703e607dc0d682e90b0a0bbc8428e010bda30cc18c832302d2159c86342ef8d4a495425a853285d30dec2cb830d0a8205a215ac00d0532017c02e82e1056a093c1258fbf10363eda15ac00d05c2) (q (ReplayFast.packedGroup 6 0x4a64844822f115a24ec4a986bd0c9a112c2bb88c89f831f2c33a46818f92193c3248681224220744119123220a025c45589911202497c87480611f814986031928a8f93193c32487c92246497c8748061012a22ac4c8890104620d6c95d48698ec60f423e4c64924c2193c3e490e900c2025445388ab13a626444a0890104620d3c95c92ad220a164494c90888f93025c45389d31282080c33b87c924c21afc2098e171c2a1b94243910b006e1a1c890875f0cea1ba4376928d06de259495687ed0b1621a21b7c36f06e60f42946c6770c9a21343d187a107c2153439084b5083d4986961910f0cee4a3404392608f934474341910b08221f2435f92a88f93443c3e492c38d7a4a523e4c063223a1a048908097115a24ec4a9928b22461d7c3268649115a22ac49d899112a6240422592970aee15f43e490e8a58324ec4e652bf93a6265c32b49c393a2270a95ec569067a1e9a959c69122151eee0ce904a8ca702bc0884421a236108432987baa4cb1afc5c584872216102401b92649717104c22c92b31715194e32986bf08261b8c22b52b38a9a4aca329c6532577441495cc26521e9194e3299123012e22ac4c8890124be43a4953c1ff00c24a9635a8fc0a5471ba438f4097812a000404b46538d7e104c92f90e900c2025445388ab13a626444a08901125a4a8c882865325554a8e95b881900c207fc35f868d070e08c418c86552542442c94fc4870dc93f8e204803708451eee210911b221e102c031926d21d207fc35b87bb252a1af4410881d220a448494c9089012a22b4455893b1322254c480844b253608bc2bb834f11930b1466088c9223d3306374873c8f77443c35b80630816330488287bb0066412c7f1857d14f11eee35b81ff00c6102c0488fdf114e22b445589d3127626444cb89531202112c94d822f058a26f489187bb0cae1b9c398911f251f1aec39e49bd8d6e07fc11782c5081626f2660d10f0d6e018c94c908924ba1adc0ff8063081602447ef88a7115a22ac4e9893b1322265c4a98901253608bc1ad82c5198149b692f911aa4c349843724869880a21a2660d123137b1af494b866b0eb2195c398873d223d250e936871a8f931fc41ba90888843446c88e928f0826497c87480610842441404a88a713a626f466089431042208c89191210eb621143bd854d0aa6155c88587c92095250e45389d31282250a660c8a713a625043fb894392862424243910b081200dc21185550ca6412c891835f14f3067484446538812194a4a1c06103fe229c45589d31322250448082310caa1ad48918909090e442c329c0370846499c2aa92a122420cf4825442180c21afc2098095114e22ac4e98991128226f4480892d10321084329835906b6422489185912545194e0ff841304620e1c32986b5224620748908845064a1dec825854d0aa6442c3e4c4870d22250a210c7c900c2025445389d3128222ac4c88901103224b4210908914f20d6c8918591255929e603081ff046229e41c38cc10d6a0c6424391232542442a210c061012a229c4e989411156264440c88a513a223344968359070e0c6421047c980c2025445389d3128222ac4c88901103224b40ff86bf069e1f2411883872112195435a831922464a9495392a1253d4ade1a78359255a4ad62c89088a567154c2ab910b1286412a958c8d711c54abe14583d0a55b1afc20984590fe2121c3af910b16b24482955d10b2553121c22b4c3398662502953c413031e11620eac1d502d11f261a7805f012a22ac4c8892d07111f163e486530f894a9635f84130fb64a8e40e84592242121c8858b59806e499a210c05f16b2442c204803708461084950854d0aaa130c891904b1eca15fc026817b0256073c0b44b59890e2d62950c0370846499c2a691210d1e1fca94fc48722154a760ff86b506be08c2947d28f22354a6e0ff86b704614a660ff8359252708c494988f8a52f102c0ff86b70462112c1a785770fe13f8e7f1844aa52b443c03191231fc64a2a949c9d1114a0252948c95124fa08ba947d10f24be4a36874806308161adc04a88ad1276254c225857d211207fc4558991120208bc118834f0aee4a2c8918fa50d7a0b145b88fd10a0a447c39e866b0fe21b8c59e528b88161acc2bd844aa51301540d650b783fe42da943c8150da94a1635583591036455c6159272a5071d3c88e5281914a024a150c2ad05420f4293fc89d129949f64c88900a4f7177427652798562039c25a84eb221600dc21052778022006c33c911d0cfa0ac4885927589d6039a939c6790da91d0e36187f50cd61d0a938c927133d4976019925ca4db19ac3d0526788121a1c932c5530845498624f925f849e43d2464c6af00c6229c45689d3127623244a98e290a0a3f440f58197033204ac825855700660c940a6525d8332412a92dc7ed0e6a19d292cc40b03b6253c45484470126025407d919f05b63f424f7c413091227ba2cdc3190f4d16662cc85db0b3527c604189f0a4af15042cb52558ebe1a6c33a5251834a412a907c6d1081219f423b88a1134226944e98991128222ac907819b20960104926c5550845483e7778275006e024c170805d1fa146ee208920ea367017c0bd8003012546c61af9156a33f00d40188f64a337102c2258177232743444a7517f8d6616042255171a172018c8b4c9a522c3) (ReplayFast.packedGroup 6 0x17b4256867488a724bc209911b012a117422952c988ba115a962ceef2573025488d92b90d2211e488552b9925e446c35f8095252b1174372529380c21ad43fe92c8a4a324bc04a845d1212446a4d4c08308ad25f619287fd125924be8878095223611b4777826721e924b61ad889b254922ce4e888b291a34364928465193ca24bc1d84095a23602544be92b9010643a40ff80771dde0204844805b0022008400d910506b243d449688d10ca2192432a86b52246207489081ad252608ac47d88f913a627444d48941114a024c01b919f24f2442c0e780e3223a1a442438437051e211425a870aa527020403b808321d23bbc882805b125a422401088d10d6a448c358911f058a1cfc3e986e308a71afc22948d186b207fc35f823111f223fc4e889ad114a234404991b3006e15dc885848708a524b6874910521120d6494986490d6a448c946910b006e024c45388ab13a626444a08901125a206494a528d8d7e4a32949c35903fe1afc11888f913a222940498037252525f604a911b12fa06ac96252d5825a4b4e2aa804102994b1688d92c501294b4616e83d0a59f1d7c3f552c592fa068496290e912fa016c8448eef221e1adc205857d0896252c4e888a511914b16129897da21e25f403a90e90d6e4414039908906b2102c02d92c4971315f45c4525f8d5e1414714497d9dde4414887805b24be01fc03c8185031a062c87487c322464b3c3fb881d03324484882904b00660c9404988ab132225f2967d1051dde3f443e191230d7a1fc43af91211026066489086b7220a412c1a48033064a2fb48a980f901fe3f7a956c66b0e792e262058b88a4bf443c84491050816016c2be925f21d22e2635b92ad137b0d6494d4095a236025477792cd012a3bbc88d81ab221e26f4882806d17114b3620986bf091e115a964d2a50eb64b063e392c1120515d63ed837c8ae315c42e985748f8701bc3e152c58afa112c4a789ad11a205ec0969250a56b1f6c2cc52b3882210e2956d27d0895499632d873ca4b3178c2ee8592a16f0f1417a4b898816095487481ff0d6e0d6496482309397417c7e849bd833e42224cbc3b705e9193e0208555025a108c0bd893f022b27444664095a236025495c811489af2e240864115a20a265c08a92590d7e104c26b864f0c92497c8748061012622ac4c88901254a08c489192ad103a116489084870d0e442a4cbc11524b2135c4cb8f65000e497c04990e91156264448087c9254a422485b9122932f272c844899700ba26f24cbc4d7022a272c84490b72246496404988ab132224049528996a16f496435f84130c9e19242c88459090e442c34391210ebe1fc41a7837521d2018496249cb89ae045492c805f012622ac4c889010f92265e92f90e88f93193c324868186b208c2274c41100a213a208ad10f21ea135c3278649049e099487491050d0204523e1d28b24fa4a9208ac0630126454c45588a5058a26444e88901216e08c47e88359259a045226bc4d70fee43d495987c9220a2084411912322421d6c3e1910f24b2024c45388ad13a624ec4a0898324c91f0e205928b0af61acc4a6895113a626444cb890113961f0c42c885b223e1aec12790e903fe08bc32b82c50dce1cea959c061049e43a2952c1ff25491f1642d87c4a4cb499493392b28f9343d426b87f70dbe1b8c36c824f21d207fc03087c9221e104c22c92ad24b2024c45388ad1156274c49d89911282260c48082310d6a448c40e926522414ab61ad8359256a448a3e4d0f5049e43a403086b70f923f4485b89d1114a4ab23e4c24f21d21adc03092cf233e1f2435b840b00c2024c456893b12a6112c2be8b7121114b3e12790e90d6e102c03081ff0ca60b1411789031276254c22582db0afa4b360f59088937b26f47e852cb928215544e9897b0b794b26481893b12a64b1e2be844aa53f04b40bd44d789ae017c02e800721123f444de8f6489af497c874929f221e135c891925921ea453435a81ff04620d6c1329104a58b453411852598d7e104c92c52c383d6043a95dc6670cd200b294fc06309ae448c92f90e9256e422492e84d700c64a7c04952b788160d7c8bf929b24fb49f44a8529fa24622b449d895324c126f60f582da89af43d412790e904ca44144de910f09ae4a7a4ded0f504ca441412790e900c226f4956d2ab0d03000c92e8680a557018404949bd914e22b445589d3127626444cb8953120226f47d252a99282274c4538092a543104c3468051090e13a6275843689af104c35e8e171c2a00bc01b919f22161a442438459086e16142c584e909ae17b294fc0610126229c45589d313222504480892d10324adc94ac06103fe1af411883870caa0c649509293a2164a36348929ea4b300dc95550a18b0a17b2464c1a7012600cc82546818d0242223e4c2c522a51a0635b806106b215f40bd919b11a226b492c4421858a04420f7c1ef021d025688d84210c9e192c32487c90fee1a0488e88c92246497c8748061251a441441192952242104c35f80950d0e22b4455910b1276264424389cd120211641178577058a1f0c42c885b2142447a946c06106b64a4a5c5c8790f8523263e487f70cee1af440e91210d0e025c88588ad1276260c464910f090e2e2a464c7c91042441404b88ab132224043248681223a2074890925f21d201843278231069e))) (q (ReplayFast.packedGroup 6 0x4224874806b08720254355910512061174468841317160012481d0890872104c0028095220a206c53c90e903fe1aac1ac9147120624ec4c189a711421b548858677091227bc2a685b9171715dc2bf837f224529e687a824d0009273603b88b0820b029c08249cb808216124d1c02301c525fe03b896b8d8a22c24a5c6e90e35250693f8e2889d31a5c27448f987fa486a46ec8dd0762234e4c98936919b24ec4814439800a069421c88c983560012455c635053110e68878095220a206c235904b0d52102c00288ab211215f4225894b13a225e42dc854d0aae1554890910b0d36104402580a3087122ae0cf800491131ba433a47bb88221d7c92a87350fe91dee02088a124a61612356c807254a116e61586d4800b3bbc04a848300090db604188b0848327644b540059dde1ab487480610482116c8258a7908b6412c77782410d5a43a488d80950d5643d48b4910b000a1b5493986770cf6447489087bb233e024c4558991120246c4891881f0ef5001622d904b012a3bbc1b686ad21d2446c3559169221601540ff85771342267c4d289d313a226444a088cd11f222ac1178093012e0b140028003233e272c0bb445b9dde0db422d86ad21d2446c04a86ab0aee418c456893b1306269c4e685bb0daa192c44490890b222e2c8914889a1ea3bbc1b6845b0d5a43a488d80950d5645a48859063115a24ec4d386d50cee15dc939911d0f763d940ff88ab1322240411782c50c9a22944e888cd114e274c4448033025a003c0bb9159014a076c7e8807d02191ab695c82408b0b102433e924c88b709041b685771dde0254368910f093e102c3548063089625444a5899113a22694452892f20c64484825845b2172228433b910b082201542c2445ba0c6412c04a87f7100a448c3bd910b089300dc049424186da15dc87a8eef012a441440d844908b6016c030805f00ba43a48448fd104061b342c882e1224609041a781950d5a24ec4568097000e417c7b2445b88b606648828449012a1b44464808304e123261b68095220a206c2248eef2112234c89188c90d92116c20990f512fe268c35286ab223e43a417182410fce1cec3749282934702548b4920f221525fe04a8eef2112206c1b68577133e268c4d289d1135a2644466897f115616ec049863b0006467c0bb81cf18fb076c0fd48c9812a1b44447c20304e1116e88284491dde025440d836d0aee412c83188ad1276260c4d389cd0b7606b42c891230d4e1b543258b8a88933bbc04a881b06da15dc368910f093e102c3548063089645a44a8894b221626444e889a5114a1b5493980930cee4474274919e86db223c464819d11923bbc1b691232096112488780810826025422d86c518f91eee04a82b109d6385c38f444980c64a2c5e1906286db232444787bb111e23241b6911b21ea3bbc04a8449221e1b2489a824b224243a433d86ab00c21b542299062889300cc04a806322e2418c33d84492242497487448c9a112223c96390e922363bbc02f88c9012a1aac45688ab127626444d389010daa46c433d912324f24482963c88f2573092c87a5279812a497487486ab115a22ac49d899112a624048ab834f226a1b24887927788164b1a92ec6cb06d644d28b4c03722d22282928c8f70bda04ec2a5488f812a1b44447827091a715fc469488f88ae223a09bc1370bd9428e2b290a2a41f025436a92730cf6447489092551c2f1ba463ec749223d223e7779105012a206c368910f093e018c63e9089111e448c90790e91c2e11260ff80950d52102c45688ab127626444a989a712021124939822f223a0b1493c488f80c60254354881b251615ec4a8894b159226444e889a5114a25e436a88a1012616e433b910b005e223a907ceef221e018c04a86a90da2127c882881b21ea40d495c82e124ba447c7e88951129626444e889a5114a483c3a286d524ee442c88e867709d131f6777910f00c60254368849f21ea2e242be90e924a231f417082e31fa2447c2828d2091a7201c1ae88d30d5b1a9c35652c983fe0b3411744238812108a962c1ff04611a060ff86ab0d01494616280950d52102c77780630896252c4e888a5129a274c4a08097012600bc001919f2336272e92881db01f2272a95ec3e507a14ae61719034a52307fc92f82cd252149e6397911f0d86330293bcf65233e49b608c8090a06b01fc10183752069497617082e31fa2497c88f5251a1ea3bbc04a801b24ee49e494146ad934e273435648d3927622b446991b2a237205404a50638066024a70bd25d0125265603e8882925f19ec40590b88ef71d7c34d92bc88af020c4ca4453a0c622b204ac92f012a117488d86bf0826385c229911b08ae2084891877b06be1ad40ff806b104644843ad87f70afe1f1c4e489ad11fe08c222bd11b125e1afc209809508ba4ae422b8eeea43f2da404650a18b16428286cc4132591385e90f90889353104c040859108b11dee88d892f0d7e104c04a845d135243a237dc6fb0ef5385603590d888a724bc88d86bf012a1174209845308af01dc22b4453a4da43a4882892f0826025422e911b1dde01849288011010242241ac845322461ad42bf847925264364885912120961a442c2c5690871114e928801f00224b14777911b125e1afc209809508ba385c70a847922161a4421c84370c1a114c2c2858b0f9a) (q (ReplayFast.packedGroup 6 0x27de69089f70afa439a4fbc359223a444482489a790364a1489089a6928b421c819908b20fe206c35590890586249c842899f09d249cc846494186b244721aad16906a9193e2ed864686ab0d54002463d84ce43ca2a8c6bd103a4b3a1aad0b104ce4452032c355033e00142a880651e823f347d884bb0c7a3f3c2be8d19034a3e8c2aa89411a4918f603b8b89197e3f4a032c00506aa15440cf863d223206943278065000a18fc8848f632092102401e80a7097604b42aa841f127e003c55e8ac5128318342b685e309dd193e7a790870236291a31ec00506aa15440cf863d0c9e06ac0d2863f221244447b1919b2092440c01e910b0aaa206c4a288a30a3a16f2327cf4f2116421c84286a909f601a401e8941221518fe27d857d1a4118f600283550aa2067c03b837f212a06940d5837d0c7e01944fb864f02363d847af8f690c7a3d6a4fbd12521d60d7c8cf464f93ee4404822910721c6102433e835f0c9d27de4fb90e5208243b4204867d06ba193e2bf864e93ef0d6459a463fa116420c842909120fe19f403386ac8c7b19f43564551a18a01dc5c4912286ab067c5a88f4113ee00141aa8fd304ce3f221aacfb11b7236ec0258cbf1f9e102c036857d0d522b1c225894d129e43444518d270c7a18fc0d281ab1f463f2c0968039253e206c0bb838b06aa16e405481e70aa243d647585ce9a4f16ec2da880f0a9a43d265fcfb100ee0dfc84a8fd71f8e0d7c2bf8805197e349c1ca837ca33f15fc65f4b51a2d227dc0cf8005233e13ec5a8519f9ec6046c59e4b519a42466c5a8857d1e9d466e7b18b5182362d428bfc3590afa23428b8c569237545a603b89de93ef00148b489f7223211947e7511980ee2e224fbc09922d209544fb511588ca43ca4fbd19b22d22e240258691086e4acc0cf800504d2069488a911913ed456631c81f0a233183434884110d7644642b785e30a8613cc3748cc10e7219d4202820505e9446635d8691233d44568b8846506fa3d8c82490e72232046c09686b522b127de00289f72229445e3188646a22b45fc1a484651ec6412488a9117023613fc1928b2a93ef1a444fb86bd233f207437249f7800a45c4232837d1ec6412488a90e70236029c09680390d6227da8cdc26722d145fe2329102a2e311948435169800a45a403b90b0895f12bc05b5169800a277c8585159814e00e44fbc06722b227dc841835f220d456603389f706b20d6c84849f783fe27dc96288911201454e25d892aa28f003c49f512388fa11c4886512189d2444a88fc6a91c514476608911ba4fa3e92887c68d0dc9442e25d8472a1d343a460851058d2e10da87ad2b30d363f52874c95321a7233411750c588e2119488450b188fa119488850958d9a11625c4c6bf08b12796037929693b3489492849d38d86496a3ddc6c30f752746036919a939f01848a949cb88de45c24e4c201212926f61ed91fe8d5b1aac35649bb8d5e4a424dcc061125926ce0378b8892ef080c4bb49ad87ba48724c6c4111319266e235892e93330d6c949497d80c225f23e4c06b0f91264e2089254932301bc95b498f881645fa4c5c06f1379002e0fe800a912720ec449488b8a26222a0e4c1b1039107860d981e083cf06cc0f3484990662122107c1fd041d084e0fe8212839706c40e541cd836207320e2c1b10389071e0d881c6883f102420f4425881210920f4c1b303d107960d981e483c706cc0f1422b83fe08aa225c40b089508be0ff822e845b07fc116485d906a21724aec301248d111e2058446889b102c226493d88ee272a462c93d118923ae49e88ea91bf24f446f48bf927a22fa49dc99312b9225649d8894915b24ec45644ab932212aa448c991112125464c8895092b726cc4ad48bb936622ea4c3c9cf130d230e4e788c2923b273c48e493393b224ca460c9d9118122164ec888492b327644ac493593ca24d2098c9e5026126264d689c8915f274c457400f93a2003a3aec9bb0eb9261e4dc875c8caf266c32b49859332195a2e7c98f0b9d25564c485ce926f262c2e74935930a173a499c9870b9d12ae4aa84aa876324dc1d8493192660ec2463c9350761230649883b08263230409848c5918e04c2461c8c5026122164618130801f221400748919122003a44ac895001d422635b806f209713ec7144fff8d8a44c27e8c06924bd3e96037929a86ff104c1bf4f6588da49821a6c41306993bbe10090b09c2f20fc7ff42118d0a0842608c06f1f492e2e31890c4831306e40c44369882a0da230cc83b0c311ed631587b48b1b10442c640b5882202d209fc1bb027d1dae41f876a90c720f44314867907a219a259c415096507660db81d8844708041114435882210d221dc41108751bd642086f490a720ec429485190762142427c83b109d11662098458862f081c18b454b882e152a0f8c1b903e1215e41d8856886f104421b4433882210ca4d4c6c913512156200885481db20f407649658106259253cc411182127be309922e934f439c88486ab0585263626f843692070f141df8378919306541198112812b15042c94005800a067c04a477b82fe00b2161c4770ef508c635581ff08b608c204ac005012a093487a42bd857a0edc161409591920252469c5cf0762234c4c648d180d607fc94f90d3228d161623b858488ab1b244584439882615dc22a4095800a) (ReplayFast.packedGroup 6 0xb1416382cb21be0d44181828f05523e840538119019a070446389b121d6478c3e089caa1d745fc362808121b243aa90fd2eb23d6467483e8faf1e7e4b9c8dc8033205e441c45388a5181a1d0497682c525dd441e7d78f3f00ba487c049811908ba441c7d052ef86da45947d78f3f205e0174117822b0d6e0d648f190df09164a42975cfaf1e7e11fc1b691651f5e3cfc83e8033205e017408e808d114a229c97591f1124e227484491e3222a47442438b3ca5db0c0c12d828f1232449a975cfaf1e7e41f4019836d22ca4b9c8dc902f00ba0474046915d134a22943a088a7181a1aac4658481211a4b14893919d0daa0b141818385042a2c9a973cfaf1e7e41f401992e723e246741b69165090613dc4538c0d205e01744528741211a0b141818257051e002c89352e98cfe095c89352d98d3e4b62973c26523394b963b18316a0973ebc79f805d08ba121c82591e283ab01340ea436d86da4672971cfaf012e3cfa96fc69f00ae10ea1b6c36d049e47c21b6d17f0d8e40bc7d78f3f25be4b8c22e846f06da478a971cfaf1e7e01741219127006a024a96fd2df0486449a96fd17f05c61b1c33f824b23724b7c8f1896501064b868bf888310aa1cfa96fd15d134a3ebc79f846f103642e296ec66b0cb61e9a936c03100ba49b296dc007012d4b6602b92b2a5af3ebc2418f3ea59f133c2f6525ba4b6084a966c2cd21194b2e242929aa3eb15a44cd91f6a2ff47d48bf874923e14b1e345892b123212d41479054a5731a44248929aa56f01548b8529b80a2263294bc53b2527132c4ad8936a5071a448cd5281809a038a92fcfaf1e7e00d412f9126a2ff45fc8ce525586464a0a90fcfaf011a3cfa8bfd1f51f5e3cfc92f92551f4200c412791650d6245fc940902f02320b3490f822ea523020448452819f5e3cfc8cf91e3250a11fc8f5517fa3ea093c8b286b104ca46e47d78f3f24aa3e84018925f243a40bc8bf9280a4f31a2c495517f8e8208bc8bf9278a50b1afc8ff521d8d6200c408c921ca5071a24109527f915a024a93ec68b22a549e6162927796e2437a930c4ad0de90d5e1ab8386a4bf3ebc79f8061049e459292dd10b029949568fa824f22ca1ac47d78f3f00c2096c89382652372495492d822f22fe0b1416690df205e01e4329525b9f5e3cfc01a890122ba024c22e910788f24744028910697072e0c1075255a3d61d348fa525183d601e416d524d858a43a2923cfaf08fe3cfa917c6b100c2047490ec2cd0122486e5b4822ea41f11e48e851ff89160d328cfcfaf08da3cfa8cdc487086d2f663578063006213e408f8bd8a32701041908212a2ff01ac1ac92c4984f010c2308213184e42e2892c5d10b2d448e32c88b0a243060c09f511d80861a2c88a83211292225c10951158aaa108a7d7cfaf2339441e348898ca1db15f4232844a9f5f3ebc87650e380ee4b32858c6ab181a26849434faf9f5e069483e826704c609648f891b9224e1aac4658c2721613ebe22e8faf205e019c0d2907d04ce47c423586ab23c601dc13182592372449c46588ed0e8208bc166896b23e9431603b89089f5f099c8f88faf23a211dc7d790e323a13ebe051804b04b2449c13391f1218a3e8401d867f04c646e412691651f5e41f48b8819b23ee437c191806b042648343404faf84c646e413391f100e209348b2881b04b2449c8838eb31d5e0c8446588f3181a13844d0838721620d6423e846b21be47ac7d791e2a21712a447950e3a1c6099c8f851078d5643b61269164a1c709341318259224e45948dc867f0d56438c83e88cb181a2684875c8170da9438e0cd90df00d60d6452350c580e202bc862874923e943161738110a163098c12c91b9224e206c33f86d4a1230b9c329508d8d5608ba7b1c8a7114a30343a08213123208bc96283d5063e09e41f888c112420d8a27bc06120c513c627885d509ed2db60208f6288431adc0378741084208ba5b5cb6b16da167c5b3508b85e2421e3638970a10b04b40ba508380da49da83fc7830ce941162be9082a083242c46350338e9643ea7eac30d06853f4e14586749f9f15fc3e34fcd8f321e5c21d4fc78ad210ea7b4c6630e35274635b840b00ce07fc0968041071603c44e84f638aaa107a7b0c6070c8d3d7e20083d09eb7228c4a74d27a51615ec6934f41a48a1fd26ddc609109d36e63aa800496bf15f45af4d27929e228c2dd4d258d8a220a68cc06b0d0132fe49a88d497134b2c49e4065814601925a8c81921dd2b1e302856c958b181c2764abd914616f2523c67d103608c24fbc67b10221b524d3c03d2215251634384228c7f15fc87f463d87660e02223c04b06ab1a4421b4065a2d20d540cf8065088e3ec47e7857d00da06940d58fa304aa3f2c7e383590d6e4a7c8c9844a888f01948b48355033e00140d281ab04aa18f431f908100d213ec2be8447129e434487790e120860d6494f463f84ce01968b4835500ca01140cf80050c7e25147d88fd31f9e1aa42be806d0896253c45189a70a562d524d3cd270b6a16ec7e68553100a206c7ea8fd724ba3f2a4a2c63f22d20d540cf800503560934879908100d213ec2be8b55088e253c87b90ef1146206c29585ba8c7f06ac8b4835500ca067c0d2863f1f623e8c7e58fd31f8e45fc7e7463f800a2514841863f220525164a289f709f6444482489a721cd))))) (q (q (q (ReplayFast.packedGroup 6 0x16c02f806100c6437c8b291e30d8e034617889651192220a067d19d1706449c06791e323e245fc36280cd00fa43647d78f3f01a241f4019904b114a1d041738257048646e48b2868124ed0a9609a831681a347c406791e322fe1b14066807d21b23ebc79f80d123a200dc33e809322ba269440a91f122fe1b14066807d21b21b54355916505e24b844b240d1a2fe033403e86c51706449c02991f121b23ebc79f8eb31d5e0a947d0803117e222a445182f325be12d406886ab22ca090c8ce42f3a2fe033403e86c5110615dc86c854d0ad216e440791f681a33ebc79f8eaf1d6645fc0668b83224e014c03e82a51f4200c48f886c521b22fc48ae89a5114e22bc3e0848523d6047c34f81a7237227dc8fb83410446467414782e71a860342067cb83224e47c47d78f3f087a42c40178037006600c48e8907d1f421a7c06791f525664b7c26f849e819f47c43548faf1e7e11bc85880311f420bcc16280cd015e26940888079019e437a179c0cd1f5e3cfc85880311f4202bc01b91d1082200cc83e802f23e211bc3548b83224e08048bf82f30896253c4a990d1119a22b4846916500f6422c016834f026646cc86f42f39f5e3cfc85880311f4200cc83e803723a200bc5c19127019a45fc7598eaf054a01e42be90de854b02bc34f8411040200b409a815104460acc15283d105e60442858cfaf1e7e47c423786a92096229449390832161422e03d908aa16347c43548faf1e7e11bc82588a5124e112c2bb8741019a437c85891651f4a42341a782c521d707ac26bc07909ad42c6066917f05e22dc4066504b9f5e024c79f4b83a3e20334077917f0e4e3ebc79f8ead1d6200d482591e300c611bc5c1807b22ca024c498c67f006a229c4528c0d0e82002c109908d07aa09e44984b839f5e3cfc8f8904b23c611bc01a90b117063e82858cfaf04120334858917ea0970824066917f1f5e01f48258fa1216302bc848826f05e20442825d17f0d8a033403e90d91f5e3cfc01a8b83970640be47a915d17e34b6c0494b83a3e23ebc79f803500160a3c8bf80cd233a2516173830292631aac030908d258a0c1c1f888c785aa244c4634905880e18e443348c38c62219a3e0c07d12d5193695492668b0b00cc8318c330b0915960f581968abf15644a244fd8a1a259c49b40cf92a2420a066c0cd034e033a1b6c6ab10362282067d1b909fa3ebc79f902f00ba033c8e880370abe02444528741114e30341b691650aca437c1ac86810f9208ac8f882c525da46722b2c1990199157e2af902f1f5e3cfc27e80cf23a200dc066836d22ca01740d3819903ee024c8dc90df06fa22941ac8741045603f407c8bf08abf3ebc79f902f023a47ac06684fd019e474401b836d22ca017404988a50e82069c0cc91b921be26cc34091e323e2122c29a44fd9f5e3cfc067920e896f19fc01a86ab00ba229c4528c0d0e82002c109908d258a0c1c1ea82c7059604be32889050539033e0678fa1205e3ebc79f84b723e24ae48f5811d248e04ba25bc0cf1f4203341b691651f5e3cfc8178483096e04bc08e919d23d6073c26f80e9051e0aa489380352162002a097c12f25c512de0678fa1019a015433b867f0cf6449c8fb834104460aa48ce412f86da45947d78f3f205e0174452874109fa47c4355812f258a467497484b7237113f645488a3114a249c0678fa1019a01541b69165205e45fc35d8691257247ac923908923c6121c8b892b323ee15348988577101a16e2097d15d134a0db48b28faf1e7e1aac2419286819f033402a836d22ca40bc7d78f3f019e47c4355812f22e247dc33d8483101e49b422986d4825f0db48b28faf1e7e033c8f886ab205e117493688a50e82017496284b7025e46e225ec665255912de1b69165019a0d640cc90de825f0db48b28faf1e7e40bc06791f10d5649b48ce915d134a4ba494340cfa05e3ebc79f811900620db48b2805d025e478c35b846d019e12448f58bd52095033e0668faf1e7e04bc8f1846d06da459435b840b0d2240bc08c80a7006201540a081ff00ba3ab47588437096a49b445388a5115e0e2c3a0892701a2033c1178fa52106112c1ed82c705960c2c2bc88c3126104be34880cd22fe1aec02a84872566157c09785dd121244c40408596825f03343488055090e4acc2b2919b22fe1aec05c8eb31d5e13cc85191310c5e14d2081c03308f24452066d07d1f5e3cfc97391b906da4594019902f00ba1f04324864d170647ac08e808d114e22946068741045e4b148ce82c5058e0b2c1a88303051e03341079126819b3ebc79f907d00660db48b2902f00ba047404688a91146229445988a7115e07fc7568eb1051e0aa47d080a701a203341c584b5097612dc25e81c1025e05148e8893914f2173c22e84fd0206189c31085b497071f04326864920fa3ebc79f92e723720db48b2803303fe40bc02e919d1706024c4e788a7058a22bc6068303051e083c89382a9042a3e840538119019a0e2c0a18b26841f0c841074b83a33a41f47d78f3f25ce46e4019902f25ae47c488388a7114a096c6068741224e4bbc19082c517051f0683e8faf1e7e00cc817805d243e47c43e0848301251f061b69165243e47c435592eb233a41f47d78f3f25ce46e4019902f00ba45fc3938ead1d62229c452915d115e30343a089a51196423434092c5224e) (q (ReplayFast.packedGroup 6 0x2f649518e52928f012c6b080550bb2179c4a384dd218e02d43908b578f2215ba4a3ce47023e11fc72385e10bb219043238b56897f12fc7278d97128e38fc0258d611c26117423684831869384e0258d6100ae383c017902f0421251e6cb8e4f097e00bc3418947052a383c02480531ac2378423c8103189725244568bf0986b312c72549478bb217ac20c84f51b2e393c26184bf07720f2c15f894700a6378420c85d90bce384a4a3c5d90bd6106427a8d971c9e130c25f802f07720f2c15f8c3500b2069c6b08e0f09861a0c10888f504ea251c495845d08c6312e4848e42986b383c0238de1186a0c840d58e38986b0ee41e38c34970f2c4c5c380c718954cc69278dd6a65f117404b4c35986a06ac1a152c3837a01a40368d4d25863552709c56d0aaa314252dc4c308f624aa52cca5900ae012c6ac4a599ad601247094a3580be4a7a514c1bd0372045a505c1171b8512fe1dc83cb057e17ac0dd85d9037a06e47278d971416383c14a84bf09ea104401682030cd228d470d932f0422390c47686b700de1d0411782c5022e297407f8dc2897f383c14a81bb037a296425f84c31c8e38fc208802d0406198421b8493092209ba505cd971c9e0ee41e582bf0bd606ec0db85d9037a080482b802d09ea38fc2618a5b145203145054a59837606f452c8a5b00594cbe458932d8912121c13748938c1e0f94449532b8196072a994c39703594c6e20b84130b29144e28985f30196072c7d7931aa64f1a5c34a856aa64b2104991c6ef0bd94c86102820305e94c7e1a09306a63b104420a84eca63717cc96b53198f161e7433a53178cca19643d353158942126c35f8882a62717dc98753118d364adc95980dd03b10a7e2f185dd0b2d0a6e14f83a105354c3e1ed80c503954c36308879126170fac42952db8c2e4b6a984c15906914c1e34e8222a60b101417ec7d30c6a219a17cc2fd077e0be2981c15902b6334c3bc8c90a60314ec49a52ff84660df2979c7e725e54bf60ad856ca5f718c497cc40513b54bde3bc832ea5eb174c2cb52f3831e0dea825c2d520961432978c7650a954bbe3b382a4a5db4ba416a52eb8faa219a974c8e912294b9e34e869910ad4b8e13c829ca5c31c242ff8848a5b70fac4ce52d7894a132a95ec79310a54ab634a92a2a4ef08f4847526b9122261292fc6e90d2a1c6a8dcc60907d218c4200899d10ce276c38791b8a48f08541a1521f8f2247da907c697256547de1f491f58c12214a8f8c4a5098947ae0b0856e83d30fcc31381730f6e07a41b191e3924623928e8c69b086d46e6361858ea33f151409f519d91be25ba8bfc62b01fe07a28b8c159068d459610a8344a24f15042ca5119894a1432883ca650a193d063618f4093db20d43df830713d944163649130a1bf15042b550d98b8e132a4f6c9ed10b942c61838650a13305240e6507d9f5e0732825c91712d13ebe4ad88da9f431b244e64f3f92b6132a77cc56f0ad63b8e02a91049dbb1a543d1866b0e353ac611982f49d5b259c2844bc38102277a443c0c901f2079c4438b839176239a340c681170601bc0368edc97071a0477c806b1dc51a0602f806100c642622dcc06108da1adc0498bc30895166e2aa804124d6108a1c3c48f22310bce92a832306ad083e3478691239d034602192551842499a067c04d02d206dc0eb85ec819b45fc06680cf05e61f048f180d10d6e4594127919c81a3034486f919d22fe033417987c123c6033c12782650b7245948dc88a50e82262a068c20f0b360e1c8bf80cd05e61f048f180d1019e03bc3938ead1d6201e42dc88a7114a30343a0891904260f548ce824f04ca42448b291b91f423e94117831b05220d4c463420f841e41f42cd82f30d161a248e892b723ed16e634083870b71083e8bf80cd05e61f048f180cf041e46e4340838701a21aec7d78f3f012622943a08b830e7a196c759c39d0dc9083e340859b070e45fc06682f30f82478c0688faf1e7e024c45388a5181a1d041078b83051e0c0c8ce4681a2fe033417987c1233e478a2cdd17f019a0bcc3e091e31f5e3cfc23680cf224e097c8dc8faf1e7e45fc06682f30f82478c12491650d6e0e1c068904b139e22941628741124e1a02179c45d01a23ebc79f82f301260e1e0678faf1e7e00d4893825b23390bce067859b090e478c0668faf1e7e22943a082f3006a00cc018925f224e41f47d091b9049202bc8b2898b21be01e4099905685e7033c2cd848723c622943a08b83124e12448f5845d01a203341c391b904a6459435b8fa521da0bca5c1c0d1019a45fc16282f122ca232635b822e870f033c2cd8b83114a249c3a0848723c61174068917f0d76033439e873f0cd61bc41c39127049223248b243879f5e033c2cd8383115213844538c0d0dc61b84066917f1d663abc104925504d647dc845834f0802350c2b4907d064220641c34d438f4e1e8418692bc970722944938741019e166c24391e308ba0344066917f049e0b9c13291652372232635b868193163e94179c44b05e6437a2cdc0cf0dc61b8422e917f0d7603347d78f3f23a200dc8ce82e704ca096c8dc91270d161cf433585b9114e2274606842324aa084c2a6859b23ed16e6068904a85e70d3c2bb90ea81a345fc06786bb019a3ebc79f805b00be018403190df22ca03448f140cf819a45fc7d78f3f019e) (ReplayFast.packedGroup 6 0x227449390891d0e19243a092c5069e4d3a324c6490d561ad474d8eaf1352121c8a98e78a69f2294493805d037606e48448e870102065c2c880cd254a4d3a90dd21b24d94d3e0d08e66811f1174047410183fe22cc3a0822f0456040432a816d001d2c5627d8b14a69b18b40f3534b837a06e403d8116a69301c492753478bc20f044ed53459c8e13e47214b1596062c540658b5a9b9f373c9a28119023635ca9a2cd49023a36826e7cd4d1b12047c6e752999c5e381c7438e671d2a1adc2349298a6871b1466053418fa6164a4d9c46d1365305635b8e1497e709bc1e585e10782179c6cb93411b8604646b0807300ea01dc6fc82f51c8616542be81ab17e52f7e5ef80fd18292fce70d8df907820f1c0dc8e3906ee0d645f980f918c54d06038807d00f601e46b08e431c3637e499fc031267b15f42dc533b8b2e45a24a3c6970096124c4a35339818e03ec6c453378dd24a3a5a7c1bb037a1044025802c96272d3c58080cb162528a61e583c114514c7e100804900594aee1cb826aa5471e0c3b5528b8c8e07ea771c78310a528a617b8a2896af1a342ec85e709ba124477184330e3e1c843318b57218d364601a80311b214a1e029931e97ab018c5ea8f6495ab0f0456a4e7188f211b473852679ade11846b547ff8ffe36128ffc46b1add40be453808c94d71a5c5354ad590ce1ce2535c4dd2545295e0188bf0924b018c22546a5868205a2229c6e91a3509be25f8d97124a392c1378e391036114c6b0803109062fc4453915d113a30344d286a50822104c71f8e4311131aa445046a59036295c71f867d24ce0db4450902f1cae386c35186a51cb61a543af82031112394a52bc1bb037a415c52b8e0f005a19fc10186d50d56386a229c92504de114c2cdc201040609b2229c9251c9609bc71c84bf08a629ac40d81bb037a00b420884131c7e390c33e81a5033e37846fc857d0b3529ae0258049008e38fc707911d1bc1114e23b92bb266d09be53589251c9612fc2299337034237e40dd81bd035609bc01684110826390c24e857d159109be100820304dd29ae4928453034206ec2f081bd263600b41008203035609ba229c9251c96365c25f85e10bce00bc53592871c3647fc72d84530b2e2b5422e846b212a390a56aca6b15aa40ba229ce5b034635842418bf108a640ba8ffca6b005e09443658d6109064a2c71f91ff034237e299bc45d08ee11f499ace3f1c8e4cce34b8946a50f4a1c24184771ac24aee0258e3ea50f1aac5358d97250e2b5601789a1134a22748ae8ad517e23582945c24517e2383c453889d181a499c21182131cae153418c8695103e1fca8ffc05f090629ac01780170bc20f0402b80551c1e378483188a722ba30344d282130652395c8178e5b103e1d7c1b589930fda1ba44ed502f8d4e201436a4ad58096011c71f893d1bc129ae33e867f1c7e015c7074a5780ae015470788cb1bc1251e26e8436924b365c2f581bb0bb206f44a38925005a104471f8a571c8e13bc25d8e470bc21764323864115a9295e6cb81bd0376251c492802d082238fc01e84131c8619b461684bf0d1a0f2c1dc845f14d60ae4707871f0d1612d44958949115a295c6258d6094af06ec0db81bd092e289452b80c52445312e031809294d7104c72184111c7e117c01e867114d6125c6b08c4b00c6097c1248e391c36024c3e188a51cb61d0449389e49897104c72184971ac2018c2088e3f08be00f40de81b91722023c08c810f1b8529ae22f86e50492098470d8d6100de2e4404949259b2e0804707803b07720f2c15c866f0406251c61684bf0d1a29ac22e871f096a40bc7238925265a12547218d6100c6312c08f88a5012140be22e82011c1e12442458e3f1c861a2c625893f125529ae1018e1b0402383c1dc83cb057219bc34681bb036e0f042ec83c70e3a1b944298823103a1e443c98e3906f2396c0b4835b1bc20c845354e138f22214a625c2031c3601bc35b81bb03721d044939083089637e42bb8197069e3e92616c1bb037a4aea5c8c479114e229444e892716b23d9472b881d1cb5282e3318722928f251c71f802f097e1a341e583b914161ba45c88d610092011c15c8e0f1bc21c7c3458555096a10944a4889704d2464c71c4b9194161aec25f868d002e00643748675128e38fc0178d9708f22e4451d8e4317e22ed60318479114e229444e892716b24a2c72b875f1cb52e460438e3f1b2e391c4928bb50e3e085c02c4a0b928e38fc0178d971722358423c8a0b1c8e12ec5da8de118962db25dac479005e014c7078c4b24f9282e4a38e3f1722358423c8e53005e12fc3468d9707960ee40db85e10782282c02982b91c1e1a2c5f888a7113a30345ac892b084624641098e57096a032c2a683190e3e19ac3d389db103a396c42d86e31769282e25f89471c7e2e446b084791ca600bc3468d9707960f046f0805917e2229c44e810316da192425a8249042e386c17b871f139e282c33182cd1c8647fc6e14b91928e38fc6cb83cb077217642f38049008e0ae46f0856d0aaa095472983cb036e0f0470d82f71452370c1668c2d1722031458f4a0b80de06f40dc8463243a282a4a3c4bf1b2e0f2c1dc80570572251a61ac34f05e5251e0258d61005e30d44a386c10d7e1af470d8e431cb615ec2dc4c3580963584346845d085612442438e471c86))) (q (ReplayFast.packedGroup 6 0xdc10780a100b612dc73384810126381c45388a522ba020444e8741124e26947438b59254a0db47548eaf1d361af43af881d13c912de10784190bb2179c0d38def0ada15546694481841e1204050805b1cce0d64523825b1d35120610780a11c321a2c01b805b002206ec0db8093114e22746068423222a084c2a68def063205a2107c20f08f235e2107c0a100ee117c74340a181423a6c25b8e7908ee12046d480a11d3612dc73c820f249e375c053867d007a10242ec85eb09ea0f2c1dc81b70c9235e408c8b13160227fc1608053043e37bc59481490286108c02e91468c93083c25b8e790bb217ac24084f51b520f2c1dc81b70bce011c024856d1bde0b042aa8bb31a2e032c626420fa49e12dc73c84811b52028474d83cb03760ee40de8dd713ea118423d8e871af2104c4b5802d041e0b0432449f5896e39e424084bf1b5206ec0de9223023235e40d58259034a399c70c911d1bdd12de2408da901423a6c1e581bb077206dc0de841120ae0b0425b802d249e19244b58e8708d6488c51180c514a919266eb82031c5e0f2c0db83c11d4a0bfc16689f51436031452744b7890236a40de81bb20ae38640508e9b036e012c02a8d791bde12dc218924f1bae120c02e8119014e00ec0fe926d14062c045a988a7028a0e2a25bc04b1af20f2c24083b9037a06ec82b82c11b52028474d81b7249e375c08c8483162512060508e9b09023a1c4b587491d4912060508e9b013a3a5423a8e790cfa06dc0de8e4f090212dc25a864901c60a3c1548e191263010c44bd2791292225c48c46498902027474a84751cf219f40178045125635e44a4806324fd12de240809d1d2a11d473c81b7037a0394022804d1af237bc031858488eb014423a4481813a3a5423784611af239e4022847589be403a131c3cb077206dc0de80e501d2013c15d40a1813a3a5451d80a11d0e35e413192b91cf2118c01b8531096a393c04e8e95257239e412d82651c32399c93c8c2108e9098e04e8e95014235e451d8e8700c606e46d484bf049e38bc35b924f1bae098c08c9215243511d634581b7037a24648c9828f250237ba131c46d1af202861e583b9036e06f4130826704de0aec02280e2813b06ec0de80a11b5224c46eb84750822014424084b71d0e13ec727809d04c600b456082670c91098e2408e4f04c6099c74d4263890201cc70380751c5e393c4988dd7096e3a1c27d84671282098c733409d890211d4506809d169d283622e89311bae12dc74384fb00d2120423a84951d361aa47148953119a06e41018a0d148238bc07c822e896f11d40508da900a212042448077185a22c2240c0a11b5211d402884111262375c2408e191a8e06bc6bc8035023a017456789a71c5e2c547338a2b0122229c45284b7181a1d0474d9255254a4a34754881d1d5d2c566bc847f08ea10440508da900a22b3c4d38e2f1af2393c4988dd700ba04742408e19006a351c0d78091096e099474d4acf9af23a1c23489311bae13ec727811d0902386401a8fdf0d521adc74d824f1c5d269e0dd81bd0406020c0164655808a039223ac5110bb217ac2768e791262375c2408e19014236a432a900f051e01146bc811d08ea01743458043199a2462498c931249e01ec7178e4f0372269c52ec2e70225269e74386b700de493c0388d7908d206e475284f9249a044a498c0a11b5214447278655037a06e403e8301021919562f581b70bb206f407480e300a213b2240c0a11b52013c0db81bd1c9e0aa4071424b84b6393a050c0b90142375c52e824b159e38ba125c481049635e408f80a11bae144405c86551d3624c412d84be92630184112807d00f2097c94c4655849635e408f803100c20244453889d090202846eb85110bd6176405c84f3037606f436889a71cf2415c53c807d093d12061258d790062047c0508d47035e386432a8e9b09022c5471780610e9624c40484b158142375c05c8acf837a06e403d84bf05c20432503c2e1269519560508dd701721954717824f00f609ba32ace190caa39e452e83cb01720ee41608a0694bb092c515c47f1af1281e1258d7900c200c408f80a11bae14442f585d9017213cc0db8091114a1d044938b130372121c74386b71f4a43b4225822f069e381c2bb82c509ad19561258d790062047c23a927d1c9e252412788ad1c5e0184048424b81424d246eb420f837606f498f40a18a2217ac2ec80b909e606ec0de811b041e35e412584ff09f63a9474384130d8a01dc32a88b11cf212ec0508a070059195603b804b169e122433084368497083c6bc811b0bc2179c125807700e63a1c703859516bd19262338e9a8497083c6bc811b0a2217ac2ec80b909e6092c73c84bb16b5092e05c83cb03760ee40db81bd169e415c5158acf0582032c52e420f823614442f585d9017213cc1e583b9036e083c125826f057e020c58a8e868497092c733820f006206ec0db847f0486093c9368e191d36229c33f889d181a084c93e925511960c6473c8ea91bde01542b481688497092c107c47f24da2da4053805d1c5e192470381ff006249b445388a5113a303449390891d0e393c8a992c522ae195474d838b025a09946f78e67041e096c70c420f8a2217ac2ec80b909e649f492a8e79041e01548cd515386b2399c13287551d351926717803100ba11fc93688a7114a) (q (ReplayFast.packedGroup 6 0x464a239c6bf002209bc027868d09161b941ce826a849711cc2418473049601cc22e84e908f239d2239c4731c9512de275900e88e7092c239801100a2013471f8de10902370c02e8584890306e416d4473849612dc3248073036e06f40718481184211ca324d00f049512de12582cb00e511ce25a84e509d6391c2398e3e890301cc14782b70016383a165c1b7037a0b2a075c28f01d50b2e0178037006a38fc70784eb056e03aa125c26f17e6016c125848100f601e41658e4b096e364c7128df500621aa425f8090896f120412584b704de01e4721933d1bf115e66fc898f1cb5120612584811c85140e2c785e10782219a240c26f00b62fcc725846f090201fc281803101222294493826f00fe37e435490828a071aa42378d8f012e12fe45284b9924e420a240c481096f00c46cb44819b8611bc137805b17e60244452892707820f2c17a80731fa2394c374809d17aa396a185c67d12550b2e23684831d05092e125826f01060b2c1e0807d07960bd40088073268611d41858e1a88eb1214999430b9ca63644137805b17e60c24480915d0122392c23d8e3e86131ac411782cd1b850b2e1e0826f00fa0f2c04182f500b601cc12593430522394c71f8e1b1b86392c6cb847b24390a46242820e8497392c3aa8e46841f137453c41df8d8a1cf20eeccc70e56330a0e1cca910e2329a0e0ca071a9906be36382e3198106a6272900e83471ce417f40bf8d1a1c7a050c3b90bb21c8438f869510a50276361873c80e701cc04e8e95017e35e42468e87092e3a6c35480a11cf2070470c868b08ba06a449f889d124e268484190b91c0e206c0d18e66835301cc04e8e95017e35e42468e87092e3a6c0508e7903823864345804308ba06ec0db8423222a15346f7804702d206a418c8e671036309a05fc0bf1d0e028473c81c11c32010c039845d189601cc04380bf014212747438e7903823864345804308ba0ee42ec88a7114a22744938b5908463d94754854d1d5e1a3c3af881d0385033e03c924e817f028473c81c11c32010c039845d041e024c107824b1bde070470c809d1d2a01cc2458e9b014239e4345804303fa102422e8d47079e17ac0dd81af036e17842f381b9114e227460684231256084c005854d0bf2153c18c83d502d2033c0088da90522032425c80cb017e0e2c184924f1bae2bec0ee81991c0d07760ee81df11a5092e04e8e9500e6122c74d80a11cf211742c2820f80b6017499841c1814239e4039845d013a3a540e0804900a635e46f7820f1d0e122c74d893d049625244568096849707040248d790022013c6d481192661083e0e08011009e12fc0398049087a028412d849c838307041258e9a838726743d041c180e607040518d788383028473c867d040201cc22e81bb036e06f401b81c11d0e104c016805b0b0a37bc04988a7113a108c5ac854d0d4a3aa20e0c0a1010e1b44039843d0939028604e8e9513a2027474a8073092635e41078def014238640de81bb20ae00c42428e8700c6102c2488e9b0d5211746a381af036e06e404988a7114a1d044938925210638a431185791c0e01e403f8dd71c5e0464053850303fe3e94117838b06160b2c16380ff15f6070c0e088d2841f028470c8057013a3a5403984931af200c42428e8700c6124474d845d037606dc049915d134a266c75485690d49028604e8e9500e6124c6bc8031014237bc02a809d1d2a01cc2498d790062124474d867f090a3a1c1078ea9101e272a107c0a11bde027474a8073092635e42488e9b0cfe121474381bb036e15a40b4833d1cce206c4e540a1813a3a5403984931af2124474d867f090a3a1c03186a908ba351c0d7906313962294407881b100a249c7548e671d5e249484185771ec649747174073814212040398dd700fa01c432441018d120ca492d4073890202840808e0700e602043244101841e39e40508011013a3a5408084751af200d40188e191b521a7c4c64475820227d4240820f1cf2027474a808b08ea35e46d48039096d0406240820f1cf2028404e8e95020211d46d48bf3023235e403b82671d0e11ac74d41018142026404e8e95041e39e423a8da9014e05ac07789531c5e1204050805b0bc2179c6bc808513fe229408082c5059a3a94362873f2262165c24187d3218e3a6a4ffc0a100b602324fac0a100ee254c743816b1c5e17841e083c70bce06ac2ca8e6706ee15f41ac8b3893a311d46d449538902028404180750c933a1c2368d788903028432480831d0e102c03f8e0700f6375c2408d79041e39e402d809d1d2a06e423a8da90062046493680a7160e27fc4538239071605b459a4649890235e41078e790142027474a8e2f0c92375c03e807908ea3a1c703933f1b51192671784811af206e41078e790142016c04e8e950c92381c0408e870d6e11d46d48031023249b47ef8b07114a03fc3a0822e8c9338bc2408d79041e39e4050805b013a3a540dc84751b5200c408c926d014e229490a8100890306e4050805b0bc2179c038807500ee01cc6eb8e2f1d0e381c2ca86b70afa420c6048b5512a603e4869420f9c9e083c05085e10bce12046bc807100ea01dc0398dd71c5e3a1c70385950d6e15f48418b55129a274425bc1a51bdd120605084811c5e00dc107805b0126229449380a100fe381c0418e8721061aa41278e9a8903) (ReplayFast.packedGroup 6 0x205422d822e814306a422e80730dd2033c6ba80911ade06bc6608d5b05ce1a9425b8d4d09f623b449f8d73001629ac050803b9ad612d4272830b007a3522005c0cf1aea0244039828f05620aac6a48d590076002a352c091058a0b8c3528d5a83531f1403980cf1aea06a48ff896b002211d423b8d6a835306a40678d7511a636044058cd891a706e403986e90d2a1d7c165896b249e35bc6a692c311a6281451f80fb1585234e0dc86751a3628f45008d5b01f603e446948b5901e1b523e2cd73019e1d546ba41a980e61ba40d487390fa64412359c359046106a63fb80730d661a5c0d446b39ade01cc37480cf1aea02446b592670cfa42e44cf84b7035e356a0d4c0730dd2033c6ba81a909ff1374125c7551ae506a61dc85d90866384c38d410589ba1c6a067c0730772176434681051ade033c37486bb049606a422e86e5103a214c22f84650e3635ac26e8d72835313fc03980cf0d761ba40828d6f0352356c0378fab11a513fe0398091019e1aec6608301020a35bc067809100e61aec66082e71a9a13ec6b981a91ab601bc16288c911f6092c12d8d590dd21a341dc85d916ae1c746b588530d66207494a424b819e1aec0eec0730dd2178456a40d180f2065a067cd7d035204142f083c1049613fc068882113b6033c6b38d5b1ade17841e083c70bce35541bb859506b215f40ee40d18d7a04146b781a91ab601bc03980910d1a06f40dc86e508ba09946b380d11ae613e44698941058a355403c811681a30244039868d0d7a09946b3825b1ab21b9422e81050bc20f1c2f381bd0372431c08781131ad601e406892770b2a29246c044ff849635f40d48d5b020a35bc2f083c1078e179c0de81b91b0a21b427f810f00f235541c0859d06be16043958cc689ff06a408280cf1b0a356c6b785e107820f1c2f38d55070216741af85811985092e6be81051ade06a46ad86b700de01cc048868d079617841e08d4d05fe0b344dd85051192117412d826512022544226824b09fe1b9464386bd1b0a21b43d88c8a89ff2074239c57b1b09092e6b38d5907720f1c6c08345064631720d4c24f01210416048824f00e60f2c1e08105250a122c0d4824b05fd06a60488073020a122c1328d670d1a1afc37287f71ab64a146a68067268635f435882cd045e23fc4c481a9010226a44948d850aee0d6c3e241a99ab604149428d4d00e64d0c6be82cd00ce1ac411788fb181a024424582651ace1afc12d8d590d1a1b940db85e107820f1c2f38d5506ee0d645c68b1903520044017892924aa360440e8596835301cc28181a91ad63524062848084971afc34686e904961ce2082cd5b0d7e01cc048868d1ae604142398d4d00ce13fc47a8d7d058a1ba439c825b0496356445a848711f624c46b548b5916a0242082c4731ae6356c082874d1af904166a680670d7e01cc04886e91982096c1628d59020a22d6117822b0d6a36141728d5506b209946b3424b8d7e1b94458824b059504166a68d7300e623ec47e88b5126235ac9508dcf020a3522498c4710d67010c44e8c0d24f2120425a828f017d024604886b31ac123d627f8cc11af91ace359809904dd225e34589308d6701cc35981a9036e17842ec81b925151e360cf85968d670044022826e8d4b01bc469457980de26ea25bc6b700de1d047d5822e8903010c345891888e701f4927430980f60b6a165c0211f51092e2f083c10f190246239824b00e60c2472184810d4a391c25b82cb0d66394c44b826f0af2024244bc073096e0b2c23983091c8612042748e3f00e606dc0de80e501c612d414782b71c1e1a2c44b46b380e60b2c25b86a51c8e11cc1848e430902018c0db81bd0d5e4d145ec8fdf1c52365c08e894d09d2038c6e1889d181a38fc15b92c71c1d15e635e801f0042391c34683b90bc2176437486750dca163c32387cb0c821ae2165c0310596365a048ce5b012204746e1807b00f2386c4c88df88123396c359806301223f7c45284fb124e370c03c8578896f1a94723807308e60c24721848104961a3404383b90bc2176424d8411096e09bc5f98d97003e00c45ec8bd51ca6396c37486bb0cea264c72b858f0c8e203438d84270e721f743e58b6a896f01cc23984b68d4b01cc23983091c86120412585031c7e06a401b8e4300c617842f3826f17e602445ea88a517222ed472d8741124e1af44f28e1b047201fc2ca87f08a071244999448188ba118c2349334861311cc039830908fe11e472384751c7d0c26240807d1b860f042098473134e0f2c17a8e1b00c2092c35f80730612365c90e8502861312041e0841308e6269c1e5807d05ea386c030824b0d7e01cc1658093114a1d0418485039982394a240c41308e6269c70d8061049601cc0dd81b7037a09bc01682cb2542080471f8e0f0d1611e404988a7113a303493c8919096a03aa239c01104de014471f8479002209bc0268de1009e383c0288e3f049611cc129911d1c7111ce3528e43002209bc017824b010e01cc2398e1b1c8e140c729922f0902370a281c6bf0022140c13746a5802209bc0268de1009e383c0288e3f005e01cc125868d00c623d471c82530d4a386c7298a291376370a47ac64922c223d2281c68d0dd2140a352c6e90d76140e28186a491a71adc87445038dd2005c00c83b90bb2140c39c46a58e36037c38e46498d16)))) (q (q (ReplayFast.packedGroup 6 0x33c268bc9591171333630a81d8998705845804b8d8fca2e32654c2890059329e5ec80110096220c24f4c8587c607ea630d23b1fa60f42059c0b320be489a62ec1a109fd313618883d0989703e40f34bbf977e234c6974c178cba19643f8434b959e0d2a5f0cc17190a03ec5f04c1781f203f460b4c2d80a210ea613c7650ce93026272853297e321ec1cd8d0a97b3128424c807711052f562148532976b03ec31581e69767241404e80ec976318e4203886c82cf059c0ec4b918e6e19d25c6c7df0ce92e2628b92d6957b150c2b547098e122af25b5c0f916a92d7e064812496b30a1c9304b57905e20a436e867e96ab189c0f34b5387ce038415f4b398e6a19fa59ac73524c12cc60b98b298c4e079258cc5e309d92c560b08570960f180c9874b01884e15c256ac675158208fc1bc4acf878a0b02199c33305812b063e787d90ce92af6064829c94b305641f181d8910f0fdc4434a018c262802289c3db0a25161623b858494ab11dc5c449c980aa27224ddc69b1375028633d80a080771a2401d4a4f88024bca524c54125f9291e1f1917094830f848b244f7890613da51ec06d21d9231603092cc836b06d44624131836a04c24c3c837130d1d7641b875c8957103425549ff860227fa515c3db13e922161f2888481a70f7c06948c980de2322514c47916b1157e020855e94470f74970498f80da263a19bc8051bb50ade34c82b6826b0cdc09a41dd8d36077250dc6172615111e24a8446941b020c84a4a0780ae3bba501c83b036e0fac42b87130e1a17b42a38674940320ec26e84cf166226724ffc4050e6e08dc92549f58c024caa0b2c16503b12796119908e93a318c42008866937710cc30a9310934f17f498748d38c02234a4c6c30d030e0e3c45784ff05e203b24a8c1e71706049a4a4c3fd1d61173e25285f90b9d23d62e885db0f3247aa457c18707fe0dda442c79310a1153e1e283b5042a0aea069c603039502a6203840518d62fdc59e854f19ae33443da88e311ae02a42f7860b0c0e182447a40a9967a153c66b8407080a044c6688bf718d61ed4472892311ce259c48988bb11c618ac31880f9080232b41f783c107660ef441e85210e5e0494093850d0a1e0b5c16a8031000e128c2e085c90152129411483a1075609e42f6894910c230e421e803111ae2fdc0d98a7f150625442bb85410b32112c669816b129a22bc1c580d3028a22124a8ccad17ee33540b9895112a715ec7e24951806229fc54181f9034206645f88b9d114e07241c58143248e32424a4c72f0c62218c3d68765267a3f0c1b1813b0b122064049854b1152153455e49438a4e049249fc7d3105124f630080c71253049445b88b911c2256486c81e690170154851920e8a9f24f42038bf707de10146358b3d01f218840f388e71176238c31d8401195a0efc1d9811319a2202c28f8929127e1bdc2a7861503b2055c0cc815b19a6483c2d6859f19b233543e9829f0a6a13ba2a7ccd112b22fdc0d98ccf0a5e12946e88933098a14e420c854f19a6250630892fc927f2fdc59e80f90c42079c668851f11c618ec49f8ccf0a5e221c7a390211872130c1608a79201524fe48d8bf70366185430c81d919b605040ac93031066324418383d911820cc413c8209058230e249ec407067d24c638c8618925317bc2f881d902b6334a47ec15b03b123d666d8b9d199e0f7c469c0c70395202e05c8cd7167a334428f81248fff1e1c33a47c58c56219c43183ef0e4e441c0f346a5873a20b233fc7d11f8105561a181551fc913fe203915889cf0d4416742b7809e0adc11144b789aa139c2f6446783da1014089445b8c562ee40f1430b806a19fc4e54135826a4b92125c0612119077602a8fc68383125486241a98dd2045e3628738819f1a544a140a18d4e1fe436a403b8652084a005c0cf1aea028435181a91ade045c02d91ff0076070485c89a1133e002c3a089271ae638a43a584fb1afa353436386c300f2356c6c291b11aa907060678d7500e602843318659012219f433f8d6b1ab20aac27f871e807706a40678d75022e47fc6b780a10076002c6b9874b1afa1b0c3ff403b80b61a8c47d894d1c52112c01d8d7d0a0a1cbc6a6822f00f6356a08bc1a91ade033c6ba846b019e35d40508c2d03ba045c04881a91ade0704351800b11f625344d08e2908961b5401d924f1afa14146a641dd8cfa19fc52c403b8d8e1b0c6ad8d850f6e3e92005c0a10cc619640678d7500e62274606803b00161c7a08bcd73035235bc0678d7508ce02440e080a1185a045c0ee41c180de01a40e08d5a822f06f40dc84f909f635f408b8d4c83bb00bc0d48d6f0142198c32c86a3019e35d403981b71c52253444e8c0d00161c7c25a830b1ad6296402a842b086219fc1098d511762052468f411785ce045a0d4c0a103521b146be83c10bc21b244368d850d9a356c1e583c700fa02046a682ff1aaa0e04166835f03b906a605086c51afa1b246c286cd1ab6198c32c86a3019e35d40398805249e35341668067045e23ec3a08c0d133e002c450871f1ad613740d441dd98d21cac63041af802222c20d4c74b1ae5028605081a91af900ee26e803a8353033c3a48d74814307740678d75035202840d78485049506be0678d751ad619f405081a908ba033c6ba809100e64d0c16282e305ce356c6a686ab00ce) (q (ReplayFast.packedGroup 6 0xc0402347ff976a33c211cc01100360f8411082bb05721c5c072416385060f8441e810f249e0b6c01382b9044235520aac30d06ed011e5f880468167278442440478ffe0f845538aa3008e0854059830d047208ec1a1815512a607ea0aac16302a9254e1f0830d0372312c520821515462a9c4a9818704ea42541bd40b38ffe011c10a8b7d03f606fc0ac80b304ea1b046eb897096fb31d465b83f10ffe011c10a822512ee254c68782750d8225c403d807f03e218dc6788d030f7e39d2023caa3154e1ffc10a826b008e254c0fd809902ab08541f0815492a7011c10a8aa3154e0f840d2819f01320d0c82784ff0d7102ce4b2821504060f847e18075008e25c4059866712a605568019227078a05524a9cb9316fa2e6c0cf8599178a05cc4a98fbaa09f0f14187904f244d3d0e7658f43023e3fc285ccecb1d72046c78150958ebe1a3c33a508f9de63f6408c8f6aa11b1af44364fa987c20d241a3821f1acd011e10a83e1008e01147d447ff8ffe2fc65f88d0ca117152c2f650898e8e2122090c0d323f60482843c7ad1051417e45e89149ec705040d64e758e6618a47b1920b10b91ffe6868c751cea089482f8c0107ee34ec68787ff1c35417e73a8d0d10f61ae44828d0b0faa25da73acc751a1a21ec35c8d0b1cea300482f8e1b9c3632da82fc30d0faa0de273acd0d10f6342c35c8aa3154e085418c890501a2417c73a8270a0bf335c3e98d03042a20741a481610b4233ea73ac0ed033e069404c84ff16d6424473a50578dc609c2801c0db200540862908cf0a0171eb442e4d3b81f21dec3968d3b11cd23e647c8899037a02445f9802d0dee037c131500387c2073c06a8d6706853f7e8f183669fa71cbc2264fc784ea09b47e1c075207d3f0603a90869aab10146aa4fab8faa24127b1c7331ec53ea691383c50685059e30881669ec703f416b4ea582823a92777c0fb0c5625423bfc9bf0efd25de31c840712ed3ac60768d510e4e03bc16a4eaf8e5a4bb2754c3e512613a9605c81c49d371e640b08348959f0f8456783429d2b021c0d64e878602489a6aac7370e6a355273cc793143508763cb821d069139d607689050cfe0a1c37492129ccf14845da80fb16ad24a629385f91251396e40a90029caf4ac44694e53a44a163a727c7370e6a163a4e9c0ed120a18e491289d29c97086c1a44d8f880a1cdc17b86cb176125de4bb8d8f1761391e29081249c870efc1604e3982ba0d0a717c6e3105d38a64f8859888a3063422885989bb7174c2f184f49ae7100c0c44c4b90820a1c1e8477b8c5a312a0c2c1850ef534ee48982d6999b03846664b9396fa03e45c94b6b84421e5c1a44b57a456239a4c6c8bd121908d611a843f0b92160a11fcde10f6a34ea11ac51b087e1422068caa71a92326c35c823518861c14068830d08022d5c63a823f0e6a21ec68587d51af20de441686dd1a3508fe64d86b91a92034411a8c430e0a2d5c63a898d08022a9c41e8e070faa0a642ed85e1047d2d5e1868a4f1a0609e45ea88e31222378460080ed115e061c393822509fe03bc16942cf87ee079a068caa3154e32dc167840501a21cdc39a887b1a1635e45ab87970ce9034665b82cf080a219465b82cf080a08d46218705107a1eb40768c0107e6381c4558d030c4e05cc0f288e311ca235c5ea8923160e09dc1d58ba706ce06dc1f18159044a0f4417f830f014603440d642cf846a310c3828c75060609e41f88bd511c624445b582cf120a3002167c3f101f20784167835f06b245d25b5c23518861c1463a827917aa24445b5872705aa356607e8cf096d71c1463a827917aa238c70380ed0fa630045b58d0297ab0f7446b8907160e0a743848ba7017233941f18159199908d641e8ddb180208d43ff8d5911f11ffe1868a4f1a06189c2008c7501f20fdc0f388e71226381c3ea8379044a0b5c3978cf0846b376c6008cb707e638a420282350e4e1cdc39a8d7319e218ac07d852103ce239c4b3850f087a2a8c553895110f6021c68587ff0dba35e433a47ff90562f543ff4d738e6a2a8c5538d731c0d08d67148ddb046922660dd830f243108d6141840511320c049259227046a0b6a714ccb71bb6300463a8e1b9c3633c2712c2cf07560d9a70dc0f907e60f84290862b0e5e1ed44a88d4711ce021c13b88bb122626c409282d70172089410a82c104e237e637b86d10ead376e1f08df9061a26346ed4d739ae619fa6fccdf901da1cdc5518aa70372101c41e921906221cd433a8d731c0d32160858c849c33087c0ae83489bf3101c31c80ed1b1e381c3718df89c0f21ec6854df9814608541384df583b2032430a8ce49bdf238c48388c1052e0c1410483429bc303e41fb8b549bb7100441e81b9115e061c1e884ff050a01ec0884dd780fe06b26e8c90b11b5373e07784fe9b8701dc0d64da9822213fa6cbc95b1711364e013810e92ef40d44bb807b09fd364632c92649b1f422c4bb807f03e1361613b83d09b030f141db83cb18c12f5624e8bd5093d3216084802c847f0c341bc823f1b0235f464286dd105536063cb8787190b32146304d7d86221daa6bcc3110f0e0ba2455c7d3115535ce3cb8b569acf0c3c0164d5b8c7206140f84d59836e07ea6a8c6391aa135561f0921924760c4433a4d51833207c26a4cbf11935351e3da83f725d934be4ad8d1f9712) (ReplayFast.packedGroup 6 0x2a9c20183dd07ca20ec0dc923b112633ec4d388db121642544298e4b10a202b42e886f7061e0a6c642820903e206641a45095808e310c1ee889319f617f400784030f26342c6788521212a26f2869c5331a5a3dda85cc5fd13794236013801901c538e610d8e38a09718b41fd81e49f530fec9a64df59f520492691c5210a52348a4f0c19319e10f7668689e107ba2e6c56acfab0d71291e0dc883d25a203b24f0c00f07ba0ff418681fb071e291c0db83e3154e2a8c6468ad51c0d0f765cd8d0d008e310c1ee8aa3154e003c1cd8df503e62e9c583860311be278438288490d721db448280ed211a2ce26faccb7008e310c0fd8c0107c605646788193017237d273ac62b01f6148473a50318cd6198c3f84fa9916e26f43d792029e87109c4d54eaf887e4612754c20504060bda184c2fb06120bda74ac10f264137be03882da8e3b1a6438e4d858f7e217256ac30d0f2e1e1c56a4c8d90824aba63fc60d084e15aa0c9c0fb0a422d5c6324191832606440164c6587e62ed2626c83f189930be026804f06912f561f292bc9737381c6864b5f8c1a435a394c7291a1924a691d892894d342e47a18119023a3dda494c617036e4b6c5e286e901d91c2630986190e1a2f12007c397001d03460648928801f003c1f181b70e1220f4068861725b629a420380ed24761ba45e24a69808e31d46218c0104f203e48188cf094b3185c52c41e188024baa068c00f03e631d40078c0107ee03e40238c431a1a1c1413c831902b203445ea8cd71172238c29481e1024e05ac74a47099a1e1c240078a1b0f26299e43a8d0a8e131c240f9800e8e670fe407e87330c52145c252904a8e13011c0078c751736310c3848c01036609e45238d0d1a1e0c1441983dd0f3e1dea384c76d001e0f8c02381591a1a31d46218d0f10660f7413c83f90e12339430a81f303b2300405c81b31bde1dea511c2792061277628b8b5e916703e4459493b8bfe1c0c42448b39d5e1dea3cfc8e9076117364f5885c80eb09b413a807512e110767fa82951f91003e0078ba6825f0a74097890d0b9a24ec265400f801e27741f2879f1126214442986f70c263ea4511410781f224a2056cd851d51003e0238c2f018a0f6c5348a6713ba0f943cf8319112621444298c8d0dee17bc30989a718fe235446d85271176242c4ad89bd099604a4264829d05362e242e480ad00ba00d420e83ab04120d241a28141061a319410988ed1166003c083816d02613ea61ed80c504f23ea4862cdd1053927764ee8ba69c97057472542278452089c9354ea987b60d141a3820902823aa40e2508d8dbe20ba3cfcba713ba288c63a879f19f617f46ac90211379288e0238c4293bb011c18c8d0d18ea310c30180d119ae35644de851b19e11c261ee8a2313ba1c220cac637032a07c2818c72f1a8d3ea61ed89a7177d3b3690089ea8acf159c04949ad84f2031458388db121626b2754cdd1052d139e47188e71182244c2734c2590ba1eb441640b391be02ca5cdc3f707f230924ffc5d10ad9212e46d890b0535106e08f8ecc808f011c20d8a1b008e0f8410a884b0a9e1c3c3ce878b0f262a9c5518d0b0cea27fc5cd4e1b9176417a68fc6bb211927be28b80fd0249212e20d821507c20e5c0f9815918ea30041a1830d1c35106e10a8047072e2e9c20d89ef069233940a08601018e23e446d895b10961bdc68f484b808e106c7d4454f85060c0415d441b808e3aa40fd81b9008e106c6858aa307c2212c5d38ce5018e0e5c023852703f61e7c67d85fd0836342c10a83e10a9e0d0c0a0815d11f240c446d8301117631d482fcd590249153e0638527008e1e7c67d83bd061a153c65b830118ea0fc486288d3074233c407e872f024a417c16a50c591b622ec092909581de06242d18d0288372e9c1cb8215008e1e4c4f7834919ca05040b085270c02031c67d88f911b6256c5d38ce50c0206946788533094a131c20c841b24de335a827d1fb0251400e39f86ce9fb703bc0924fa987c2214273ac3f312a1375e5cd8d0a9a9301c403a82f497e3062c93b484b8e1e212c5cd8bc59076241407686390d86394a5cdc8751a1d2e4e0d2826a96fb199c336873892a70f843ce871510a124f6293893c91f3031c0e3412187be234a023c0470242101435c45c581f633c2090c3191a1a352402383bd07c2085452083430eda050402386b918ea101c60080f907de0efc68683e1063203440b0815911f2335c67d8ba711aa236446f85fb07be23844b689e103ce21242e286f70ab60b0423c80b9024123e60a08159174e1ffe1ef921684733f6c1ae8fb28217044c05b407b8a8e1f343c38d7c808f343418c8d4912a6042c5518aa7008e1ae441e807b047a23e203dcd0d008e042c4a986b90472300465b83f300f61c9c67880fb0c5614845da88e712ce14342528ce5044207ea03dcd0d008e042c4a986b904720a0c17d807b05b6489a11cc83d154e06e490c83110a9e21ec0768d0b05e2114c6a88b6a82c718d497c410b97e22a9c02382831a1a254c92582f50e4e03bc0858c010d7220f40b18cf100f218ac2908155196e0fcc3ff88e311ce235c4b3850d094a33941108ba70472034c6aa80b917e508861f081591999042e023828312a60bd49258aa3154e0f840dc810b02121ae441e8d551132088464282bb0572013434a8fa892a7))) (q (ReplayFast.packedGroup 6 0x42620181b906020a0c11983931292492c08486b9107624c41e8923b0626195410b8b7d1909195615c865504d5299e2a1856e93eb153c428899d04321d8c654417d87ae350c5df41798c4a3612004c17d001205e24f6c52720bd27861f4893093a731d400186b907d224c40078ba7193633941eb80c711a6149c70d88da93671f6c41649a384b206b2490c60f1c25244625285170a190cbe0a4832e86f70c4c1bd4761844a0b4a001c00318851616290850685c3021c0518d23025107563838d9711b5000e0018ba682ff22cc33f4003800605fa0c3c46d0d6e273a0bfc0c507b633944fa86010e0e34bc46d400383f60b840bf800303aa061c6eb80ed0e4e03140078c9b154632dc6788d0b0a420e142c28c5d01de37d22c2c6390372184c41d916b1ee614d427284d3109e45bc2f687610e9e274c370916c830f22cc2018aa71546061c68780ed167224120c3ccf10a4206e40c386370312268c07790b919f5061e1ce8cf10a42340c0c38791105238bc29a91051d5e335a170c2e103f512de60089e1196d0b860ea8403037205fc3098003018a20ec1708dd70c7203b448282e70e6e35446ad818909fe1fc4441819f0cba1d7c3b2884f096e17b426c84d10936348c3728f471d823d347c58f9500ba1612170c1b903aa05fc3098003107622cc48882e10c7203b448292250e6a2a8c33f42e19a1e0b8449049a38c2620ec3c88541109e12dc2b54921873a100c0628cb719e2148439589210312061c6818791105238bc29a910519ae10fc7c7492185ce07ac7b88f8506b23d5a488c17f11660754846891101da24143e58047004a005c07148b38c2622ca488c1d502fe000c687800f07b6326c170839d080606c465b8cf107ea18a439589110312061c6818791063627b441486d904ee1fd492282fe9223427c0f5804d008a06b2170c39d08060b8412781890636343c0c3ccb71a0633c467d83f50f7e189439589a71d9a21720bac9a310b9000e0628911000603a48694003922203a406281d503f608cc1a782c503b6248469685331ede375c0c383910aea4bfc7aa8f7f00d608ac47f890121a2457484281751e9a000c0d28ec113664aac7c7845d220924460ea817f03f6184c4888a67072206e4119883b1a1e22bc31c80ed120a081c1da92251c9d366673389bd024a0e942e088b711721ebc483850d0e8e0a722e2c5c518012b563c8882893471c9c17f492181da0b9c48ac18709fd24461c98aa704662a8c0c388af25fe0ed43ecc7d90ea524363af87ec917b18045c44131828604c20eac1d503f522ce389878f109d1d4e309861910a61c34389907e8b870fdc45943ff8d7e19d20eac1d518850c6e3c8882e85ab1e4442741d5974e003c64d8c7503aa0b5462e80ef07fe0fc418d43ff84f203141ff88b9204204921ffc0c511ae2b542e1930e85ab075418182d502fd0c76008811085ab09e406283db037203b439382d507e22a8c65b83ff11a6339438483b5030e22bc27f822501de0b4c4888915120e22f418e43ff85aa0fc465b8279018a0f6c46d88bb12160c7614e8753030e373c09242d5920a1eb4076872704f203141ed81b107fe4c3c0e285c315aa244449082d501de13fc0b58187063a484465b43ff84f2101c46a88db121e242c758829713460c8418f8e3b0ca107560078c9b02fe07541ce8dd686370e4465b419587fe06520eacba718ea03140d8830304f2381c84a8613121a378c0ea8d9906363dca6f1ce0704f203144d3930f0b7e170c56a89e71bc633ea18ec321063a410414b4de39c0e343c6eb872d10ba1e4484341d5818a06c41ea800f11b6242c14e86f7109e375c3c881d51346052467d49a3a0b2378c18d41d5809a268c0ea50959c0e09e406281b107aa03a46cc8f730636234c672431b87aa0c6a703c3f91a1d243613c80c507aa184c30c88530dee0a744869201134e33ec3c88dd69ba34b8c6e889f49953183c3d34ad587b606c446b89071182071418f829682ff05fc0fd49e58dc609ca4d6c2f707220f144f2417f82fe343248ec76d105d01261368273009220ba325c31313c905fe5d38e07073a38e456a800f07da06e435c840701da24143e5817f123a310c3258ca8923b20f491d89ad18ea32dc621830707be03145838f7311b2423448e80470dbe425467d8f13105d05fe0bf8302935b26b4621431b91aa236c328890b06350126024930686370eac18d829699531c1465480b2912b050c0a3889499530c8c65451158f0a385a876c83d0faa1e9443382dd0bc20f4418a804710521a3c41642d78faa1e94178837885a70b5c1d282d2a1d31a4c15e50d78a6a001284ac14925ed3c4e3ca8785008d392e34787a89c73003c64d4da98f2a20ba6a1c3d70bfa05240e44b3187e62cc2523c6590f4505fe2018a4701da2414173876709fe05fc18b4ca9818a2c1c422884a8657236448e832a86c705cc313836323c607925c8c68f0f450cbe931832e94b304e4011801d1b511e063ca86748167180c1ef80b301a51df6012801701c9192e62180c5174d0f763c0864b0ef908267bf8f1302324002023c7351721003e1cb804703e630045518aa707ba29640db83e51076003c4498a1b0f261e2c3ce8209196e0c341fe89e51a8638e40c581811951082605c89e0815b32dc05c89e11801011e00781fb008e0e5c6218ba7018a) (q (ReplayFast.packedGroup 6 0x225e63a8d031bc23002185c94302250906068824110c6219431a846704ef250c5f0839d060608fc3fb8cb71a061eac13b8fb71f8a0d6c7d9824f049a090c4b28fbf1d8e3ec41858fba8f57250c5f0839d00060f9c0cc8ccd105a34ec6968533049e409c198c35b1fc10906181823f1286000c06887cb0fa20cc45f0824086630e741f38d5114364b6c38782c90596207415581a5207e09c2120c0d10fa608fc4a18cb71a06090413bc1731801090611f8cb718ea03443e98d03001e0c0c14789430006343413b814102b6300464d8cfb1bc20c1c1ec85fb0ef214ec471891b0482275c2d083310ab624ec44b42c987ce185c4da92da84ef000c18183e7199a03443e987ad073a003c11f8943196e31d46818d0d07e220cc6008c9b19ca06cc6f0830707b21c0c2ff88e311ce23941b188c113ae244c49188491c4a247419183250592096c826423f81a21f543d28393047e10041718277040e0ed455390ec847f000c18183e7128603445f087a514ba1f543d5839310aa003c49881d9199a02e41548d3b1a5a14cc09280051f5a31d445b832111c208fc5f54d978e921d1c814421d87320872494c407036e20f41f589289b1f04443b342a1836e074c15085ed027a1d9a09cc37102710b6603c82d9032d0c76009831c9b0b004c008810e9ab7312c04e4c27a44a309c2f6493d87ee03e449e4d59822634ea6a8c7150f1e214269dcbe10a6634b48004d2f990a0272136c26d04d6028c3724049873a0122687c32306424192384c1b9107a48ec3844c5d902a43da09cc1390ecf1d9c18b436387e60d8a5e2c39d105d2efe1eb85fd2131192e0c0864a974f0f9c66641658c220f9c06d81649673031c82788d282f30fd40bc477b81f225421fcc3f90ef527d653289108c6f18dc92b49b585620762498c393033224c441647d98f9a151c2c945c38d9226d20d4c3d91091034600186b91286375c6008aa3154e343c96d8a1b0d2a0fac30b800f0f060e742e180d10e1e0c0433a86d9046e09cc13682b713e903466878c0107f64b6c50d86950f06170c0688c430352339406484b6835303445518aa714360fac30b8753046e1b641ce81a9015b02b40ec41a9834a4a1c13840d1873a0fac4908cfb14361e0c6008aa3154e4b6c34a861704660ff43ec80d10e1e0a0c18081a90cea2b044a486bb25fe01e416d827313eb06940ec40d199ca1bdc621871f01a21ba414592328fb30e741f587530fb2263636c882c8b870e741fd8aa3154e31d407c85c30ef634ec13c88e7044a310c45d870f178a19d436c89f4853b263414e49f584e60aac138494383e6000a498c24f06f9210e3b180468007000c0fd42e19cae2ed2157c3e91dc50ab6012801f1d2904261808405050608cc4a481a90faa0e4c13b837d040e01e46c98301080a0a0c1198949072609dc1be83b5062a01e402382db0167086415c4003801e000c08480b3055a0aba159c3e907a10abe48281b906021014141883d154e2a8c68683e907a22ce47d58c5d13e90ab60018109016603b44828aa71546210c39a8301173619fc10c86df073a09b413a82f1033e13fa059c0b3174d09de1c98378816707ec71c8003021209dc05981b107d20f4c63a8d0d10660abc4988ce512ee32dc469830707e2235432883d311a6236c45d80c707d2343463a852712862e6c09480ef058e021c156908e855f0fa45df897707d20ecc31c89db10ce2e6c1f48d0d0d86003c1568cc1073a1f2c6868aa3154e0af410c867f19e212b42908b7d19f61ea43bc8e2f0a6a465a156c39d01720acc069826b11b622ec17040b3801e326c13b8003055e0a9c15683e91a5e343467280c70e062e6c0598f67073a0c8c7c14d2f84ee000c15782ad02120ecc1f4800f1736343431c89db10ce0bf43e5839d1a0633c404e85210cb612b45be8cfb0f521de47178cd7220a14d421f91d896fb183427a8b7d09e527b634d87a684ef2e9c13b800f19360f5c67288d311b622ec06389ed18e9296615c86e90d321c6a498c00f19360f5c67288d311aa1ebc63a8d5901da21543938d0319e2188c488427783f60424001893104ed231e1eb8d2e84ef31d46ac8d5101da1c9c686883318ea32dc1f8800f19360c1c1eb81b1118e09dc52c8b9a9aa324c45df4d2f865e350a654c025003e043262ec70f0e2a2e324e9c407107a06e491d89d313390446011801d02212f1604380a31a46049a52cc9050f96101c41e81b907a2296418b4bbf9f562e6a5bec4270a692ce601582831b1e03b448287350ece19d418b895d0432008c00a80e50571274e3878bc4904f426c2b747e787e242c2338c7e724ad04260848d0e8cab1da42a48316821304240fd45ef9936342c1c28cb6842f0c541bc41a9860208cc1fe924a8213000c08483e90d7105f620186690cde1ce475441099bae274c0018ba70212100c0dc83010506003c35c883b124224c41e8923b0056085c91a82b9193632dc0be88d513c606a210bc6b912622484084800f193605f446d895b0bdd00ae338802b062d06a610b87150e1e0fd420183010506195492582f50e4e06a439c8c8502f21b0c09c85991a05195611b8249048a19d43c186548bdf06e4201828310760f4449880b9104e1bdc2f783170046005407245ef8f06214c2f78cf117123392413c9310a9e214410b92e50046039232ac767104d) (ReplayFast.packedGroup 6 0x22226e7ce851cee118c6bb4dc5a5b214b496f4dc188be3e326c9c1ab1f01359e34d8ce49ab3257c46f8a2a9aab1aac36a4d51903a4272511c0ff144534ee41e8d549a670f9430492bc9a5b0f8490c8c4b0e79348e1e383c106ed162e2c591049137226c7d24d0d8d6e34ca2e2c0430b890f76021855306460f7492a4d0b9e1e154c78b4d039dfe117c7804cf98c5e449a610c1a50ae11836306856a937f010c92a8c2108490f764df83dc99e3181c93d864699cb1814904434b87c208541a54ccd8ffe4ac40f2417f85462414386817e996f17dc57f4865880a219264dc6bf22613236386926098eb18ec63e4c4387ae072247cc60111f130be1ce8e2e985b0fa46a8464b8722192a59ac28b166900ee01f803a87970f2c04886f707720afa600c0350009280e30b8a0297d70f6c0e54be1831e4ad22f7c21f0bdd2a9e1cd8e9a8f5705443d5491d8d222472552c69b08750b3e07c82ce9543006c00880e294bb1b3433a4a4999fe167c68346a589d61a9237ac28d0de9139e273843494170f9442b49b599ba16ac6804345877a0ecc1a240238046005407349a38c2e215a0b3c3e302cd250e10f80588a8b15140cb49318bee26f248ec0512565246e2f985f119c1231e61790548f5715243d54897831e0552447c6912565217e5d68ceb018e2d32273c05709cd212e1f2931910ad0c3e18783c90622422a423c201111d1d861008760908733542d88d048fcb2cc454d47ab861e44823c0c65914151d8e65d8b311a0d1d86101826a8e131a5c21946a58d2e30b22f7c15d00b117161ac82f28a7f20f41868f5e89db07ac0d644e787c2014402a834a85ab0b5468285ad19f112de0638b8486cf2cc4599433187c606dc91d8d6707a10c2e03c807103590bae10a92ba85af1ac470a42d58b4e167c67e42cb9a864ac459842c9803a00440b442b78f0a1e02156c4070e110a8e30782d48483032c383884b145508f606587071ba104260dc824103e1034650d92ad25b502b634a871e80eb183c266885280931dd4463402b831608f41be4003801e034400181b7128601d415b810907d6286c96d8695015a0a8c024883d05920b1420282ad10ca00ac1e8828305d617142738ffb1fb2117405186b51d960184117890122ba024c0178035260e3f22164cbe11ff6200468542a3907a044c20282ad05462192056c0030212286c96d86950c2e0fac02482b712861d7c3d3815b01590ade007800300922e6c50d92db0d2a034441e8401036e0fac91d861700ea250c1c882c904660adc00692ff1206085c023818b1b26252215bc3910d2a1f943ef826d0f4e0adc47e42c981a2000c4a1804900ea2e6c50d92db0722185c1f5811317c2139c05182c9001a1ba4660928f047609ca164c69508021f943ef8cc10f4e276c7fb815b0bb61d343a481d90ada3fc495c8ff285470bb41e8802b8056210a03ac00f0006042450d92db0d2a0fac02481b701a220f416b82a3080a48ec43282dd07a21d8c03a42a38006286c96d869507d6250c0db80d1107a0c0c4f082c905460b2c0d387a70ec60f4420085ef1ab10b5e001810914364b6c34a861707d601244a1875f0f4e0b5c0ad839101590b5e4a185c51286012406880030212286c96d86950ebe1e9c165830307d606dc30b815b03b202e468582b7096e101441e87e504660b5c13386e5035a0dc46468c610e3e105c7a142d784e2026416d807e8597056c16441d18d3a1e8a09cc611149104260248b9a80ff206472d4075954e011a024c07f03a201241ce8c29128617142734049801e034403a840500fe21940e8894305e20e7402486a50dc614d4691919922d644bc1ad8cb680930e74202886505e20ab408482d706fa0c540c58049021e1b7c013804680ff003c06887d50f5a01d420282fd058a000c0e88943036e20f465b8d0306620f9c14183d11802171409c876702e6008c00e810f1f6901d603f800f01a2000c0e88a1b25b601d43528943022607443718be109cd01d63c1878f0c2e0fac3ea87d1103e207403a82b703b2069494382730e1e0b2c81f407f83a2250c5f0836709da32dc1ce830b1fd63fec1ad835d1fb23ed403f898d12e113b60e889430726044c61484e78a6a348c7f843679286074406887d50fa632dc1ce889711ca248c4738913001e1eb46818aa717c231d40898feb06ce139c40e8ff909da3f641ac8fb50332326c1928fa689cf1f443ea859b1fe601d43a4874f04323fdc7fa86e90cfd0d9e6e28dc1073a3fac473891307e20d9c40e8ff91a1a211c621827909cd13b61f8822512ca38942be8fee86cf3fcc02487490ec108fe50382230d3213b20e8c1d101a210141b3886505ce0b8c11f8943196e17141ce8c290a6a348c13b436781a2074420282fd06020b1411f89430f5a0cc60078cb7096e340c5508aa5188630042e28c9b19e202f406183f30c4e05cc59883071cea239c472800712ce248c4b98367046a273c2b386b7054314fc2c14277a04e0cc4800424182720f420e8c2a1048207441ce800306064b6c387928f1059074618582a1073a003c181823f0006034465b882d04ce1b7c13b86350f5620a414f81ad24ae07443d4427785420c2c13b41d1836e074447b88288543034400181b7047e0c0c1f3800f073a090441e87d110be218404e8cc10de21bbc62582a102721d9c160814f1345)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17a41e785df0786175c1e48201097235746b885c306f2361c403835b1bea1b146bf85df0d3e080420885d7108217a41e785c31b0e20f448f44b98142097436882731bea1c7425c8e271d12018433c87451d161b0c25f8e90897337d434f8411108217a41e785df0bae08042e186c509723ad43a280cc897337d436284b91d4e38cc33c8061097f120c35644b98d3e10643a2874b10223a5c95392cb120236ac8ae8031022f120c95540a184ba02841398e650e3a1d3c73440a184b638f2004c25d07860f241bb858104b600246b48e1f1cca37f403086ab014239bc08b84b91cbe1acc33e883f107a1b543fb871d247e12fc73446b3934a457422444b984ba35a412d8e65022e1aac42085e9079e177c2eb820108221a7c2e18e630972177c10084110bae21042f483cf0d3e170c731825d1ad2096c73281170d5620fc41d899b1cda1acc10a82ab03a239a43fb92728d67177c10084110bae21042f483cf0d3e170c73192871bce00cc99e411788f611bc72f8e630d9237d2050c25d001235a470f80611bfa160412d8e65236224043a0915d133e045c24180a11cda4a1c8318de6822f160412d80091cca09746b482ab1cd2120c3d68a73022e12fe3a28e6a887300c433c8a5a8013160412d825d108220fc10084bf0f5a1acc3df8e2d1c0a01841ad86b5254e23fc48090d122ba228473b8037012611746e7841311120c6421c898b0432002433a498ba60e088c7508659133215dc89844398022014c6f684391c29228612d8e2d254e24048ae88ff21a20d6c3d68df50012281c18c8889901226e2004c25b1c5a018441e82a90602369c0188a57011a117408c8dd52006044c03e81db13be15dc00447bf8b0212fc3df871d1bb21c7440386b300c24a9c480915d0e8a26e418c8889089239ea444c71d140e0aa46d5848314ad20467158e231c4e0a4471847bf897e160435988070d4e1c743df8e311bee38cc33c88890daa267c493898f102122262378811822e389a38ec84110761c723dfc061254a1d044cf890122ba201c35389b90632120c356809314ae49cc33b802f04460aac1548daa822f210441e81168d67096c12e8d771aba355c40386b30f6235fc3628d7108d626423d8c84110761d146bd871d85561c72359d1b10e82267c12e8841107e20f41008df51ada22246b884130cea1a646bd87450e7235fa25fc58104b60f241e1837704ba20fc41e84bf0d6635dc6ae8d571b0e1aac68c86c90e8237d43f6899f1ada1fdc45046b3882621042f483cf0bbe175c10086b31c5a37dc71b805f0d92170c6fa869d1c4638d44fb84488d67018435986a30d923a8c7068d1912021d048ae899f09061efa224c47b08911ace0308413108220fc41e82011bea19d433b869d0f6229f4359898b0fe91ace7068eb710221aca4c5c6ab00c220fc2ef883d0bca165c3f687f70d661b547008e0b1316268253ec7b11cee3a8401b864c93ef229c4c5c89d14511ec624184791ced12fe2c0825b07920f0c1bb825d097e37d47098681107e20f44fb87b11aee35746c38d6d06b21fb433e87f704611ec64fb898b0f6127de41f883d1c0a38347018e011bc61fd43f685770fee112c938888893170d644fb898b1a323a124fbc83f107a23fc48090d122ba46cc0498577006e1fd474047b1907e20f47168e271c6e388c3f6867d006e1fdc4e544bf84ba1a042c0825b0d461ec47168d5d1bee389c23784bf08de295c0498d9500660aa46ef92871c6a27dc25cc4b9133d1ec6351825d0d02160412d87b10d863a8c6c38e0d1d2211bc68c89010e8245744cf87bf94ae024c4fb8db100663adc15492871be51ec612e86810b02096c1e483c306ee1b3c3d883590f7d1ec62ef85e50b2a1a8c96288ff09c21ec23dfce050e9238223d8c83d0fde1fdc1c4458187920f0c1bb825d0bbe179410082730d2637a43df86d90d761afc2ce8e5d07860f241bb8e3d1c8a0f341e182f7107a29f46fb8e3306ba16043d8872d198d29f653e8dfa8f63319c63187b118d129f61ad85811012331253bc35b100632e23dfc20107920f0c1bb825d04e61a4c6f48841107e37d43df867494e7387c6fe8e63132239ba3dfc41307920f0c1bb8e130f7e1b8c53b8d691c3e37f47318a731cbd29de2ef85e50826167453e8df71c4e38dc2bd835d14ed29f62098e130bbe17942ce8a7d1c1a1f0c7014a7d882620f41ac8a7d14ee29ec3d88d871d223a04539c03726791efe2ef85e5082616741e483c306ee20f45398ac9159a1efc7378e3706b23832709ce131ada11b47394e1388be11e46b84de9908220fc2ef883d0d7a1fd498d867484bb0964709845d1c7209747d0846b1c8909760cf8e391c26097412382611cb6177c2f2859d1bc60f241e1837708ba393c23592d91cc6389c7018e911cae0d642bf8e15198a37a42b4882a9cb7067c709845d0bbe179499d4e57900a206c7374e4f88d611dc7394e3984b209847264e1384c20964726824704ba096471c8e129c771b242c887f49c7338743a08e3d1a32067c6fd4e1384ba096412382610402267c7268e1d1c7a384c72e86ab13ee3964420836d1036390493989931ca21b0c4a38e551c371d2c7244e138d56201c36a92730cfa39447208df5128e39243e18e078e9639143628e549beb210441f820108221a7c33a4de38d521aac7134dd1902e) (ReplayFast.packedGroup 6 0x1a743d481d10a9a1fdc21192531aa901e604b800104be095c6fa80790d8a1d2472a407980f237d412582c5107e20ec722892f1cb20cec0e8881f0141029634f883f10760cec3d4856909ee379203ccdf5133e249c03c8e550d8a1b0c7228f651cb901e64628dc71c3626948ae899f0d5601e452b8d9a80f3249c34f92cb015e3914841842100f237ea050c83d2005025e000825f04ae3932004c339140d000612e800901420004052809704e638b408b882d0bbe064410085d7108217a41e781031cee10442e18e8508da040c73b8df50d863a7c2ef81910402175c42085e9079e10442e18e850fae2b0412e81b50af2375403c81330ac906d62bc8dd51bda00cc0c382c509da135a081c19104ba106401b823104364aac453889d06a23a7434181b502064a1c6f64351908220ec1558723250e12d45b68dec8437097420c823104361c7474e423188ba26a46e7421b9d421a1c0c883bb079206d410d8199068d086e37b8ea1083217a42eb85e50446014c0278ded0ae6369c27a83250ab2130c65141b5806e01841548da709864aa4495419180c2097441f883d0cb21a7434f8e77006e06d47428dcf0d6e0644962834f0fea15dc2dc41b5985e26a20c8c0372299045e04b80a5000202840048841107e20f410081911bea39dc2048117082619d433b86990d3a086474e8ea1036a16443f541b59c5a07fc1e1883b07920de475186b506b64a9c3fe875b119a332c61b86fd0cad045e04b8001032237d4716825d1d0a373c0da883f107a1fac3f68577069e045a0c8c0a50002025c716806104ba09cc004883d0d46199c32c81b50d921b0c7428e9f04361fbc1a792c5120245740c88da708da295a0c8ce9f1d0a09740c88dd50af211742348dcf25363a4a0c8c04f040201e4057802d03222f0210dc57708da16e42bc802f006e00c40198dd51cee369c6f680790552272484f41b58002025c71680a107860f241bc8a771d45025e052825b012e1b6436d81b5043620ec116c87b19b5086e41d883d1a5221c469541b584021a4c02b846d1c89025e100869300ae096c05280a10012210441f8df50cea391441d883d1c82118c0da8e5d043620ec41e8097045a2bdc43d8af8845b20ec3d9887115e9025e1e483c306f2025a0dace4108c620ec41e81b504371b8c5658871159906d641f883d0fd6063c3f64117a2363432052c00104ba35dc12d8d64812f200c53d4057908220fc20983fe80030284004825d07860f24368827300ae025c6ae8d6d0cfa02946b881170002019c6a782e506f2361c403835b036a355422e87b10f8235fa0dac25d1b0e19f4355883f107626844cf889d0e82270c11682c521d615dc3e3875b08ee0b0c6c184231aa61a74367411784ba02946b886ab107e20f41b6899f0e824a949628d87069e38ea052c25d1ba219f4230806f0d5a361c20486ab03fe35140b58831107a26844cf89a5113a1d04493822f258a112c88f82c5069e0d442bb86230e8635fc2bc85010e62353c95f80790ca6108429e8d4b014a00f44488423125617e42e78955036a157c4c3409780ae09743688273014200242c08097022e00dc33e89ca822f11bc3548e23022e3a0410d846f00c61aa441e899f0e82249c11792c508960b141a785770e8639f42bc90eb1b95045e9538c2b0461025e2c0805704ba1b4413980a10012080408b8e2300c2025c9538741133e120c118c6ab043749cc38e8e7a812f39cc41f883d1d02025c2c886c9135219dc3fa845d069e08c208bc5810142002433e847b022e10e410d889d13421b546aa8de305ca38da10dc0a10b02045c23d867d097245744d28d55043512e60508581022e12e410d443988f619f435386d51342267c44e8741254e086e5148e34822f11ec33e8037108220fc41d869d022e1a9c36a89a1133e269444e874122ba3f8c49592a70a9a12d43d4821b042a1c8c71884390126365402e90551b7d045e34e847b0cfa21042f4883f079e177c2eb8201022e104c33a85c30d461b544d2915d097d1b3e2a683410f51045e23d867d006e389c6aa89a522ba045a2c0c817014112fe71b84b980c2112204bc8410bd20f3c2ef85d71d0239cc20985c280af028440d80a104ba1b4413984b9097e015c04b85810cf219ec38e8eaa8b0300c44e5405780ae15a4408409784ba1b4413980971bea20ec33c867b1b5e3aac15484eb0f01025e050825d0da209cc25c84bf00ae16042378063087a37d43518009107a1ab41188d55069e267c4d28741124e4574117844b1822025c07e85770d9e20bc3f746cf8d9e36c46ee8079212116062378df50b0200c46ca82a9140e4a1c71a899b133e249c7b28e370d8638cc7e8874b1b7e38ac26f88c68b031efc4e582ab0cf64a1c71a405780ae377c40d80330e3a1efa02bc81b08de018c6fa86a3107a015c450846f006637ac3e18df30d861d2c6f8405788de37d43518057123e00cc2c082a909be1f0c82a8df31b6a1b0c2bc8df0923f11bc031883d1143272c04989cf0cf222944938c110e5e0b1439f871d1d4d2046237843d1bea1a8c34f80570da2097441f883b08764b643d087a9093e1fdc10a834109be13742c087bf139e0b1418147bf9c6219e44e54581806200cc6c644bf8972097436882730142357412e8df508d61f0c6c386c30f6235fa25cc69f0822097436880a11082)) (q (ReplayFast.packedGroup 6 0x2c69d465780163182329c00b1b0117a60058b8c8baf002c33f44538016114a2e1c00b140516c60058ac08b1f002c98c4581801646e22bcc00b1fc9133600584cc8ae7002c2c74565801619d2016c00b0059157e4588663096514f651d80112505140631a87d310c513b6025843489af1aac70a44bf86b2226a25cc70517e911ee031846d1a4d0aee00582bf057602bc5e44413878a0edc1a140bf8f264c22005c00b017e104a237c63110c511a620089da884303e47a3423d87b608f220bcb5703cd1056383851288272204556441187d226721ffc40705f90f0e3d787270a190d8e1fb877a86af14cc24d435184f203fc6a342918a2a4b5a12bc3eb03b108de3f888668463184c5ea421b860e0e143db836283df183c2b64103873208541a440bf820608dc542400b80160d42013c9110f5e2352010c7991629006646f85ce801727f4013823106ae125c10d802706ae14b4304866d0cce008420a8417017e216439c801903de17841dc924f133a1bdc00582571a6a04646d642578e562a5205fc02706ae14b410d823100321824336802103de0f042f083b9249e0f0c4ce80bf04ae219c9a383010139095e0db81b915c22b645269339146507be41d8256803320ec00c900f04ad009e20a821b0c1210440f784ef004e0064148871903f2038a1e1c0210032403c13741ef8cda199c10d820f0e72182408186470c6607bc1ff8ac3159a2afc5028a3f0e5614541e143ff88261044051849a843727f408183ff0842086c318866d0cbe006401386470c0e1c6c072846915862b2c55f8a250a421c0c0638f9688d300641ff821b004e040c21086310c8e181c072866d0cbe1c6c30284130822126c2348adf14622b5c5758521018e3e2c2aa81a51e9911a600c802701ca11a454685210e063e5c0638a2088d3006401380e5145e2b4c21cc703018e149c7cb4421843620f4336865f0042095c927842115862b7c296871b15a61c0c0394421950a06e4336865f0032009c296871b01ca01cc2108a4b15ae03ec6c480c7146110863818a8c843706dc305821a87ff2aec4388ab4878703ec81142318822104c118835782062a1211dc62f0b25083e3049116820b18bc2ca4103841e06ac1ff820f08261044081835723423984731819f04ae06948358555020a16941a84105820a16c411d83c2820b104c2088ae5020a2bb21abc35704ce104422f91668787104c2088af315e216ac0828ae886af10441ab845f08d6468a1abc413082246ac23b91a08207104c2088819084210e4081918708ee45da081c41304b209341e184772222453c0cf81a5219a41d41ac810306420d5a1e1c413082244248df913f033e069485f83c320d910e6208845f08d645ec126819f228643040d286b70afa385483744218822099c13082550842117c89586b7033e429c2be81a51c2a416a210c413082245dc879819f2152069482e812d0c920c8488592d287ff083c20983ff08be11dc23891d304ce46121ffc20f07fe104c208826722ee11948bc43ff882610441ff91bf08fa46f21ffc46b08ca47221e7c609079318bc32341ef8042009c0f743c39a324834465423b8b4a08ea1ddc46d090611e48df436d88be11ac78e43398c26214a107c45d041d08ee54f8879157618d411d420f841e0ce429a43518006286219cc4110826384c107833908be11b46b58256867711dc7944339841e10442098e13067235bc12b4339841e10442098e131ce2095e20a841704ad0a46303931c84bb130c03942578c8a190c2f6420f841e104c20882571e32119478d425788e2117c793420f88f2083a125c38f112d091607d8fa88477104c20b9340846f104c20886e30463028c24e421b907a18c4912420f8826104423f846d237906d62ac842483231964331871e8267046404641058a8227fc8934103864200fc10986490d0a46fc4a391dc814b15b48e8856e814318c429a40978fae164a004c799105d000600480970002090c72240978402000404b86990d9a090c1248e4d1ca2210441e87450e72395204bc841107e104c52e40098002090c12e8d650002090c1248e4d0002090c420883f0d5211bc00484110d3e346c04b80a1103649cc0528841107639440828e48814b1d2c72a40a1800200246fa86cb047608dc420883f0d3e104468d846f0d52090c4cf8927124a15dc72e8e55131e3f446fd90eb1b8d025e0008245048638f2004c0090002090c04b8e590cfa00dc031883f10761a7422489cb114e1fdc44e87a10a9a040a04bc0010486390203cc83f107a1b2c1ba87f4801300041218e4108de018c359892e8003000412b8e1d04ba002400082571ac9002604b80790e82267c004800104ae02942378e41014204ca052c097001211bc03c8741133e24048ae800104ae0294099c92f1cb1002603c8741133e24048ae88fb113a025c0008257001206440998df4801300240c8c1911c8228a472c4191907e20ec19d869d0f52153472081038cfa11ec7f140098a22002405281028013029435581910012121472241918522083c747845d1169002634f83cd0776175c2f292d9253615bc15f80088267381c7244079812e120c03c41038cf219ec7558e9905223a3a03cc0970002095c03c8102814300dc050411791be071a081c6ab00c2390401b867d0142396435988b4814319f441f883b0676) (q (ReplayFast.packedGroup 6 0x2aa455182078732041a0f6c0c70e95043616b831b07d2081c2cd856d080a1b3c295810d017207b2086c31b13c20fa42cd82070ada07ec367852b1436101408684010cc2080c3398257034a069c0ad8159108e1e9c371881d0a6e28dc5378a6101f209da2b6c31b07d2166c103881103f507b6530874b146d043600f802503da0432210c1a70ad90c6e33482071546108450e866f0e3e0c6a3d1c0fd12610c6e528931311b622ec18d8931025222042038639120a03bc0438aa90fa607c454d81a10b4a211c3718a808e3f081c551851f152119a610381fb084305f4103800310220c0c202831a85af0b5c18dc879156d0b5e10386ce85731884443423787ae234a103c1f9063628743378237040e0ae47bb4207846e287433787a315520c6c10383e913c20c045448a610a4e21d455b859b146e32a421042078f462aa416b883b06361e8c5548a1d0cde08dc181820717160b9c54885211e8e03ec0fb8a36840f08141038875156e101454883d10a42368215cc521152108de50e866f0f462aa418d82010cd20ae415e82368cdf03140638a5113c22a2215cc205040220347bc884d057205f2334c511143a1e8c304866f0cd2198440186e50a5a2a4454484a5018e1804425899d0dee1c7c265830112be298445f89ee9097180406383d307d2234c52888db0e0e3cfa401c7a31552287418d86090cd2007c401899d07d22944062884b0e0e2a242968a8111621b4c7c8846d1032364c761484b902a3e62401c7a31552287418d884b07d22784401484b8cde19a4330801f0e3e294429684dd018a2a0445886d31b823e42401c66f0cc21c7c5448301018e298416b859b146e32a407c88151e911e8e69981068e971d2c3bec0f916ad1d86103820107c20d0a39dd2f50c8d166e0dc859a859b0b34897417d82fa0e7411b46fd818a07122cdc83d080e48ea11bc17d072e166c0be83830cd219cc0d081a70dfa2aa45368a6f143a0c1c0248a970ec207ec551887710fa2adc55884070c721cec11b476194de29b455486690cc219cc0fb8605146e086c54d862f0a82339489392570ada1e8c3f6877d041d1cee30786690406007c10091270a8222c4996856c8dfb05f42cd81f303f2069c33080170ce600945548a6d14de2a8c51b821b15361bf43d187a707d6185c96d813924ea076237eca1b1005166e1c8817d8cd21984101820102fa09b216bc875156d095e30b825682fb166c3718761040606940cf817d15020b5c100881d0fa60d2454d81070b4a1b3a0bec17d103a080c16bc37d0daa29ba0bec66f0cd2080c339820704020d2441481070872286c0fd88af02fa1fd439d857714da0b5c8b990ef0652416216bcd0f04060804870908121f60b5c82146d590961bf436a90a48dfb0d7c37e9128909745d437e90b488732ac44388ab6820f0e744fc843903f206640fb8141020e205e10182071562287451b87ff11aa23845488bb518ca0fbc1bb8a6e8873041c5588a6d020e080c00f8029004a27e40fc81f7146e10e40878a9101f614844388ab70d5629bc73a8c65010e238c0d688d7032e225c2a087d30ada09dc3be867c8fcb03ec7234439943a27e43378661002e0094303864501ca2a2438d84388efb19a400f8c1e87f31814323410783f2041a0d1c52d0c8d041e0fb8a3703ee041c0d1431b802e009407189e10ef9068e0fb839d13f2287400b801f004a043c54880fb034627840728a89018e3d120d1c9f9143a005c01280e314a203147a24107820e28da0bac0a320ad041e536884b020e18c435582fd13b61c9c3f2820f0a220e0c47188e711ae26c444b82a31bf20c6a083c84b14da182400b8205040200944fc817523ee27841f4879101ca267415c86f7143a2adc5448a9707f60c04063810714c105d64fc8203040a068c55b862d07f628745288a6f07ae031440b88d511c2278c8258fa907f20d74077817514c1205e1c18017112e07140a0881683470e0c101820706ee067c00f8025021e19bc3348203040a1d840d183029097212c53647e58fca29ba425c3b31242225c46a88e11095225e50e8d43152d212e1f789f9176a2a422bac18f0ae920c63c89208902f182415187910ae220bc2b785030c9d20460db883b07d648ea403c3b306ed200e558887d155100362f4800c8ffb1f8c39847ef8a2a4462229c2fb08a60bd23f5c36d1e311f0e00d801101c91ede0b983850f6e0fcc90847bf906617ec4994027804e234a3d9c6230a3610fc28747b1a06e15f482e4781851632323bdc7d10e6e2192196c68f06591d4e3f187dd0ac91d2e31082ce8e87031486293128e6318d443140ad8c2e4b6c50d86ad015911d6304862f0c8e0a8c3c88ce521be449c02a84748e470f94429471d8c621824433857313b51c6635e86e5104209aa37ec35d06b244da36ad0b506b6424a367c00314291ace42985d10bb2219c91d85d68d5b0fa41578c2d133a1c3c2b245738d86267437485728d571f544e846a380fa277a341c6e90d8a1592099c8f70ac61ea202ec05d006204ca044c7d5011119fe07d84a50a2e116a33ec62f012914fe3f8853f0fd5014602886a508761a6c42b417f8dd602c4259400b801605fa33dc00b109519e60058d2e8663002c1984075801601d215bc00b056d061600581848ceb002c3a940478016011a336c00b1e25199e0058c848cbf) (ReplayFast.packedGroup 6 0x37404d80510242028c1ab40dd8c6a15240c185948137026c3e984cd0b31026e31a809b099a16542cc85e301b913360c680d70853066412b40dd907606dc31a86170bda151c3f18589099a037421484df093a073c4cd81ad072e1e9a214c25702b21e9c389869b1bb5026e04d80d7118d037624d84290f4e056499440d781ae0374016499b8d1e1a34443499990fe14249868ab29327264c57785ad15c5264e2d3859f15cd263e522859f1485249654e859f153121a602a92b7241e221a338c6a5110d146e2038188881f0484207450991022aaa263c51d152501461f5861700a2095c02a81dd08761a5c443440f8006285a090c9fb03ee28e409088690bfa06c428d89988243131c54c8605081e2ae42848a9d02422a0c4fd85a915561aac88b8a710a22263a207c86910ea2aac54c8509153a18940908a83081610340fb8a3907f6103c559879115261cac28c850712ce27a40bc885d14e21eb41ca8828881f0fec2848a9d0c4a06c441a840f081a180c49988e3124a27ea28dc1211506146c54945099326142455c8671143e07d44fd8a3915261eec1f9885514e119c62848ab9132606c40fb89fb147219c454c85fd13332a4c439c40f081610343dd80fb0c560ea443946718ce229c44c7c98f1525264e0908a830a322a4a284c9fb152614244b488eb048a131a468c35f11a12646256817c931f0fcc3dd498b9a3e1b924bfc62f24ad255689889df0cb2004421b4937886e2042497c4350866004489147bb81f61eea384c4330e121a6c427492b81fe1eea45ac531041d21f61e083b90ccd21de20286668fe718243234585861a0e3c52745098c52102c206872b0b09048609084c783ee28e2090c1b3024227ec43b85110a5a14245458a930c561fcc07d8a630f7610141d48667098e0fac50f45098a122ae243bc1210a12083c55c486b87d6199a3ddc40b081a18ac5dc81e68a1321dc316840b081a1424288852d15a2282407d887c8a1321dc31683fb106a06cc4fd886b0a122b445da88e30f7607e42fe8a268a1321ac4fd81210c5a20d40d9840f081a2784284892b14be17f465f89a68a1327ec31683fb0816103407d8bb511ce259c290850890d7048445a89e10c12191c31785dd0bb607e454c84271e8621ac0d28aa1262922d643b89fb0c5a0fec205840d15a203ec5da88e712ce22d4284487790ee18b441a81b308161034507872b0a2a141c4b187bb0c0207e44f944c78812103c2068601018e24d44ab8527098d24ae0fc8a2c90ef12d4316840b081a22d443b8a9310fb14244b488eb1f5121de07d8a928f7f18b442e4121956621f42fd88330366103c206886913f61efc55c863110ee24d446a812103462a2a3dfc1b3081e10341fd862d0f7e238c492cbb5152521f654c8605124a21dc43e86470c622ae2492c3fb0c5a20cc0d9840f081a2a4c434892513f521f6296887c924b180c87a8bb490fb21f445ac8b50a2a148450448b595a2149c507487d951620cc0d98409081e10342ff893512ae1c0c26241a38c0e068a43bc62b152521ce756893690d307e450f48178802199a3f9c62b01fe102c20685110a1225a447587b48e531ca43f98d1110ee34520f8c59b03e11fce439887d1a251df6063877d059d1eee206840f12651dfe386817c8ec321ec5d54753868a055238ecbab10e22eb2367c30112911ab63048683133a213c1d983e50d361fcc461468389ba1c2233dc3bd247915b6194856c8cf31d6c3fd8fce8adb1dfc1094017802e15b2334c0170cd1003600b800c8ceb005c3414673802e1d4a2b9c0170ae519b600b86ac815b005c0564667802e1c7215dc0170575002e00b800a80af005c02b4661802e19ea2f4c0170cf1175e00b8c2680eb005c03a42b7802e0ada0c2c0170309170e00b8674808f005c02345b1802e19b22cdc0170ccd163e00b85e88b03005c3394565802e175a266c0170b8510e600b85b08663005c5a74277802e163a103c0170b01081600b87ba8407005c4c94201802e13320bec0170ac900b600b802c821b01ac94e410790d2214a014c39b068500962ab803f1169005e086892f021a249400b817d04060804083820717261d8200fc3e50f4d005e086892b0d9e10e413b92fb05ce101441e810d0cc2005c102801f0052009449286ab020e0bf45378331143a27e45588a911536180c29081f7032e28dc07d81731b6e26f432f8a5084ef10e44aa8303021a249413b810707c21d842cd8141033227e40fc881692ab0434497c6cf125721fc5584439821a10e2492cab110f62aa248fc87f0005043608689f89223100c15948c7834a095a2a7c2190a9d231630881fa90af184c42b48b5825a0402457c6bb218d22862ee85db10d63a947a1489b8dbe36a244bc60f1095221e1f589a290971a3c346884e8c9b00dc23c864c908f04b41ae817a8ce318d433847a38a3e1e8a0dac04103690db6236836c8ce3063c33843c98c0a0f222bac3950ae920c630788309023181486f44d98d1e35421e6c3bf079905fe26c817e90071c445ac476b891a25fa38fc0011c21089e0ff82268ce720ec72942358c4608d2273c3f11c490f1e38484e6861f0f1c187466f872a26ca329c3e913a50f361e686528cd318d414c87810ea515b631a875310cd0c5618a876a8637056c5d342b390760aca16bc40507a109de558887b10fe)))) (q (q (ReplayFast.packedGroup 6 0x6340c1873312d615e4455810a815b10a4056457581f203ec64042a592ca09c214fc1f30fa618d441e83e7036e28242cb829f01b6151c2a480d503b2055c0168579016e119c089886d07a20bc42ba82a48b5b16b44fa89c68b5b199433589c6885306340c180d5085113be38792dd110d086613892df0939053e63b85ad18e103860f9863507ce06dc30a80e1174e08840ab814f0332086420292f90e6a27e443387170ce5086642a8635107a044c2798a13077e08644308451053e13ba10cc8030e621ff433987dd101608641604a1390ce276c9778d5a8ee7322407d8be48ee31dc464e8d110ef233f23b8c773193e1dc464b4a118c2e1f5c3364a0f97c227c42ba40db87ce05643d580da9413174c89249d396de1de45974333878a0cca405c7170e2205f2279c9d3005913be29a84ef101613ca4ddccf701fa31ea1e3c3e713760f1a503c825067a20b236ec6d70dba05f20f8c40303e1280e2a3859693eb0c5c62549d38af212ba4c2c5ab19b9249665e8c6519ed1cce0c6873281b7076406ac0d501b5149638a87a68a3f147c2928cde8e67060c01640ad8fa602b42cc47018a663dda32bc11314d1008e30b8022898f08cc1c8821687870a8c56a870d0871077e0628e6683ab0f0c68484c7174a07540ef82d3168a278462080c519de07dc5ff83fb1ccd0f0e2638ba503aa077c1698b450c62278462080c519de14840fb8bff1cce18ac07d87e507de26f445b89db0b820f0a263c1f903bd0e861f4892083ab077c1698b4519c60e840ea8bff19de03ec20a8d090c6221dc97c83d307d61c9c4e98ba4882b03ec31582450e5627d20eac3a1168a338c0ef82d303ea2e940ea8d0919de105443a8d04882b180406386091a66326411b88db12b62e2437b8707133a0fa462041d583ea2e9430080c70c1221dc32983d3188233bc0ea88d2874331cc1d08ce313462ffa1d0cc73168a338c0ef82d3082a34243968cef0c5203f439983a1004e07d45d244158c1224a43298ba5047a310214dcc2d0ac908362b2886481b7036c01641df930a077c4d9420b8e02083414d41ed8416083450141df968a0b4c0ef81ed0a562e9467788810bee34142638c41137a105407d8ce3124a2ffa263c2d30cae07ea0f6cba518e607b462087a319dd07b66398ba503da27840dc840701da24146718727098e33bc64c861f01fa0f5c013492581da241445989fc8caf30b407689fd120904d6003800a8047281420283eb036e20ec73c892514364b6c3c1878f0322011c32b87a5026a0c5c0118256924b0fac50d88b30b861e0c4924a05985a19b41578925808e1f4443241df85a607cc1f58b4517fe18844408a1b25b634143c1878f03be31044928c73008e33bc3d28865196a1f442e18ce30192064a492ca2319dd077e4f0870f19c61594677892503be31ca4fec7cb008d27ce39790b293931d9409d854a93871c54387817c936721e468441ed98e62e945ff81ed13c2338a44dc72f0fdd220e44d856485a70b4c68341cb87ae072a0f6c52503d90b4e4fe82d31392270c5a281f903ee4bec39386ab19de32d45d2852107be2ffc1f982e101f639d43158bb519c6239c4e5896719aa11b428745b983ba06b2169c9c9140a2e9463989fd10f634143558cb507e22d144f98ce3139607dc4418cef17fe26cc3978e750f6a18ac733803111ce244c4b382d30b72143a4f9c6030e06149c4f981f717fd28160fc89fc930b000c5a244ab89562612501c891130927fe30f8cee936726cc5ef49fd923e2d124fdc83f17a527e6141830116a5220e29485211a41159e44192b28017002c2b3489580162252113c00b044d2616005898493ef002c95f4891801622421c5c00b071527ce06389a093a718ac01349cf8c5603ec01341a98bf61de40d449cb8c0e14b488b49c990e234224e1c87b1a0926e68fe80d2936703e407d8c82934b2d5c7d449a3933233ba4d0c0f9024a22dc45c88e112b24364167499f989a14fa4cdcc4b0212044418b49998c5624924c9c3e90ccd24ae3c88bc4924b1cbc07f87b514ca1fba441c0150a9514261cd8b6a898f1b0c41d8cc1013a34b4442830d206110ae2159314898b1b24441440f8ae619d42c9440d8c6a0ecc1dc89db264a005a204c6350a82183c41d884f133a1e6c1d983b9002e4c8c4ed41218d3610ca005c00b0a12103a028c60f0402213a005c00b081e21e455c400b80160bf44c983ef080a131c531892b1525002e207887f001601440df812103f5002e028840f0bee10242068ab3098e249430782a30016194c37b8a8b14a6356426244c7898e103a4c9c3ff1471220e44182e500fa13fa4c7c7d70f9a05f2463c191198121ce3078853109e0ed4389870d0b1e003470b804690d3151c6be47bb8dd62672338c307070a0122320c39b10510146028840e8be3027c325840b813200b21abc57f238d077e023886480a3014450f40dd8f32330a028c879157221fc4cc8ab301ba0142056c50125b61b1405640dd81ba264c4948a1b25b6263c34a87830cea1e940ef864106ae29d41f987bb14210d5e0d985f10b3e21cc50941df95ba167c56d40ad87d614042e186e90159037696d8a1b0d2a142404d86e90a01026e33980170e6210140ef4051924a014404d83eb10d226ec338825681370374204840b0135037602881210a69026e32091bc80a3) (q (ReplayFast.packedGroup 6 0x85e10b817c8cc7200487f400d8cc621cc38687130f12011c0064663966a21cc028879b0e6e00321e1c39511660f0a330c6610e1a1c4c3dd86730f1621a2330c61314162cd4330879d0e6e19a2174d2e92165083620288b3041a170c1da82e9008e1e040be42e98f060ba2106c6630e6e083250fc70d0e26163a502c57310cd0e0685b8380809f0fac30b92e7009d1dd62528a3e865f0f5c5df8775065d19d62cc8a090cea267244dc0ff113505761c5902e82a305440ae802c91831e943ea83950b6220a23bbc39d18510a6e442879307361c3c14d88288edf101450285d125f2219c39a829a86c3150450f4281808e4be2113c3df0ef2350c920893a82870f7c419830702861dbc192877711820d84140822689fb188c27e421f843e00b251fc62326010e4e1f28666859f4ac4167421787fa08cc1c98439042d28e6302856e871b0e345984a378c021c1c0658a2b1f5e0a42519d1c908f23cca3f5c3bb0fd516fe2df8416946306dc1f382208d131f4c237456d8d1215b2517c87f175525be43f8d068a3f147c5d04117822e25ba1c6c8e913d605e20aac38d02a928b61cf88d2944f21fc62346b387c220f43c98885185a1c3c35943098e6e0c224c2c28913090d1e1e283b7068d28965888a2b15fd288643f8ce88d731ae41ff8910943f183c9938408943b151c9514a1990f2312250ac23304e126161fe8d1c926b185c96d819114290ea643c8c0683cb1ebc47081b3094a141c21e85930b3214e40b5893507520792166d195059a3fc2228c45113090cce1f08332898f0ff426344cd8306133250bc68d249102fe1cd80be922324445cd46b98b561ae2367c0ad03a91a1e14186ce865b207419641b58d0e06d2099c69b0265040601f81008e870f6c3a143dd90260f7228fca2b18790afe28f82be942b0f9413b8852911702e420c888a942726646794a11910231da4fcc879175927d643c8d0093a71e8c62249c7910233ca4ddc88119cd1bd643c8cea89632c743968b6480a712c437a404f8446014c0278256930b2c9458780ff16c9224659080ff16c11cce5b08b5d166e2c0c3388b2a820f20ec96d8617020d0f661ec8c8701f62f8a083c107138503c607a80f1112101660cc819f00b21cca131c733035902460488bf30dee098a0f7c54103dd259634690e892a71fa41be43158a8e0c52462c9f11189250e4f88fa106f9246e2e985d114123e842ca48c58af21afc13943158fc20c522bcc2730af209aa228c8c501f21142462cc1d01fa2f9a3e2cd0b0f8a154c80281191f0d1f167be81191ff91d9e94885928cbf17442ee84f48bcf19647b444ef8bce13ba32ad2e50ece20aa320c9090b31187e07e8c128b3b263c416452591ee392a277c5e50caa0f42228c0fb191510a65a48aff16662d0c207c671164d0f6607e80f918310d2e1ec83d717550cd66b989ba8533120c23b8f1a815b02b414c829f91022d2214cc0ad01b6278459f8879169a0ffc982817f960a2c6c4cc8b4081c3129407f87c481b721fc5a540ad815a27842d589110c760ffc05680e103f502b6056854101b60c74488863507d20446307840910a61c3c38a87890402103c3fe40db815a150431d83a10b5618d41ff87d305fa14042c983bd07821b1488a80db02fa231499240db8f2a1b7c41240ad8c7602b418e891101b6254c0bf81fb107a04420bfc91112a60c7431a852b036e24a496d870f053219cc443888119e6339c4a18c0281b702b418e8855122214ac06d888119e633f465c8c9d0a122ea45df88d511b6238445d8c6518063f6c28d40db8a4a0fa431a883d036e185c96d84ef0bda1c5404d867302fe16740cc81d8815b02b42d580db03a701ec3c9834b0fae190206dc52b0c7614cc48d80ad01b621e467b8ceb10be1eac30f84a511aa236c3d788bb12b62e244458747083226d40948507010e10f424d40db815a16ac50886170cda21e468084290b32113c4c240ad8c7621541ff82fd03f6036c0e980a9015a0cd20e9c2fd07820ecc28087d3260a215431a8451053e06840c1882d01aa1b5c0e94111837203b432f8110928712943e24911910221fc68845ab90f221fc68a433590fe16ac67f431d90f2220468942c192220b5a088c1b907c203b4482851b080e04443f1831d203e34b414386e905820ccc19a48879286221c5fd494381f603f45ed491187c2488214cc6350e1e1c5432f867305311cc62e98b188697270c4424335866a0d2a2f4c6730e61044628d890501da044418e85e891571afc2cc46618c2619823ddc0470cd116063dd85808beb17d42fb8baa910f03e463747dd8b2e164c0c6896a8f5734046508d43175917be6558d411a862f322d6ccd3173a350c648452587d2174c2a388530a4a26722bcc6930dc9147614189108a13339c0638ba889e72cb44e98b66878f350c59342d789e6036401642bf8a3a148c5ad42a596361ed45a04221907a0a0c16b415787ce00b406a815703b1042e0d0882c81b71f4c0f98635036e01ec0ac87ab044214241cd82bf031a067c06d80d50ba617542c9810b089e05f414382a50cbe0a62152c113054a02dc4a1873282170afc1e3810a857f0e6c0ac87d30b32370c14f410b8f5606340cf80db01aa17bc08542a5a5be121c15241d3907a16b466083bf057e0b0412d882c82171f4c0f986350ba617540e98a090b26) (ReplayFast.packedGroup 6 0x1c4415b40b3863602f44a0888b144100ae1f381b7050610143d281e10faa0e541bd89fb005617442ee804701aa055c05982e7016d030e4db8089015a036c295887f123e1d2c05c833f07ce292405ec61111f902260288089017a07cc43f80db0c761ae40768a27145e24c407780c3149102f602880891f5621fc65d80db144e03b439380bc818713fc0d08106817b247c07981f3145d022651380db00a226dc310852b10fe2abc0448a43052e0b1498281d50ec60d1c42188e711ca056c07d8e7512ce25cc06180bd026a1eb443287270af6143a09ac0fb0c4208d43348135030e0a8214bc9b7144e21fc4d5408990aa07542d28a690dc60222100c61f17b9056e07d8153824a2e0c0f14131a3fa072a083c7350b62220c41440f783661e7a028c63b12220a7c07b8929149617dc02881d50d9e146c077852b110226f462240518c76244407b89291496241407686c30c7215dc0838735110233cc16a860f00a2080432986f7188a144c4dd85a702a62c02083c577053e18ec48880f71252292c0768727110231dc16a860f0ca6311449880f301de245465c40f78c76244419f8a1b25b61a5407b8405020e005c0ea410781ee101431d8911067e4b6c18c888102b602e4098828305620c24083413199e60a7c31d891125b61bdc2668c4504f2399c4dd81310fb9056e31d891104ae167c0ad8a6284f317cc0648a64826318ec4888a1b25b61a540068a1f098e1e9a07bc63b122213344408a1318ed03ce1f8830707ae06c498980c504f2235446d87e7121e242c2e58837107242cc168829701de03cc07b81ff045213fc0f6816b026129965c48d170fc919a618383f30cd12876416882f0d3a15923d1c5770f4527562cf8c708f4728742cf82fb0f462e8a0e9cb1b03a62c1247ac7130e1a19ca280c5f310f21c1c1488cf6850b0bf41de828507661f4c280867514121e3c429432b8656310a140c9d5035100862028021154e35e447a869f050127d651b8bd09323167c4fa489b913629944c84971802225c2262c4c5120929b64cc8c7094d321fc66d4a63910233f2530c5c90a0d297e43f8c9e863b0c744e94a0b8e5a282a50eccef0b3e33b200bc1630e6a005a3eec3f31971184e3e987dd0a0105461c78150863b184c18e48c7918e0c72083c3e7020d16062ee85808efb149c3be4769863a375a2ecc3b90bb114760dc851c850b1f3450e40bf863202fa09ec13d0ed1036606c8284826b00c409a4107836e041a2c0c5d50b0115b601f856c862f060c0c7831694bb069c12b4a158722285252dd30f1449295e1fd83f718f5294e43f8cfe86270604189479f860e1e7c59841e9860e0e140f449ab99ea288c63c413782d206ec09b451f8a3e337a0afcddb1355054e0cc815f02a607c2528d0ab0afa4612527d0db0afa476a526c0ed17661ba415149ff8e5612c24c2c39125fd0cbe0658307070a0cba415c61d13fd1e5e0c8910e8f0f39e40fd43479a0e05cc65d42fb987e167c6204151861a2fc40a88243837a261210ec7870736100c27f819906920d1c10e82fb0486096c17f89fd10550bee17d82f50e6a09242b2882a8f0f1e1c3cb4a25944a2cfa3f5c72b17f50eee1ed90c517d50db6381829086771fac1dd836d06751e5e3cb804701d9268e446899492df33b43958d008db71b6c370817c879b115c17c82f5248a490c36283cc927f1b8c13a485791023112266c881180502be057802c83a703fc5a040bf9422040c52680bf12de2ffc11889a319c502fe43f80bf099a074c510899919e9074e1cd88790f26074c49f8a1b18921bd411e8bac899b0e6c4db83a90f2624fa05fc231136e02b431d8a4f07ca1e4c42b87130e1a263c0fd8159099a0e6c05f81ad04c220aa527c84310fe288c6234a4d9422040c31d89111102300c509ca4d142626ea526c9e1188a288c6794a4794462d02508cc5b10fe2842337c66f0dc6283a508c1030c7607ec5088e7918f129161c7818f0fd20df436685989467221c58d41038206316c519887918f528ce508887f18f20f9449083ff18e2266e2cf81d4923f21fc63c46b38cca291a081c103164e1acc08189d3120a18ec4cf8fab0f96247c64f83e913351ace08186b3164d274e43c8ca08d67040c0f986b28ed31da418b499b8c72101c41e81b917660a1c4cd499f91023272359cc31172e1e8c64a41038d6628cc4e98161149a267c3cc810293a7274c526899f87c2267a4e9ca4d03aa270431d859f1686247c67f46b39466274c0f986b31086036c43f8a44949b02b41ff89d383e6292c44089d2949722045d449d39692274c67949318a5624c24cfc407037203b4482809d0d860a1c4cf4a4597561e8c6234a4390fe32ea421c87f19e9169e42185a70b4a3362309c5ab0c26231a519c31d146621e45a685ab1126221468086f70e8631242cf86ce946707cc4fc4a0b8e5e33da502c4a5252d231e5ea85aa8d670f9420387930d66214407682ad118d0a1614284ae8e8709e43a149c1880e1aca4c8c3f722fd21ce1e682f686f710043ea839503020dea434c4f1138210bc4c8463d876a18f20cbc0150022065a14cc869053228ca434c47108fa11fc78e48279e6611ac793480780aa10da3ddcca71549178625e8d910f5110860d38827084117662ec85e1140a4d1a3c0c3b5100d0c4e1898153233d19a60b98fdf1661))) (q (ReplayFast.packedGroup 6 0xfa435943e79022015467243e38e9e1d2479d43a986c22c4a1d2cb4b06f721c45a6436790ea2d321b0c0c701922e121a5c7130efd0cfe0259288866f163421a804b03590cd643a8c06863b21c46754311862211fc23e84651e510c6e41e80dc8623209c241846d23a50c36992809a86130ecc72142fb90f6339a174c87b1805030e0618a0b18f50b5630985d3222d0a8611983fd20960a847d442d188ea066441842bf8c121c8a15cc79919c90ace94284ff135202044b58bb085630e6441642ad9a0611e42369176854303bc0b5898506ee0ed42b9867a838b04a48fd81c4853f149c59c429d874a0a7214dc3f701f20ba46f042978f9e131a145c821251909e624a804b2565040640d8276812b155c08040758a82182441d862f10fa10241b085ed0dd61034339807508de1b1404a4021804211ea13bc02114a9095e01085b4848700842db4235804216ea118c0210b65087e01085bc843b00846644201804233ea0f9c021184507c60108cd683d7008462b41e98042323a0f0c0211a7907661ed86fc83a7244497d80dc832338142be8e8481fb411488140dd81fa21ec06e418b8506296491a41898b2a11542cb41878c56226a0c2c8e90c5a17320b3c68d1295058e4388c0482bf20fc420817c82a305440ab41598c1219b20abc405118505464fe92fa829f062c01641438f223be4151413da262441435f882c826b06ac417413189722f3a084c109066e46d440491f282131db43fd8337102646da083c30113c9040e0fc800281fb34444388d1281e703ec0f440dd90ea345206dc2331359003e010800e8127117404940d180422d1a001c02100062d1a061c72d0e5631ba05fc367160902f61f0838f048605441868fd517e2087a05bc201161102b657d80ad16e5008e586802317c902ce44381d2815b03f45bc404f87e2050a015c773004703f407c8c1a804318ec01580210b561da40118e7913a5008e015802300420ea408184030b5620ec31d876913a6231c3c988850ba217541cd804f185a147414188991c320c440f8859b08a6061415880b6809f00844fc802b063a1bd402780c70bee286452d88db12b61402027c04f0043008c0158021015a02cc4948e7917d102ce010802303e626da056c0230c76244449484cc804302b40618021017e224c05993050ede0bea059c021017a02b401581030165030e05e80ad004600ac31d828f004214ac05f823101d2030c5cf8b770192040c076821d05ce1c02061c021015a02fc44286f7017a00ac31d87431422030c0fd40bf804202b4011802b17d2030c0814021815a008c015863b14be26dc08186b9004102f605680230c76036c0688b05196e2bfc1188893110a27041ff81b1167e2d0c37b8b1101d2075441585230a662d040658da3140902b6011802b0c7624444cf84cd14960f94449810301da0ab439a8737137609dc42886f7138e144c05640238056008c4e9863b0ed216ac73c8c7c809f21e45a64023804614ac02781db0c76036c3c380d08047008c02781db0c761e1c05e8023009e31d4083802b142202fc2cf8a5302ce02e43a540238056297c05e804f03b602cc0118c74817b037402780db01a239e414d80bc81bb03cc027823101b600ac06e83e30c2a05640ec80b902110376079804f046228bc0988a270d9e167c2d28a5301ba29a2098c0f3009e08c406d802b018a04263a58a11020f4c14010c0211336294a079c04f03b600ac52f820d016603460158b26809f0a7c295804f0c762444015899f112631d406880ad90ae02b416a40d18c762444015899f14361e2c96d81b713760f9414f828f057224d4068819114220a2c0b1853f10c9013e31d89110056267c1f286190dee2784449829f10ae03cc525815904ae02e43a5804f142103ce3a1814f009f198416a402b805616ac0278a19015a26cc31d876907422642027c02b009e0ea40f9887900562d34295804f075227e42fb89bd01de03cc4c8833503a903ce015863b0ed216ac3c88921185e0ecc66e81890b4a26ca027c28f005616ac18c8879169a31d41f592db009e1bdc07986f504f233da079c02b0c761da41ce85ab1242170c36c882d0d9605d44da40d5896e30ea044cc65197901461ca8439105900ae028802b01120354061c76f041a4c140ea890501da1f2c02386df0f1e131406181eb128a18ec29982bf14a10356028802b0112008c19f40bd96822c4457f8a37167d02260158051063202f404440c389fe068441740bd81660ffc0ea8fab1252101c07689050c7206e441e8bb3149a1bc405e83e90566363c08440bd8f462752059c63b0a56221c08981fb0c2e02cc05e866d0fa20e744c640bd86063fc2059d2db07d614cc29a8c090b8629743e886d710590226015805116362d040448b0507fe29340ea859f168502264cc8a23167e2784588402b80a20224056802b01da02cc43f8a49073a041a059c089005607cc517834b015a036c295887f1492014448f85f7005603b439389050fa20224367861d01b618ec5d98cc110861bbc07e802714422df405c8130805702240568051063226dc061887f108602f4518802b027a1d8c471895907ce02b40598a48817b030c421887f01b601443bd89b701121b3c0568a2f069617d42cf8a531182290c3b183f311c60b8446b85a51442072c6218a69017205042138b0102be) (q (ReplayFast.packedGroup 6 0x26743ce83e9164e0cbc588450f8ebe1f8c068884d138621dc588823d1635142e06886090c62213c1478a1b10a62c9c57f83b307d2219c58885a303aa215447a8b33065e2cfa280c7130d3a213a262cb77018e2fe2250c5d314123e840824123818e03ec28b8123116e22e447088d7090728b45da4481a07a15f4839447f9f1e15f47aa447d96ea2e043bc8b7a814b18140524479a2220d948864477a2f60d948c3447187fe45da236d12d06ca44aa235c57d0c7e0dfc879445da34e0d948d7425788ba095a11ac45d0469108e22e8422883f117420f423188ba08c210fc45d043d112e22e844a888b1174222400b88f2002a232c4770015022e045800a88c7146400544618b5e002a22fc5290015115623f800a887f16a4005442b8b42002a204c46d00150ffe235800a87831194005439988c6002a1c9c46100150d9622f800a8657120c005430d88fa002a17ec6d30015056e315815a8113091404440f787e603da16ac3d706550afe446843e82eb0e740ba42b98bd61602159c60f09410ac60338408855b122c15942a58b12272213cc69104f10a3e15f800e850b0f042ec42398726003a0fdcd33001d079631581e483db07f40f641cf802210aa085c15f0bad02b63488806804702b417e83c107664c1434480230c6a1f4c0e7810b03f61aec99b873d133a1bbc1ce84c483f702b43e98825105a073c9828689004617840d08284821702b434486350fa6174c5048593010225ac371810a839f02b417e83c1260a1a2431a87d30c0a19f42a08d910619071e238800a815b0ffc0fd407b8a1e171c28540238046003a014d2570a821d9a011c6350fa600a450386e305aa1f4c0148a070dc61a2417e83c107fe4c1435586350a2234cc29886070226002c6c884b5028201ec18c87f707320ac436c8829266e05f43b6879906824adc37386ef264a13d429c80b90332073c2cc89f11212016c550828f038e008c056823917dd02b605b80ad0bf6034c1ef88d912da156c23c81c5160908e611c82a51f8a0d6480342a586b61152011c11317ea008c156823984723fa20e3c2a50572034c0e385fd19fd0ae65cc8ba103262bfa152c8d511b6238445d82a5110e0492156c2b9055a3f2c4968fd6855b120415688ed1f6e3f143a092a485733ff44969010855b1a2c24088ed11e21d041b2810d0e160332014c2fd07820ecc1de93050d1201ec31a87d3057200a430389cb0c8e3644005839905621b641a1817d04c2127c99282ad0b0e06b2014c7d305fa0ef41d9802905730e64158825b068500a617e83b3077a00a415c87d325be0e6441686e304c2002c15692910359007e4ce801f109d13f63e68a02899b15f42bd90b4883742a42bf918e87c70f8c20d87471b2e3cdc08c8f9888373ce481581191f350f8e1f187490e9e40b408c8f9e80130e6400441dd893a08b429681dc84131ecc005411b8412046c20d8f44896327fc258872f1649131e1ec8891161512863c48abc85330a64250800a894f1824007449f800229e496c8443899e2d7a21fc457132a0bd21b6c6e3143a24fa19dc43f00150c465a58b4910de2d3208dc11d02363aea116c49f0622002a106c75b0ad907c60408d2481530cec005400f801e0342005c1f119aa083466d800b19ba02a417e851283e32cf40f884c7173a083466d860307be234c06388db12b60db466841f1841a336c0f884c7173a08b406988d511c2110c6568b310a39110e1068cdb0016337422181f0817b226405e422d841a336c0f8800b19ba08b4221c6ab0a2508b6656822d0172333c668862303e2181c1068cdb001633743188a7f098e2e7466c81f7222e2cf45fb8511015202ec0628b3107e605cc07d886713b630e447188e7199a1f443e5872711ae259c0a0880b0a1e110c2538c911a8622544c1821e894f0e6c10a8ace845b083411643518a7613f2106c1f10016337445a81f1001633742638b9d041a33642538c9106a2334c33885a3195a215466a435183e214740f8800b19ba18c405489db0e4e278461c8b3d098e2e740628cd106a2064c2668c6a894f33440f8800b19ba278461c8393080a101c6358a2317ed002e4388cdb0016129a0f7c62f0a820f2450081ee801707c42808b3d098e2e7490f8c3905a203140fb800b07862fdc656819319a114060f885010a3b07dc5fb4501967a076c28e88e30a02334228ec4a7098e235c2d681f11a6621c466d451b818e22f2289c87b19b114061228bf6899b003465644c783f207c2262c8290a4a20b2253c87519b1002e0fc81f717ee18b45ce86091a662cf46488ccf19aa08dc3be800b11aa31ac16588e1195a0a6e1ca82a080172e741eb820d036218243138cdd106a334c151921f02861bdc29c84b90536144453f8ccf18722cf43009293145626f414f84a711aa03d4120803511c2002c0b7904a8973174c32744b78c5e1cea1d4c7bb17b10a6e1d48b86841b083c14d820d18d50a6e0fb863101522fdc59e89db13260bf43938c3905360752106c20d0a6111ee410859688eb10dc6b3843481b70ff406d41078146041a0d4cd43248206a203ec07d1a4911561af8fb688a71014023887283f7040c0fd43cd93460f32213d03321ed0e061fe838087530a3c1d48b13018a2eba18dc83b063510361f3893688131ac4964436786ce2d2206ac36101aa03145cf440387c2) (ReplayFast.packedGroup 6 0xac48704037806e008401e8eeb00be0184031908121c243cc03290ef04a643dc402807c80cb00f4775806121c2018c87986cd00be420401087f71026202487e82df21fd00de0108663007a3bac0cd806521ee1af4010837b0fee00f4775871f1c1e121c24590f1006e193404990fd11521a3c3af88a302fa095c2a68555065a14743d39043041e18241f2833d0aa22434850826b0de60dba032c0210da23172010c03d006609d401990ef007a3bac036908100be019487f863f00420d748798081046a121c2458979130643c40028741022a22b401b92a7108e05ec04790e1208604ac08f811d01063d747e4804d015d020601e8eeb00ca43fc01090f3006627c41354065806600f4775826b0102410c08080650a15040601e80331dd624fc37081010916066a080c03d1dd601b4840805f04da43cc24390f1006e0dd404990fd1152228c10f853f0a9a1472040c03d006601b47b14065807a3bac38f8e0f08aa1024005800521e643c426d84cf21422832019c03d1dd601b4840805f00ca43cc0d39043006604b4040832b08aa002c87b800521e24ae49428f5d1f92029c08c825302ba07fc870408180da42040d39043007a3bac019806521e6017c080848721e21554040821e820300f477581a7208600cc03290f300da420402f90f704ee43c42428005020218fc04988a91146087c2ab8751084e43f428b90f8820300f477581a7208600cc036908100be08d4040c983115a024a036c03d1dd6066c01e8eeb020243c4040800b00da43dc2458005033a3d7498a8577046a260c456932f023a08c20cec00b023e4cbc45488a3046a15dc98a410180da43dc01e8eeb020200f4775806d21ee121c0cdc26d21e50406204929121e501b603690f102020b0c821803d0da2067413a41018da200f4775832b093a1a9c03ec2e521fd01b601e8eeb065609b487984851b71019601e826d1dd500f60e0803d091243cc24a90f70d520194036908100fa43bc40d823512f2249c080407d8a5601b60e0803d091243cc24a806500da14a201ec1c1007a01f42478c5c80fb00f4879807d0d6e43841288b5080fb07040cd90f321e20194002819f210228f44a788a300f90406032819b000a0704222844b09f613e40378fc921f643841788b7080fb14642aa8256807b43c403281c1007a3d7403e90f302020e0c223894e870701940cd8005038228f4222908109f608c69288fc8820307040cd90f100fa126487986b704aa438203ec1c1091e43dc0d281ab20860404877403da1e20704032803d0336001425d807d0aaa146203ec23124d2107a032c19b0aee019400281c1092243cc247807d084d066e0e08497091a124c87b90f321e206ac877810120860e0c0e0849721ee06ac877881b092643c424690f30d520404821819b210208d40368522888f228c11a43838afa066c84041c1838243cc1c183c121ad0e0e0e090f307fe43dc1b290f1088e09e41e08005099e1c7c707846b07060752235c62f16bd0e0e1c1850e838327340e080050ed643ec35f90f708ca43c44a3874521f107060e3830d21e2070487b43838aee11aa1bdcc5d000610fc2bb853306f642042be90f3091e122c7758383034e43bc40990fd0aa2083c196816109b114ce87f863f1012164c8404519834a410a1bdc19f06f63baa248c57d0a1d0e0e1bd908100be09b4879848721e21afc04381ad0722193489a90fc86f709b4879837b135109b6136840886f709b417290f284db09b41bd81a721dd0dee13683830a6509b628c90810afa09b4878806306f6124429445198a320e0c2c9451983320dee03190430066024c45488a306f6146487e8557043e204c2c9437ba08600cc21e8087210206b499e837b21c1146628c808704da43c421e822d0d22000c2c08593834243ba2c0c8a91146206429fc75f103a08d410f85770a9a154410787a087070e0c13690f1010e124413a4533887a0664840857d03aa12e600184b9020914ae0d090808a5343dc62e86a9046a148e7ad844a84db09b428cc51921fd09b621e80870832127413687f7103a43f41bac553145249a410f426d887a021c20c849d0d7a000c01b80630dc2193404990fd114a22a43af8927114605f4136844b04ae1abc2a690fb065a1ba4304801e84db15dc2be87f121020e441ba826c8a3b1d7c00787a68a33200401045178dd2080a289c10d06be4b02287c19f2101142e195800b21ee02b4878440f90ea33aa1e3cce703f6324a1bdc25104a608b205ec3fd01790cbe068832f169618c41bd432f878e03441978b43081e18bc5a28b410c622d343198b050e560e341e18b32881f0f1c59f80d1168218c428a83a5065e2d0c20780d1168217442ed8791261a248490f82a30ad628e457f83d316221bdc20c8141019641f48f8440f8bfe18045a5930d15fd0f1e068863106cd0cbe068862f168a18cc5828631169a0fec5a0861b0e560f1c19789e70afe2172197c0d10c62040c1978afe878f03440818aff0c622d343198b052096238c197c3a511ae07ec1e342038d86080a0bfc17f0b4607520bfc0d102fe07e457f4187830e2d020bfc0d110aa2ccc28586090a9a1fdc0bf832f0ebe23d400f879d081d0cbe068817f13c22c444828157160a291c58d417f81a22cfc197890502ae05fa197c0d110aa2ccc28586090a9a1fdc3af850f003e))))) (q (q (q (ReplayFast.packedGroup 6 0x8940ff84f5095e17ac1e88371010a00b4017808d0232037c078816f1e9e49547ac408d981a02ac053838b011a05bc06fc42b17f9023677282111db501f603e84f50bd60f441b88085033602342be8ece80fb017c550807d1a9a17b202cc6590cba1fc40fb810307da13bc082818d062e0f440de807300b202e406f808d1a99037e06f8353026232547338be882630e1404740df826203ec65840d9907a181c32d86590cba0c0c6c880d908de11a44ed87f106122044081805f01be04dc131413f84d61b8429a868d0d1e36ec29886910dbe196c32c8267139a0b6c09f8bb300570f6443d802a827f1a4413382250d1a10140b282f5078a0a2404c8103013e06940cf80e3005a376c09f42db9fda0d947f7426b8dc214d411280a10d1a14c430380370d261a4423389db1b220b9c176826b1a9207dc16d8c0b09e90cde35a8512864f1814001426984d23c6c20491bc84d3002c1b28f26806f1a4c13282690dc200da18fd0a1220905960b2854e86233c0c1cc918485f311bc0ab8d9085e31a3434786e10dbe000c6dd845f08c62d8c231845f10f62d820f9c807214619640f9801b11610bae67085fd173d0b7e42a80dc859f21ec5a542c385ca115c1bc42bd82c6301a159c713085e14043cd88970d410ac619a8c02855b155c83b428b8e0e324a13ad1c308123c82136cfff220a21b212bc25707fe0cac79542579e6e10248ee425184a23c7c2328f3684a3002c19591cc849708c411acf2b06ca3c7a118c00b08124702117d1e507fe475210ec0051802010c78d41f38cb610bc25941eb90aa07a4001860901b907a63ed818f14110786856830d2155003e00786050ba6063c2e88597094e1914303838f066e07a414c832d0fb616542c281e1062207ac0f989f1049507ce0fb83fd06e60bac074865683d7063c1c789f104b61d4a0f4c00f031e12820f0c60b001d075e371845e8397461c3a7918883831d7c4f6419d899e428a0cdcfbb1f720e647634195869636ea0bdc2cf261d05de20483651dfd05a623b846508e105961d9899682bb40ac3aa902282971c346dd41398c5203ec88382448257293c2bf857b2195045608a857f0af63eea08ad01d0afa3f12080c82f241202b440840eba02615f47de40e580160cac7c640af88123e22055cebd06ca3afa047ccf301f6300a03ec07d011b002c204832b20122424806407da5724a6c32c88b108120cac80a406d9f1611947ca406599ca151451c4063a5b2223c4b8826a80bf02c4046405d8e4e01ea01ecf3106ca3c9201bc03d193615dc01e8065250a018c35f8037004207f445892910022016c036888f00ba3bfc6b18d5f1e0e3b2c76f80430d16017c76b8555025a090c4bd8979113a26041c58115084a4b540a580a701564a7c0bb84c1063e0c9c0e583f311b9017e02e86bf116200444478eff0d16010c4f88ef325223b7c783801d03fa01f402f8f0d015e3c2c411833d02d24b6c392407d80ba1afc4588011111e3bfc345804313e23bcc9488edf1e0e35946b081fd0cb61a3c785855300fa02bc0478f0c815f154c1af86b50eb619e44e2889d1fce27dc37d842480fb3c1c77f89651d72130c14a8c5118aa197c6ed847a80bb1afc4588011111e27c49488577250a002c8be90a71c8238fc7f6807d00be196c3479181004a416c0478f75042223bc02e408f8d7e22c4008801b011a428427181d701c9023626984b280fb00d48be90a72256460c342835f0d6a043447d88ff181a262410986790f8e0c648c087590d1e208c3d3406d807a1afc458805b13e24a44032928500c600dc2a0808f001602bc31b8a0912fe01b495c90a71fda44ac8c1856b06be208c03e406d92fe28242a68577057a01b404681eb1046069c904408d804200d414a841d226603348578119011a2da4086406d9ed63dec0368f50815f00dc01e806300ca023c35f88b10022006c010828b001600d42a6857722fa1a140578243027225ec6068211123203ac7ba408f8d7e4a449428d611aca020c410858b011e02bc0808195055a24343f6881105661ca2080d2851aca358435f88b1003627c408090a10c0a14ba080cecb06d20be426340af90421504306868f2491023e221853c810725fc00140818792000a03ec1e103e6087407f838103d1019601e8c9b00ca01be00183c90c5e3d8405a406d84860434466898280c7018c01e406580ca11540e38efe80cb3c0c005917880c71a3435f8eb2807b00dc030803d08120d9477f92b91d72018c341850309ba01943cb8a1702ca3c342bd85370cfa34c45e380c71689019620483651dfe018434188211e1a15ec001867d03a9018e01e840900c20084783839d08120d9477f92b91d721a444578f090d5e49243728f0d0d8215ec779821100de23b43a089271fa608ba01ec0611e02002c8bb8691007a017e4109248807b002c8bb8037231e000c1ce88af231611bc42d8d12806f00dc134806300be00f2031c0610fee1af40318f0106ca431c77f40638fee1af4204800b218e45da030c0611e0610248c2406187821154780405f881220048c7403d90023c3201bc6bf0fee09a401b86e50d1e2034785403784a609a400587f7101a2004946918123061a3c38c4021807a3bac01087f7006e0cac22a8409001643dc00290f321e24ae494288af1eba3f2487d805d10322294877874104a6) (q (ReplayFast.packedGroup 6 0x7fe322800283f3190c00141f58c12000a0f7c607000507ae19584651dfd03c620280f083b308ec00141d18cb24aca065c0cb15fd06ee51d92588337005c06e419580ee3492054c49d0151063e44f8459015105de00185df07f105be01786e482cb05940bb9176802f101400b416582ee002c7804161a1760c3485e411d9ff204748cb413f99da08045a183e90c1227844ce8ce10dee05845fe86531a0205945d1851b12be237c11b813f192d059610089e102c207d45fe416199c208041f481611a0221dc536416196861054670415582aa058209fc1fb027d05865a18bfd07f608040fc8ba3018a399c676415583ee080209fc87519f904162a4810481a319bc16f40a5837a06ec016400f81a204fc29a813f001e283c0c7862f12fe33e41f3881113e23e840528d23093e0554267831b08d505564f8881107ce4a0c13840d1831e283c007813f0a6a03440d5894302a903460b0813f0c8a040c0078a0f031e0594068816f10aa055445887e90c7a47d406e415590aa0c542cc87e902a905be1b58e2881a318bc0c781ad02de065408280a90bc61794068419593e2254c458416f831e04fc5078a3b01fa16620b2c855001e283c0b24161820621540078a0f02c20b240b2c28f01b905860c7839103590556298819501b904fe001862f03d6191a098c4550782071c78c4129a3b20ffc8f440fd805e4922007c003141e063c317800f01fa18141e49257224e1f843f489f11162004405281ad02c21e0409481d1172209c2094c99d069614c2052c5410c5e063c92b8605071e10840d381ef014903f61c8800f141e063c0d681f9256e03f405489f106fa1fa445882c9068209c207ec0fd0252285c2cc41298d1e1afc37240fd8c5e03f44f8890906fa0b244d7832c81fb1a3c2cc85950fc20cb42e9801e801f283c0c784a10356250c2cc8cf90fc2003c07e884b142e007a07ec00f031e06ac4a185990fd21f8467c84a1141e03f41a5899d003e0ed41d9869b06ee046e126816881fb063c31784a10a62191a007c18f0356250c67c8a0f0e4a063c1c789430b321f840078a450c5e191c507853101fa0d2c4d740fd8b0a0372050c0f1005e101492480a110c503c6017898a81cf0d8462780c5176d037e1438439120503661a687fd0d45035e06b81c708ca464206bd179061a45ea068c33f026d028635d8d910dc9022e266841a80fb133c02a90a3111d017e133825505ed01661a483331481010e8d2800b1e2900de1458c30805f0bc401786910dc2000c01b824f04aa27c41889178806f1a3434786df1b76037436f86e105e200dc01780590d1a1a3c34980050d22196c32c863100fa022c13389cd008623b43a0805f1b222ecc08982cd11924612045c6310d1a1a3c34982f1005e001401b86910dc21b7c32c8677043a022c64d88b125222044323860b035a0b2418c83450426276c4768d910e82017a045c02f05e21a44370826880fb44f48ad914100fa457a021d179008645ac92a919680bf0b1400288c900be46a48ea91bd00fa476202fc2c5139a0d344589291118a006c008805b060233c432380e70456182c08d8359103214247aa402f805e034402cc6df00b221ec5a440598d1a1a3c6dd8b4a805f00dc34986910d1a1a3c37086770a6a14c425a8607005e028406b80df00b2326c948805f1d92002c7ee405f8cb6017c77b8efd1dea3bec03e8ee880bf022c08c800b1eda44e4710914921ca388c84b805f10324284179835d2295016602c80d9227d037e29884b5049e27c402c80d922ed035e3708691005e099c12a8659139a11b2050c6590dc20d3401786910142035c06c826704aa44aa06cc4091dee093c0bb40d7a27e093c8bb40a18cb21b841a6802f0a6212d401b86930d221a34347867706ca016412a913b21ce45548a8807d908a0f7202cc00b00b201f2042d18d06ca460202cc3650aa63bb44df8f10805f1b7c370802f0a6a1a343478dbb01b900be370853505f20894050868f0a6212d401b86930d221b7c32d86590cee09ac09f802f010a016489881d5182e11a46c882c5087e10ac67e857103321a0407e822b11f622740468f0f08124682046c043084902160178659006e1b7c370813f04d614d417c868f0d22196c32e834f0fe2016602c880d1e2e002c8d340598a6a204405085310c0e016402f8cfd010a023c7fe85532009021641e81b9120a0bbc27f40598f8a33f2017c13f04d61b8441e868f0d221b7c32d802f19364a4442a8535102214c4303881919fa32e41ac808506b637fc02c90c900be4282042c55300163b9a02ccee11ea604647dc402f8cb200dc11286df0dc204fc2bc826b0a6a0284346868f1b7614c417886930d2200bc1a4834513b6219c6c8830100b206640aa405980fa050432c865d0fe206641128085020a15246ed80b901ae016203ec07d1e460d9479740599032016409488b911ae02344228234811b31640ec8bca80b3206411884090016211485f8359199500be34686e10a6a14c436f868f0d221a4c01b8dbb107a0894135813f0cb215e405080d9060210140ab92fb05ba016442a81d5069e0b140fb81030c9600bc2b881990d0208ac47f84e1087e0e2203ec40900164712017c5351b760fb4298860703aa0d3c112865b0cba152c03e8067045623ec480802f00be17b43b88e7f06ca3a32017cc0d00ce) (ReplayFast.packedGroup 6 0x8940f9833300260044458855f0cb210cc2b1832c80af3a7473d869100ad06be0908f1f1e6e1a4435f81d3035e10da0e9c1ef0d2235ec0398c9b1212089400892b3069a133c100412180e60cac78f8d7b061a3cd40e98f3d256e3b6409081ef099e090c4f880cd1df6091c2bb82250bda161c4688ee482431a6c0908437002600444aa855f06dd074e1868f351af601cc0e980cd0b16090c364910503e622c40088332848707bc267831e83a70c3479a8d7b00e61d6c12181ef099e27c477d82470aee08942f6858703a63b92123c1d5178615fc7724243901e35ec0398a791de224bc2a6856d1db2255411281f283a71fe40e941f383e616320f5c6bb0d1a3304035896083a71d6c19b41d19f1e0d947c541c3907617b20dec6bb02dd06d62b282f4833720ec2b1884e82cf1c0c675408381060d9413a414b81420372098c2f502ae12f208fc1f51339047667b887519e5019e18181688077019c01d411b83d645ec0058f04821304242bd857d219104261ab90be81e302c40408954816302d421984ed086a19640d7822c810b04c4134408384ea002c796406b843a0544078406780ce0d948d14067887a0e4c0de403b807646aa020c067125900ee23291a08067038c07480b1068900b618e8ce88007067c0d581a50aee028c0cd84b50106000c01680330076205440c91a306ca46aa016c4b50aee1fdc016803b805e00ec02083ff2346430460a811b228501068df91a1217e010426b913e808309348bb403b80820d942aa8465219a46ac121897b12f222746068741084a19243e48479048e453a017c02f06ca119483a402fa0de0ffc836402d80461fdc2cc811f096a15dc017826704c2095440e898f0692052c016803b00d6411c838903920a241b419184be80d70d9483c90532092171481d403ba0d20d94835402d805a11742ab824312f6227460681b500764402016c06b005a0212035d0a700d6452401290e480d701ac1ac8e15253e1adc4679109238a303401d402d864a15640e140038132027c051808303a6000c016819b0a22069408f81ef001e067c0d5810303ee021c3b590e31f4222c44f8882d05ea199432c811d003e139408487a70ed60bd4871882d0a22021c1b3816704b20ad436a8cb882cf104c25780ef024e22dc4708167066a21d44924167856202247d48d3e821320b4147810906720edc25780ef06ce049c45b88b911c2235c2f78fa9056104763b58fa105ea438c41680dc8107028c04c809f033e04747d088b10106074208ec099013e028c08e819b044a0cc424f894703de003c0cf81ab034a040c0fb808706b609e48dd884f105e0d242148771059a21ec0b38c9e859b32e46018e7519e5059e17e887b02ce46d20e9c02b0336028c0cf82250e62074c2ca41bd87fe4682001c19f0a92074c001419b823a028c298419385f633a208ec0a30239058e2908bfa822f17f408b855a819f07bc0de9230805708940688193044a00ac04080ce8057058c0c9802b0d1a066c1668311041e103a188c87b19d10b360c9816300561a340cd82cd06ce083c16742cd8326058c015868d03360b34188831790f633d2166c6f702c6098c081802b0d1a10544cc8bad002e2e3a131c51b12ae257c47088df0905066e6738b4919e610544cc8d1318ee083c0cd402b85d2058c0c9802b0206098c830808705990ba61748b3f0a42337a174c5270a2a2d02166cce716922ea40918cf284c708940c98081019e058c0158299045a1a5c21d843d067e05ac2c8810919ce2d2433f8cf282c7058c0fb8c07032607dc107822785d230120f4c22501a1074e1128fa10f19033e17c80ce82c707dc11282f902c5064e0fb822505f2008c15e81930046089417c8d150326074c11282f9040207bc1138ce8832721c4112820103de07a413181d30046040c42f8cbd032633da131c023044a0be4129c1f70579089e20a8cf483a7008c11282f90749059e65d83851a21047e2a08352823b067c112891b040100ae112802b01a307bc100402b873a089417c802a806705bc07e88aa80570e5c0d5803305321a5c4a581d303ee06ac01982990d2e069c76e826308763614352894b020603440158b3f09e61ccc11385150e5e47b2015c02b0ee23d2c812811f1da900ce2f381a1034e06ac0fb81030d1a059c38d8391072e097c13282530cd63b7413183170fda114c08982cd005600cc406811d1da900ce64e80331f4e0ca47fc42cd967e1ccc11385150599089e58f8afd162e089c591436f844a158a082c105061a0ffc8eb4105a3be0f048f34003820a000a1b5c9af00050d6e67c80028297052c00141018202000a1a9cac700050d36235800280cb019400141dd83ba000a1a2cac500050d0651c8002867b47d400141a38346000a199c47500050cb62068002862f12dc001431587f2000a168c2d100050c461e7800280eb01d4001430990d6000a17cc7f3000505460a8800282b30564001415782ae000a17bc99300050bd6237800285e3205c00142ef90ee000a176c6ad00050b7e88b800285bb36ec00142db9186000a162d2fb00050a2e3558002850f19f4001426b8cce000a107c20f0005098e672800284773714001423593a2000a103c207000508c65c5800284570e8c00142258c5e000a10ec6310005084e319800283ef07dc00142118a5a000a100c6470005))) (q (ReplayFast.packedGroup 6 0x69401f802f02d2075403283650afa43040cf80a880cb02a48df80a708f20c8432488f309524b5403240a784b202a201fc0a902d200bc23283ff007e0964884403f87fe075421580a911960c8401f88f3095205340968065833e0192049c21103d10216005803c805b126c0424007800e00b40c9821d00460c540ea8ce108561b8c10e831500460e74617882d0fa20ea2003c00700db07dc5fc40078206064c0168ce9173e180c1ef828b195e008c0ea8b3f0a22189c598817307e63334471814111ae034c06085310dc6337c07d8caf1662239c4b388e313ae23ac1f9862703b62a1c1ce80a31c5e06b4416876d032e0b943d6884901521d1c37f86f91f9a02d4286807b1926001c04985c908820c1c453875d13ed001605180db0a2206ac036800303aa035c00283c1087e0c348c3837f141a067c36a80a70195035e28880d681b7028c045c06d00060754045916901b6461c2be819f2159036e001916900da05a44a383ff0395022e00181d500da46441ff918506fe067c8cc857f03c101b606d8021814615dc1c381ab034a067c3d8808b01fa207413080210692038c190806d21520cec64a40e380da429206dc00303a9035616e836b038103361da83bd04d5032e22f8b3a816f2ccc0b98b04816b148477740ad8a4e031c82788f8814f06ac1be40a18be2192c97880ce812b03f40de82f4811b1afc0b7407d8422124c2dc4077853203c4116407199ee31245d68a3719d500e60fa8039133901b62be812d012a4632034c1f7160901968668465217d017e06a8b3f01962c4202dc05b1f1e1024760405b88aa0f0475f405383a20f040e38f88809701b418681c71f19010e112818880730ecc16d4005800a01dc00189de800b0014012c45f08c62d02002c19f0972075409580050d7a016c36187490209001603481d5025607bc16f81a5020606ac00280390102009201cc04b04f20194959402580d207bc16f81d502561fd40d28103035600140fb804b085e21a4189817d1bde009404c82d6804b07546f780eb0546038c14680530e7e2524133822f074a0af407d8042800b01a40f781d502560b7c025920f09d61a5c4b0807d01020d2c3fa817d000a0c4c37684af081500161a7848100d213ac23f80390096483c0bb84d503de07dc16f80870fee03bc90380710226493c14483fd01b6017c12c8005011a1574094802505e60582046c5ed0c360e9415e812712a222e41fd88d7175a34545838c488103150c3af834080fb07bc401880b056e299a034c04b09da0d5421b879502690196921822f020a1d1402dd1d30afa435202bccf700ab21c467a404399ea1c1461e40418606046a018c575016d007e0fa884a8027007c204801f0086004c22a91d4803f004c0218f2b07823cd2009c04304ae010c1258043002600c402088af00e607fc0fc8103003e05bc07e82f506ce03744ce82dd0806035200fc691099e05bc0a586650336007a020d2b9008100c695c8013008600c4020c4091f2500c6039869100821af40af81f900ae07fc00980310086207441087f7081206b40fb8055099e17b4152805b04b6462202dd1e120ee46b419280310692444c59382f302320d3c80b830b00c901568f091ad0fee29e41aa80b50202444c61a81968083015402092b704be20a2020c0130812010c02a80cd00820a1c0ea857f219e09248a88a79099e068483b8e8900e646b44be806923c1015602180130812444c06680411d1201cc02a8355099e016c2a687f720ee01f410691e080fb3a24039806983f2158a02ac4310a61010620492d9111e444c02a90770082478441191ad064222248a8824f2311010683b87f7055a0832009c0430026095c1328f06802714c40398d7b0086092c12b81f900ae004c79d81ad03ee040c76c81ff25723b1434884cf0bda010403489db05ea02841df92610ac901a60398d7b0bda00e40218f2b0d5e01f496c888f054a3bc46c280cd03fa3b4c2bd80690a0a029c2268bbd1a7225340a2838a80fb2d7c0ea833b19ed010609d869100e6216442d80cd0d7a0a942c48765021610c43fa8053029d004e29880731af6010c125825703f2015c76c81ff115e3cac26785ed00262d7c2ae81d506763c5476c8f3d064a3c1c12d83491929004e3fb8f150086095c12592d9111e3bc40098011064207dc19f810f054a3b4c06680411df6093c783405b83f2015e03e80ac8087015c20c825119361afc9488057083202040ff804302de14c40f984f48087242402181030f85010e02b86bf0242242464d8225010207fc00592911dca27c402d8073096a134c086834d02de4284066804304b63c1a021cefb06be1ad420c8ef10d16010c79e86790aa6271444e808c80871fdc03988230a4a010c18c892c8103071c0404121801635ea086c01100364b6c4f080e28103002c79a405783a6048402b81af048e02044f8916303de01cc22a91e5099e090c066810d178607542bf90dc821b1ad40398577044a17b42c390dd06be043447f90d1131228d433c907b256e47ba040c24703a6048402b807319362424008888f069a133c04042478242473435f92912186326c2bb89f1228a074c0f7805700e605bc3fb81f3214203341af810d066e23fc3ad84e1239e208c1c491a483e7089427e84ad0dbe05f20e9c12100ae06bc03981d308aa14c48e541d392aa) (q (ReplayFast.packedGroup 6 0x1d409d8c9b00d6018209dc02701520104202826c826345a4017806384ce0012008cc9b00c604c4008815700c30c0c0b24011804e20f40f78691111e2474035856700220c0c13792cf00c1018e07e86df0d7a0a2c1ce81510606018c0b24065804e07bc0178bc5007e0192085c6df0e2207ac0da40ff903a03f2068c02703de2484151879111660be41dc870d178a0e742688ad50d7a042a01dc0d106ce009c07f8b45007603440d183a5078604e62158b4281ff024c007803a81a300ec42a8027168a00ec1458b49034610fa01dc069166600ec5a680d10a22084407f8023169204e45a1817f059d04e603a82ce81ff2d0431583f3168a05cc594833b11ce23944b38973021a03fc16281570e4e1eb409c40d1804e034201dc13b16821cac599885900762d0c0fb8b05071a075416883a480772d0439581f7160a06cc31483f510b220d40818aff0bfa0e940fd89e1164e00ec58883071a860f5c46a88e113c61944825885d04fa09ec0b8816d0f720d743de81ed05a904f601381a2827721641b3413988c60cec5308582809f06c402740f3872203ca094c1290ce903fe0ed80fe80b3085402c40d98f82036209ac3fb0f7d04b619382b2825707d4280412983ea15ca093c1f5055d04860fa8652821f16c4162410783ea1042082c1ef09e9013e0a3804e81e707d415040d381460db205ec969117e2e845d4887b10ea2eac5d680bd01a62e3c17783e913ba2e12069c969122e23ac4b1890701a62e141b0870713e60e7c97140d383ea081c3298b9918ca2dda05ecba101f607dc5bb406f804e179404b815e80ab1f5c364802e804f084c10e8055004e0ac202dc3a117f900660d8853b00322efa013c055044a040c1098b77043a0af40fd8be907ae06c4603883517f60cbc0ea802717f218042528a3711a62f4446a83a1147e2ff2013c21300aa08746038bfb0e5608940818b77065e058c15e81d5004e17f402d8bfd12ce0f0c4f4817917dd009e1978055044a040c1098b77043a0af44f08bd1018a009c5fd8c070e5607ec44381d517d623544f1817917de0f0c5fe823300de10aa02dc055044a0754109861b0bb617042fe850717fa0cec3c88c7e804f0cbc02a8213043a009c3f58c06804f084c02a821d057a07ec02a81030426186c5fd816316ee2fa41eb802717f2278491c8bd080ab0cbc02d821d00aa1cfc1098113110e030c0fc902303ae057202dc21d06ce087402a873f0426044c02d80f30241016e02d805510ea31da02dc05b0426087402a8a570c3611440f388e712ce02f45b284b10fde0e944f08b3e817b015410e82130e7e044c082405b8426087402a84510e7e044c1818ff703f21d347f84055865e087402a805b19ed01be051806e80b7040c10e80550c3603ec2908bad00b6312406283db1b31016e081821d00aa2eb42e8805b19d6098c37b87030822345202dc2830a4203ec112821d00aa07544f080dd1a2a02f402d8b5501120fbc1ca81f9060208cc1e69185020e0cea02dc225020608745d6860307be07542ed88e311ce235c4eb89670ffe1eac0a0805b068208243b69088817b087402a89e11a2a0a0c0818bad0bbe02f404488e311ae034c05c8e8680df08942ee85d10422073c11f817480ab0154197405b8422228202ac10f0242015402d82a3025233b202dc103021e2e840908055024e30f406285d10bb604a467687910ade15ac0d2812b02862f1426e806f09d2016a095c791185d04a61128103021e2e840908055024e30f40fd8c9503aa17444d382cb11aa32c4470829a824f07ec64a822502062e840ea85d10cda0e8461684110e1e04fc165842b1962014636b80508243087408e410f87f62ed447489eb11ce259c07d861b0e56217411281d50a4215ec03d410598f633dc079c1f920cd032e1ce813c80ff032c054406d800e01b41078ceb00fe21d4673407f800e01b40fb8bf9041e33ac59f8103173e07ec64982e919be1cac07d82450272238c2e088d7137a350c61d83a119c101b62988cdf00fe0754311806c80ff337c2888b3f0206001c5cf81f717f203ec07980750046215467082eb19ce32bc33889bd192630ec147836b04720e5c3c5870f08ce1b6c03f40f399d60fec2078ce70e562cfc0fb839d0dc620b45fc87ad030a0912036ccdf01e633ac395806d020a32ba036c38d00d9041666f8ceb0e562cfc0fb839117f20fec122840f11d2339c4f586e3184903ce66f80a3000e087408780f301520414657828b040e11a411a812114d610b406a4105800e07dc5fc8103173e041467082cb0b460f1a082c00703ee2fe459888e51246224c64987b71256339a079cb3f000e07dc5fc81f510961b8c6738121195e168c079810519c1048600381f717f208741038469046a163c61d8735144631b2087cb3f19be001c0fb8bf901f603342bb8511087a115c0868caf05e210041c882c30f010436598817311ce239422d896712e6172403d85830e4e1eb417a41059126324a080c4731add03fe07f8a3281e31ea42a581c281df03bc68040778a6201da077c87119fd01be0378c9a81c7087423440d78532065424c40cba14225d2060c7f7023902d641d86830e120b74032c4cf00c9029e0d0859880cb23dc34d85ed0ac6159a01fc06507fe00fa032cd7508123a0a01fc32b1add00ee57f8149164d00be05481ab0076) (ReplayFast.packedGroup 6 0x7dc0128069005207540118cf7033614c45fd83fb0c5a040c28f88d513c6402c3bb4069804a075401180690112040c0384089804a0754014819b0a6201ee083870f02b230b4093807a80d30094014819b0a620754015854700d2041c3878159185a01ee36e844f0fae029c2ce4069805614e40128029033614440ea82d103f607dc0368629106a05c42528be917fa2f442fc80c907aa4a4c1d783a7075a04ba015c0250052066c29881d500da05c4015815903ee2f4451b822a8057113c04b4029804a00ac0f780750a22075409e800f073a008c0fb82bd02061c7403480fb0112239c474896713d6023c438872b07f604d403d80f10f5a10f462388290b3220b4014814b0d1e06640c681830f52085491486d90826044c40582c0811f00940ea802303ee0af4015813d001e01a404488e313ae235c1ce800302061c7468a83df0c060494624808f0026212438b87110eda263c414408f804a075409e800f004632f41f9808911ce259c07d81ef00ea14443a3807b081206ba034c02503aa008c02b402b804a075401181f7057a040c38e800700ae06a40b88068804b00940818ba8804b00ac16981110126037442a81290e8e07dc67980251972089c047813b828605144738967081201ea094ccf301ba0444049809503de215400181f700ea004c11384dd0fba03c40548c450e2e1c4404d4111800e344438183df017a33ca015c1d503ee00aa020ccf319ce28dc622402b808200ac158811d01f618ac0de82e9020605e40bb402b8082033409d810707d21c3c38a8111067a0bbc2f4809b266e1cf425e9317000600ac09480770152077411d81a1068504ee42a80410206017c02e87dd027e33ca02ecc19181e2f5c51b8b7e808327840e08c0319e621543ee8093004a03ec0d7813b010e239c4b38095004a27840fa8075025a0bb402080a9058a10f402e41c1856206f408e813f020600ec5d441bd87f6344a0c4c3db018a03c414e816082ab0f6c0c4408583aa0af45988085209632f2042c085057902be61f81551a0102160ea8173068e21c465e403d810a471c204803c815702ac00580ae80ab0e7402a882c827300b44848298817b04e47d7818a80df0764037898f095a0382004c0bd001103c60ef8008804f009c07840a1804e02820d7ceef001102b60568008816b009c05a403180620022067c027019d0676013819c8353098c00441a3898a00220cdc02705f1039e0738008832f0824004412382460022047c08f001105ee0bd8008832b009c27e4029804e00a20c9c3e30011062e28d800883130a7c0044187804e0c520c2c1c5001105fe1b1800882b7056c0044089811200220a9c153001104de013813682f314240044091812200220bbc417001105c620a800882df273c004416d937200220b4c9a50011059e3be800882c708dc00441618fca00220aec2e1001104ce0138132829f0914004414d804e158a04bc027012d052e01387d8828f27bc00441459cea00220a1cc65001104fe733800882772ed4004413991a60022092cb07001104865f980088233009c992410f804e276205dc0bb001103d607a8008818b031400440fb81f60022064c0c90011031e063800881f3049400440f782320022070c0270bd902fe4de8008816f14840044075804e0802034c1671a2901460048c7700a203e41fb85be80a300244d08c76809f24f4004403b80120314622400980d2040c0ed800910b20e9401d8b3f15fe013c5a2805100ea2c44512823d11aa2c6c47080f3017d01d6004885906ce0e941d0813880a3013c5a28aff001221641d2836700762cfc5a0872b146e0e345888b3302b230b4083870f00a1013e013803b167e2bfc30080090c5a0fec42c8367074a07ec59382f90a220b445a18d4311aa278c5a0872b20160792004c009169a2d24167817f1686013c03a81d4809f013c5a08aff016e048409d8b10816f2bfc582817f1686224c593803b167e28dc10d8b11040e2cca027c17f1686224c593892906122c14200821b166500265a6804f02060022027c027027e00ec59f82f90ede0564090851116822c6c3e880e11609002657f803b167e2d2c38180091686013c0d48b26809f043c58d8023168a0a2c01d8b3f009e2c1405b8186809f00241458b33021e2c6c1f88aff16960f7c01d8b3f0e0620cc09f802301da25dc01389050d861c9c20381b9168a2d0c29d8b1b00762cfc30081b1107a0ba45a08bb3198234b425286230b9e0d44377830512720b1c18781ff22b50026013810f16362d2c57f8023168a0a2c01d8315009e2c9c29886e30011013e59983f107be20cc01d8b3f03ee2c1405b80bf0c4e03dc66688e311ca09fc4eb8923009e24ea087c02700762cfc5a5870315fe04fc0118b45080a0b140a8828316821b7c0a180b9028a062c15f83e1164e051c5a18315021e14c42168c210151051e419860103621dd41404145860204fa0a1c023168a2d04311803b167e129417483df0e0620cc30081b105224a4c4af85390a76237c5a181cd021e05041a0413f9622040c57f813b80762cfc51b8b4081b7009c36181fb05d207d41818cc11b22027406d82dd0dde4c948fc818f003a03c2098c6ef0e71044601383e90a82044207ec1310276326c07e81bd10ca0182096c02703de0a14107812d09ba133c0cd412d825a01d4098412d825a)))) (q (q (ReplayFast.packedGroup 6 0x8c00d81b9036e02440d5807305ce063c1cd87c3004a031c2618ba11cfe372407d847c804b362c6ce82771b49008e00882c5001e15dc00286e302a2005434f81ff01ad006e00882c5001e15dc00286e302a2005434f8735143a1dec41e800101c20da400d8022803b00143718011058a1cd400a8a1d02a21a7c0ab877b001e15dc978801d004706ac0c740158022005400282c505c605d200ac39d00220b1439a80d3000900460028c2f000a1b8c00a8777103e40d400880ed0226028c0ba802304e5004600a80050eee40d440f80110dc620f4000809d0dde028c0cc8b7103ee086405480b30a9a053410f8d4d1ba636f46d98983115a13da00ac0050dc60a2c0078577004a07d40fd82850f221e3c3c1802905ea08c40da87d1103e047c15c870f004e0c0c00a82231f8d00a601287830f220e7414280050dc600040078577105a1f440ac80da804b07dc1ce80050146009400286e3105a027437888610fa2044c05980290002497c003828b107a003c2bb827304e20c0c15482a7042a17840c3807d031e007432a83d11b1209746e44029800a1b8c145800105d2003c2bb84571f821b1c08a80eb015244d403e4025800a1b8c145800105d2003c2bb82f501da207c08980b3004a115c7e180eb00fa02a2012c005014603b408982f5103e0014371827304e2008e18182a90556064a010c78f05b90046007857703e20b9417a4005800214c40c380b1001e15dc065802d00420ba421581f7033e00c408980ea80030004008800f027a001421580ee800b04f400280218516003c2bb80cb02a2055c16286df178a0814017400583ee0a2c00081ef00ea1444007813d0166001419d8623085632cc0868bfc800b000409e800f085633b2000c01103de01d4288800f0aee04f4065839d096a040c0fb80010dbe008441487ad000a0a2c035856501661b9c0118cf519622a3c5d08bfb18de20cc30181b10c4e0fcc0b98b3102fe05ec0a98ccd11c6239c4728087187a02e405d81411226248c08580590682139c0098c950a7208a442286ff060e24cc4c384aa804702cc089800f0676188c80d8025021a30140118bda804b32ec62f8023908a1cbc80b86e92031001600881ef03ee0af402b80fb001e189c081871d000204f41ce86df004220a435e87ad00ea14442bb80251a2a180c05f8c4907be00140cb896312d2235c47581c916aa02140f1814114ae0c4c14b82330d0e037c0b5830110161e0418582ba800b07bc09e839d004220a43d6801103ee0af402b802502061c7403a851101f6345430180bf1892003c2bb80cb0046000436f86bd02be1c9c0618803060205f400283cb02ca067404040258e56053c9028134804707bc03a8511017205b40b48d14804300040818011001e15dc09e80cb0f0a03fc0118025007a1b6415b84ad0042041405586e910160bd4041871d10b603146244021804a04f41ce800f03de15dc065800101fe1b7c01080230db20adc256802b035a05ac0fb80750a2202e401482f502ae0b6c39383ef0166003c07c88b711c21ebc594819717f500ae2b0819901c204240058100805300941ce81ad03de05ac00881f7057a02e403a851102b6015a012c0630001008e0088001027a1b7c01080ff0f3207bc03a84cf253615a42ae8133019e048413381f7001e15dc09e80cb073a06b4080922d0812373407b8d9e80431b640af4001801e15dc09e80cb073a07bc03a8bc5005e20b43cc85690862008403281ad000201e4138402183de01d409e800f0aee032c01784dd099e0e744168bc50022067c01081331082064410183ff1d161d14744402181320292008c1f701a2278409e800f0aee07bc010819f00ea20ec0658065002222cc36c85c307660edc1dc80b500c20594127802303020a5c10b854b02323232011c39d03de003c2bb82d905fe3d04098810f1051008606888b3001e15dc09e80cb073a008c0d6809f256600bc13380208047003c2bb813d01962784068883b03de01d40d28065002210ac057400f801e040c012802b027a0e7401488b303aa0b440fd883b03ea010a007c025005604f40ea800f0052000c0fb89e100460b440578103073a22cc0cd851103f607d40d6816b031a00dc484814b009a1b642e1834b07a6004c01f814917422eb45c28b77173220d41fd904b0366056c18388e905260ec201fcc95172e2fa461880c502b500de09e839d105a164401f8036809b00940ea8029000600ac09e839d035a0634484814b009a004c36c834a809b00940ea8029000600ac09e839d035a0634484816b03ee278401182d1015e040c459819b0a2207d437b811f05ba0f4c1dc876d01fe01bc0dd8539009a02e40828419111e08ec6c2805500be2e145bb829501f63e8a02fc5fd039246742ad40559742031461e404d80aa056c0268ba080ab08ac026c11700160612021c2c90332065402185e3026e0cfc02681050e1a0d2c4c7864100a900de2c8858900dd00ae012802903aa0b440fd802300d21bdc96d810700be01c401b883500da1c1c61e8b85187e18a401584a503622efc2fe8539197d01a6081802503aa00a40cd853100d2008c03d82d112de1d2428881fb107607d4074805f00e21cac42d8c9519be2e8428f85f9029202b446d808712b61b8c26584c91b4a3e742518419214202a2034c0250052066c29881d500f6) (q (ReplayFast.packedGroup 5 0x5400888190182003c09e80e705d201b461e851f0c02055438382410032236c05f83bb006a0f94118890b12b626c407a83ab192a1c9c264820b00921d5c2118c330891005600881bf002e006c29880151542134c26f8001000e14c40f7831b0182003c04a80fd050a00e4001807e802b006c00b8011037e015400080070a6200740608015001d008609682ec803b00040038003003a03040078815007204b476180d501c900760038001012a030200dc017002206fc00d801d09e22a8401980450271007607480e7000e014c046804a803701d40f783270161005e0088001003601d429884dd001e1c3438980c1000e025407e809b002e019a00dc1ef03ea1c8200cc2ef0032337a008c001002201b4060800f05ee041c20286f70033013c637401193c2003e18b8000800f1fdc000c1030002004406e8ba9003207dc113800f000e006c0b7815d0e4e038c3ee401b820600040088ba907be3442007c1ef001e144403a400f8032004400081f7044e03ec081800f0c462ea406e813d0676043465c80e3046a1f7c393819712c625a41c888d711d61ed40f18d1118ee05ac0928047046631143c0895c803300046794011800207dc0088c19056202dc14280cd0032278408383e90442303c37b801a803300040fb80110562040c0fa800f0aee017409e8075002b04b417680fc802300046798019002a0f5c00880150046008400e40238002010400a402181f6005400080b7188a288c07880bf18ee1f742fe800d19f9006600a8001003227840fb802118320ac45f68bd7016e224c1f28bfd05de17f426380be804300644f08001001e189c010802318a6329444983e51a6e0bbc2fe817b190d008e000801913c2311400081890dee0dac64e40218032278400ec001037a047401d813e803300040fb801906d61bdc00e811d056200540d48ce6803b0dac37b83e505d200040fb82ef19ce006e000810300362eec5bf89991729006e00080c700a2300a00cc0011939005608180011751004600089e1020e006c67340058e4e0b12000c1030002001400c8ceb002207ec650801500e22eb408383d700371bdc05e401983ee005400881fb000201b400c817117d1006641a800f002a188c0088001020601b40b88b77034628dc00c805b17a1005600881fb000a00040078cdf19ee325431281f717f6040c5d0816302ce235463788e1166203cc6584011800a0044081871c80230004003800500ae00441ef8703017900460028001000e015c68a817104a5001600286e300220b1439a8015143a069c000801102a2005434c8021000e001437182c50e6a287434f869d0ef6003c2bb8571003a) (ReplayFast.packedGroup 3 0x5bc1cf813e8007001c002800f012a000c0368077010e048a001c009000207bc03a800f05fa21ec05b80fb10aa000c00584dd00261d1c006813b1975003600389e10041002e003800f012a03ec05480d91da2002c8064009800210fc0ea40058002003c43a8103002a2eb40028b9905e2038c008872700122e7c0068a23171d003611a87df01c6215441d8047003e003409580a114290026003800f01f618ac00487ee800b0004081801503ea21d45d6800f00ea050c4738967000a2e7c4f08211025a11845d14005801e03ec31589990fde00145c7400f801e040c5d040158ec20002008c3eb07d22e12007c001037e))) (q (ReplayFast.packedGroup 2 0x40c0d18bdb16ee2fec1138147047a22e45e88959020e1bdc0c5400b800e0014005820f13c204f42888303012a0034045811a800b001c002400b800e000c11340058562000e0008007001e02dc00280fb0c5621d4005806d027a000c06e89e1189203140c480bf02c21d1c91b400b800a003c06381a90e8e) (q (ReplayFast.packedGroup 1 0x2c202810316ee278411c813d17d204b40048bfd10aa19c45f7400d800e000c002800b080a040c5bb8bf917f6089c17b89f48017001c001800b17f2) (ReplayFast.packedGroup 0 0x7dc0018007044e0004001800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39649 : (runProg 6 (evenMask 217) (s39649,get4 s39649 0) p39649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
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
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h32 h44 h56 h64 h72 h76 h80 h84 h96 h103 h108 h120
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R u44 Z3058 44) 64),Z7120,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4010 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z5263 u32 32) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2338 45),Z6256,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z129 65),(R u64 (R u56 Z3281 56) 64),(R Z7308 u24 24),(R u65 Z129 65)⟩,⟨(R u29 Z1057 29),(R (R Z4514 u32 32) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1837,(R Z5559 u103 103),Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z6564,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z321,Z3505,Z7512,Z321⟩,⟨(R u84 Z1228 84),(R Z4758 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1989,(R (R Z5737 u32 32) u96 96),Z1989,Z1989⟩,⟨(R u56 Z2747 56),(R Z6820 u24 24),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u76 Z541 76),Z3730,(R Z7649 u24 24),(R u76 Z541 76)⟩,⟨Z1412,Z5071,Z1412,Z1412⟩,⟨Z2209,Z6018,Z2209,Z2209⟩,⟨Z2972,Z6986,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3087,Z7147,(R u65 Z27 65)⟩,⟨Z927,(R (R Z4148 u32 32) u96 96),Z927,Z927⟩,⟨Z1735,Z5301,Z1735,Z1735⟩,⟨(R u45 Z2386 45),Z6410,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3339,Z7328,(R u84 Z183 84)⟩,⟨Z1124,(R (R Z4533 u32 32) u96 96),Z1124,Z1124⟩,⟨(R Z1870 u108 108),(R (R Z5607 u32 32) u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2574,Z6664,Z2574,Z2574⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3574,Z7543,(R (R Z374 u16 16) u24 24)⟩,⟨Z1321,(R Z4823 u72 72),Z1321,Z1321⟩,⟨(R u56 Z2040 56),(R Z5762 u103 103),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R Z2784 u120 120),Z6844,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z3794,Z7688,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1470 29),(R (R (R Z5140 u32 32) u96 96) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u44 Z2244 44),Z6070,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2993,Z7029,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 (R u93 Z3151 93) 109),Z7202,(R u1 Z44 1)⟩,⟨Z988,(R Z4222 u103 103),Z988,Z988⟩,⟨Z1782,(R (R Z5458 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z6456 u24 24),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩⟩,⟨⟨Z258,Z3401,Z7356,Z258⟩,⟨Z1146,(R Z4558 u103 103),Z1146,Z1146⟩,⟨Z1941,Z5669,Z1941,Z1941⟩,⟨(R u113 Z2605 113),Z6723,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,Z3633,Z7589,Z459⟩,⟨Z1353,(R (R (R (R Z4851 u32 32) u72 72) u96 96) u103 103),Z1353,Z1353⟩,⟨(R u109 Z2110 109),Z5851,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6887,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z688,Z3848,Z7736,Z688⟩,⟨(R u93 Z1491 93),Z5175,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),(R Z6121 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3019,Z7063,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3255,(R Z7232 u24 24),(R u1 Z91 1)⟩,⟨(R u84 Z1031 84),(R (R Z4378 u32 32) u96 96),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1821,(R Z5524 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2510 113),Z6498,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z293,Z3460,(R Z7489 u24 24),Z293⟩,⟨Z1180,(R Z4648 u103 103),Z1180,Z1180⟩,⟨Z1964,(R (R Z5718 u32 32) u96 96),Z1964,Z1964⟩,⟨(R u84 Z2670 84),Z6769,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u76 Z501 76),Z3680,Z7610,(R u76 Z501 76)⟩,⟨Z1381,(R (R Z4880 u72 72) u103 103),Z1381,Z1381⟩,⟨Z2172,(R Z5982 u24 24),Z2172,Z2172⟩,⟨(R u113 Z2927 113),Z6949,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z745 u16 16),Z3879,Z7788,(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),Z5230,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),(R Z6186 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3041,Z7099,Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u44 Z3062 44),Z7128,(R u1 Z9 1)⟩,⟨Z883,(R Z4015 u72 72),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5271,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2358 109),Z6280,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z148,Z3319,Z7312,Z148⟩,⟨(R u93 Z1082 93),(R (R Z4518 u32 32) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,(R Z5564 u103 103),Z1848,Z1848⟩,⟨(R u49 Z2531 49),Z6584,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z340,Z3530,Z7522,Z340⟩,⟨(R u29 Z1260 29),(R Z4777 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1999,(R (R Z5742 u32 32) u96 96),Z1999,Z1999⟩,⟨Z2754,(R Z6825 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z545 76),Z3737,(R Z7655 u24 24),(R u76 Z545 76)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u32 32),(R Z5094 u103 103),(R (R (R Z1438 u12 12) u20 20) u32 32),(R (R (R Z1438 u12 12) u20 20) u32 32)⟩,⟨Z2231,Z6030,Z2231,Z2231⟩,⟨Z2978,Z6992,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3101 u108 108) u128 128),Z7158,(R u65 Z31 65)⟩,⟨Z954,Z4156,Z954,Z954⟩,⟨Z1750,Z5312,Z1750,Z1750⟩,⟨(R u45 Z2396 45),Z6418,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3355,(R Z7334 u24 24),(R u1 Z201 1)⟩,⟨Z1133,(R (R Z4542 u32 32) u96 96),Z1133,Z1133⟩,⟨(R u45 Z1885 45),Z5637,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2578 49),Z6678,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3582,(R Z7567 u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1327,(R Z4828 u72 72),Z1327,Z1327⟩,⟨(R u56 Z2049 56),Z5786,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u56 Z2793 56),Z6850,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u76 Z605 76),Z3811,Z7697,(R u76 Z605 76)⟩,⟨(R u29 Z1476 29),(R (R Z5145 u32 32) u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u44 Z2250 44),Z6082,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2997,Z7043,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3183,Z7206,(R u65 Z64 65)⟩,⟨(R u84 Z1019 84),Z4244,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1788,(R (R Z5463 u32 32) u96 96),Z1788,Z1788⟩,⟨(R u49 Z2490 49),(R Z6464 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z263,Z3413,Z7360,Z263⟩,⟨Z1161,Z4568,Z1161,Z1161⟩,⟨Z1947,Z5699,Z1947,Z1947⟩,⟨(R u113 Z2615 113),Z6735,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z478,Z3641,Z7594,Z478⟩,⟨Z1357,(R (R (R Z4856 u32 32) u72 72) u96 96),Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z5954,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6895,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R Z694 u16 16),Z3855,Z7742,(R Z694 u16 16)⟩,⟨(R u93 Z1495 93),Z5181,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),Z6130,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3024,(R Z7083 u24 24),Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3261 u128 128),Z7238,(R u1 Z101 1)⟩,⟨(R u84 Z1035 84),Z4403,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1825,Z5531,Z1825,Z1825⟩,⟨(R u113 Z2514 113),Z6516,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3465,Z7493,(R Z297 u72 72)⟩,⟨Z1186,Z4664,Z1186,Z1186⟩,⟨Z1968,(R (R Z5723 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u113 Z2708 113),Z6793,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z510,Z3688,(R Z7634 u24 24),Z510⟩,⟨Z1394,(R Z4887 u72 72),Z1394,Z1394⟩,⟨Z2182,Z5988,Z2182,Z2182⟩,⟨(R u113 Z2939 113),Z6957,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z750,Z3884,Z7805,Z750⟩,⟨(R u93 Z1535 93),(R (R Z5236 u32 32) u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2325 109),Z6200,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3045,Z7105,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3067,Z7135,(R u65 Z19 65)⟩,⟨(R Z906 u20 20),(R Z4023 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5284,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2362 109),(R Z6356 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3325,Z7318,(R Z164 u20 20)⟩,⟨Z1101,(R (R (R Z4522 u32 32) u96 96) u103 103),Z1101,Z1101⟩,⟨Z1856,(R (R Z5598 u32 32) u96 96),Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6596,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3538,Z7533,(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),(R (R (R Z4802 u32 32) u72 72) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,(R (R Z5750 u32 32) u96 96),Z2030,Z2030⟩,⟨Z2770,Z6830,Z2770,Z2770⟩⟩,⟨⟨Z550,Z3756,(R Z7661 u24 24),Z550⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5108,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2235,Z6046,Z2235,Z2235⟩,⟨Z2984,Z7003,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3105,Z7168,(R u1 Z36 1)⟩,⟨(R Z960 u20 20),Z4184,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1756,(R (R Z5432 u32 32) u96 96),Z1756,Z1756⟩,⟨(R u109 Z2411 109),Z6432,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3375,(R Z7339 u24 24),(R u65 Z227 65)⟩,⟨Z1137,(R (R Z4546 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u109 Z1917 109),(R (R (R Z5655 u32 32) u96 96) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2588 49),Z6683,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z429,Z3591,(R Z7572 u24 24),Z429⟩,⟨Z1332,(R Z4836 u72 72),Z1332,Z1332⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5804,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2803,Z6854,Z2803,Z2803⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3829,Z7706,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),(R Z5149 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 Z2259 44),Z6096,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3005,Z7054,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3206 u128 128),Z7217,(R u65 Z68 65)⟩,⟨(R u84 Z1023 84),(R (R Z4326 u32 32) u96 96),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1800,Z5474,Z1800,Z1800⟩,⟨(R u49 Z2495 49),(R Z6476 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z270,Z3427,Z7366,Z270⟩,⟨(R Z1170 u24 24),(R Z4591 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1953,(R (R (R Z5709 u32 32) u96 96) u103 103),Z1953,Z1953⟩,⟨Z2628,Z6742,Z2628,Z2628⟩⟩,⟨⟨(R u76 Z488 76),Z3649,Z7600,(R u76 Z488 76)⟩,⟨Z1362,(R (R Z4860 u72 72) u103 103),Z1362,Z1362⟩,⟨(R u44 Z2140 44),Z5962,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u56 Z2852 56),(R Z6920 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u80 Z710 80),Z3866,Z7761,(R u80 Z710 80)⟩,⟨(R u93 Z1499 93),(R (R Z5211 u32 32) u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),Z6139,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3030,Z7087,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 (R u56 Z3266 56) 64),Z7254,(R u65 Z115 65)⟩,⟨(R u84 Z1039 84),(R (R Z4471 u32 32) u96 96),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u44 Z1829 44),(R (R Z5535 u32 32) u96 96),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2518 113),Z6534,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z302,Z3491,(R Z7502 u24 24),Z302⟩,⟨Z1193,Z4684,Z1193,Z1193⟩,⟨Z1973,(R (R (R Z5727 u32 32) u96 96) u103 103),Z1973,Z1973⟩,⟨(R u113 Z2720 113),Z6801,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z529,Z3716,(R Z7639 u24 24),Z529⟩,⟨Z1402,Z5058,Z1402,Z1402⟩,⟨(R Z2186 u108 108),Z5996,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2958,Z6967,Z2958,Z2958⟩⟩,⟨⟨Z776,Z3889,Z7835,Z776⟩,⟨(R u29 Z1564 29),(R Z5250 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),Z6220,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3049,(R Z7110 u24 24),Z3049,Z3049⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u44 Z3071 44) 64),Z7141,(R u65 Z23 65)⟩,⟨(R u84 Z922 84),(R Z4032 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1712,(R Z5289 u103 103),Z1712,Z1712⟩,⟨Z2381,Z6382,Z2381,Z2381⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3331,Z7323,(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1117 u24 24),(R (R Z4527 u32 32) u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1865 u108 108),(R (R Z5602 u32 32) u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2555 113),Z6620,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z354,Z3563,Z7537,Z354⟩,⟨Z1307,(R Z4814 u72 72),Z1307,Z1307⟩,⟨(R u56 Z2036 56),Z5755,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2780,Z6839,Z2780,Z2780⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z3773,(R Z7665 u24 24),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u84 Z1454 84),(R (R Z5127 u32 32) u96 96),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2239 u108 108),(R Z6055 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2988,Z7022,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 (R u29 Z3125 29) 45),Z7178,(R u1 Z40 1)⟩,⟨(R u84 Z970 84),(R (R Z4211 u32 32) u96 96),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1762,(R (R Z5454 u32 32) u96 96),Z1762,Z1762⟩,⟨(R u109 Z2424 109),(R Z6450 u24 24),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z247,Z3393,Z7344,Z247⟩,⟨Z1142,(R (R Z4551 u32 32) u96 96),Z1142,Z1142⟩,⟨Z1931,(R (R Z5660 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2600,(R Z6719 u24 24),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z446 65),Z3596,Z7578,(R u65 Z446 65)⟩,⟨Z1347,(R Z4843 u72 72),Z1347,Z1347⟩,⟨Z2083,(R Z5822 u103 103),Z2083,Z2083⟩,⟨(R (R Z2834 u103 103) u120 120),Z6870,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3837,Z7725,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z5164,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6113,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3012,Z7058,Z3012,Z3012⟩⟩⟩,⟨⟨⟨Z87,Z3211,(R Z7227 u24 24),Z87⟩,⟨(R u84 Z1027 84),Z4334,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1815,Z5506,Z1815,Z1815⟩,⟨(R u113 Z2506 113),(R Z6484 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z283,Z3454,Z7373,Z283⟩,⟨Z1175,Z4620,Z1175,Z1175⟩,⟨Z1960,(R (R Z5714 u32 32) u96 96),Z1960,Z1960⟩,⟨(R u84 Z2663 84),Z6759,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u76 Z497 76),Z3672,Z7606,(R u76 Z497 76)⟩,⟨Z1368,(R Z4865 u72 72),Z1368,Z1368⟩,⟨Z2156,Z5974,Z2156,Z2156⟩,⟨Z2893,Z6929,Z2893,Z2893⟩⟩,⟨⟨Z722,Z3875,Z7773,Z722⟩,⟨(R u29 Z1507 29),Z5221,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2317 109),Z6154,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3034,(R Z7095 u24 24),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 (R u56 Z3272 56) 64),Z7262,(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),Z4503,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1833 44),(R (R Z5540 u32 32) u96 96),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2523 49),Z6550,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z308,Z3498,(R Z7507 u24 24),Z308⟩,⟨Z1197,Z4732,Z1197,Z1197⟩,⟨Z1983,(R (R Z5732 u32 32) u96 96),Z1983,Z1983⟩,⟨(R u56 Z2736 56),Z6809,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z535 u12 12),Z3725,(R Z7644 u24 24),(R Z535 u12 12)⟩,⟨Z1408,(R Z5065 u103 103),Z1408,Z1408⟩,⟨(R u44 Z2191 44),Z6010,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2965,(R Z6979 u24 24),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R (R Z4006 u32 32) u72 72) u96 96),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1568 29),(R (R Z5259 u32 32) u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2334 45),(R Z6246 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3054,(R Z7115 u24 24),Z3054,Z3054⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3059 64),Z7122,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4011 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z5265 u32 32) u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2339 45),Z6260,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z130 65),(R u64 (R Z3287 u32 32) 64),Z7309,(R u65 Z130 65)⟩,⟨(R u93 Z1070 93),(R (R Z4515 u32 32) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1838 44),(R Z5560 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2528 49),Z6578,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z322,Z3506,Z7513,Z322⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R Z4760 u72 72) u103 103),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨Z1990,(R (R Z5738 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u56 Z2748 56),(R Z6821 u24 24),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u76 Z542 76),Z3732,(R Z7650 u24 24),(R u76 Z542 76)⟩,⟨Z1413,Z5090,Z1413,Z1413⟩,⟨Z2215,Z6020,Z2215,Z2215⟩,⟨Z2973,Z6987,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3093,Z7148,(R u65 Z28 65)⟩,⟨Z934,Z4150,Z934,Z934⟩,⟨Z1736,Z5304,Z1736,Z1736⟩,⟨(R u45 Z2393 45),Z6412,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3341,Z7329,(R u84 (R u76 Z187 76) 84)⟩,⟨Z1125,(R (R Z4534 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1871,Z5618,Z1871,Z1871⟩,⟨Z2575,Z6668,Z2575,Z2575⟩⟩,⟨⟨(R Z375 u16 16),Z3575,Z7544,(R Z375 u16 16)⟩,⟨Z1322,(R Z4824 u72 72),Z1322,Z1322⟩,⟨(R u56 Z2044 56),(R Z5763 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2785,Z6845,Z2785,Z2785⟩⟩,⟨⟨(R u76 Z599 76),Z3797,Z7691,(R u76 Z599 76)⟩,⟨(R u29 Z1473 29),(R (R Z5141 u32 32) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2245 44),Z6071,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2994,Z7039,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3158,(R Z7203 u24 24),(R u1 Z45 1)⟩,⟨(R u84 Z1016 84),Z4227,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1783,(R (R Z5459 u32 32) u96 96),Z1783,Z1783⟩,⟨(R u80 Z2470 80),(R Z6458 u24 24),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z259,Z3403,Z7357,Z259⟩,⟨Z1147,(R Z4560 u103 103),Z1147,Z1147⟩,⟨Z1943,(R Z5681 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2612 113),Z6725,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z465,Z3635,Z7591,Z465⟩,⟨Z1354,(R (R (R Z4852 u32 32) u72 72) u96 96),Z1354,Z1354⟩,⟨(R u109 Z2115 109),Z5867,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2839 u103 103),(R Z6889 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z689,Z3850,Z7737,Z689⟩,⟨(R u93 Z1492 93),Z5177,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2300 45),(R Z6122 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3020,Z7064,Z3020,Z3020⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3258 u128 128),(R Z7234 u24 24),(R u1 Z92 1)⟩,⟨(R u84 Z1032 84),(R (R Z4379 u32 32) u96 96),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1822,Z5526,Z1822,Z1822⟩,⟨(R u113 Z2511 113),Z6500,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3462,Z7490,(R Z294 u72 72)⟩,⟨Z1181,Z4651,Z1181,Z1181⟩,⟨Z1965,(R (R Z5719 u32 32) u96 96),Z1965,Z1965⟩,⟨(R u84 Z2674 84),Z6770,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z502,Z3682,Z7618,Z502⟩,⟨Z1383,(R (R Z4881 u72 72) u103 103),Z1383,Z1383⟩,⟨Z2179,(R Z5983 u24 24),Z2179,Z2179⟩,⟨(R u113 Z2928 113),Z6950,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z746 u16 16),Z3880,Z7789,(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),Z5232,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),(R Z6187 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3042,Z7101,Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u64 Z3063 64),Z7129,(R u1 Z10 1)⟩,⟨Z900,(R Z4016 u72 72),Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5278,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2359 109),Z6284,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z154,Z3320,Z7314,Z154⟩,⟨(R u93 Z1083 93),(R (R Z4519 u32 32) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,(R Z5565 u103 103),Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z6588,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z343,Z3531,Z7523,Z343⟩,⟨(R u29 Z1266 29),(R Z4781 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2000,(R (R Z5744 u32 32) u96 96),Z2000,Z2000⟩,⟨Z2759,(R Z6826 u24 24),Z2759,Z2759⟩⟩,⟨⟨(R u76 Z546 76),Z3738,(R Z7656 u24 24),(R u76 Z546 76)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u32 32),Z5101,(R (R (R Z1439 u12 12) u20 20) u32 32),(R (R (R Z1439 u12 12) u20 20) u32 32)⟩,⟨Z2232,Z6034,Z2232,Z2232⟩,⟨Z2979,Z6993,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3102 u108 108),Z7159,(R u65 Z32 65)⟩,⟨(R Z957 u20 20),(R Z4158 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1751,(R (R Z5420 u32 32) u96 96),Z1751,Z1751⟩,⟨(R u45 Z2397 45),Z6420,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3357,(R Z7335 u24 24),(R u1 Z206 1)⟩,⟨Z1134,(R (R Z4543 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1894,Z5651,Z1894,Z1894⟩,⟨(R u49 Z2579 49),Z6680,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z406,Z3585,(R Z7568 u24 24),Z406⟩,⟨Z1328,(R (R Z4830 u72 72) u103 103),Z1328,Z1328⟩,⟨(R u56 Z2050 56),Z5787,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 Z2795 56),Z6851,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z3813,Z7699,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1477 29),(R (R Z5146 u32 32) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2253 44),Z6084,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2998,Z7044,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3201,Z7207,(R u65 Z65 65)⟩,⟨(R u84 Z1020 84),Z4248,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1789,Z5464,Z1789,Z1789⟩,⟨(R u49 Z2492 49),(R Z6470 u24 24),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z267,Z3417,Z7362,Z267⟩,⟨Z1165,Z4584,Z1165,Z1165⟩,⟨Z1948,Z5705,Z1948,Z1948⟩,⟨(R u113 Z2616 113),(R Z6736 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3642,Z7595,(R Z481 u12 12)⟩,⟨Z1358,(R (R (R Z4857 u32 32) u72 72) u96 96),Z1358,Z1358⟩,⟨Z2133,Z5956,Z2133,Z2133⟩,⟨(R u56 Z2846 56),Z6898,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z695 u16 16),Z3856,Z7743,(R Z695 u16 16)⟩,⟨(R u93 Z1496 93),Z5190,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2307 45),Z6132,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3026,Z7084,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3262 u128 128),Z7239,(R u1 Z102 1)⟩,⟨(R u84 Z1036 84),Z4422,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u44 Z1826 44),(R (R Z5532 u32 32) u96 96),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2515 113),Z6520,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z298,Z3467,Z7495,Z298⟩,⟨Z1187,Z4668,Z1187,Z1187⟩,⟨Z1969,(R (R Z5724 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R Z6794 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,Z3708,(R Z7635 u24 24),Z512⟩,⟨Z1395,(R Z4891 u72 72),Z1395,Z1395⟩,⟨(R Z2183 u108 108),Z5990,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2942,(R Z6959 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z755 80),Z3885,Z7810,(R u80 Z755 80)⟩,⟨(R u93 Z1536 93),Z5242,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2326 109),Z6204,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3046,(R Z7107 u24 24),Z3046,Z3046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u44 Z3068 44),Z7137,(R u65 Z20 65)⟩,⟨(R Z907 u20 20),(R Z4027 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5285 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2363 109),Z6362,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3326,(R Z7320 u24 24),(R (R Z165 u12 12) u20 20)⟩,⟨Z1105,(R (R (R Z4523 u32 32) u96 96) u103 103),Z1105,Z1105⟩,⟨Z1857,(R (R Z5599 u32 32) u96 96),Z1857,Z1857⟩,⟨(R u113 Z2552 113),Z6608,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3540,Z7534,(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),(R Z4803 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2032,(R (R Z5751 u32 32) u96 96),Z2032,Z2032⟩,⟨Z2777,Z6831,Z2777,Z2777⟩⟩,⟨⟨Z555,Z3763,(R Z7662 u24 24),Z555⟩,⟨(R u84 Z1448 84),Z5110,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2236 u108 108),Z6050,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2985,Z7004,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 (R u29 Z3115 29) 45),Z7174,(R u1 Z37 1)⟩,⟨(R u84 Z967 84),Z4188,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1759,Z5433,Z1759,Z1759⟩,⟨(R u109 Z2412 109),Z6436,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3382,(R Z7340 u24 24),(R u65 Z232 65)⟩,⟨Z1138,(R (R Z4547 u32 32) u96 96),Z1138,Z1138⟩,⟨(R Z1920 u103 103),(R (R Z5656 u32 32) u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2589 49),Z6684,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3593,(R Z7573 u24 24),(R u65 Z434 65)⟩,⟨Z1341,(R (R (R Z4838 u32 32) u72 72) u96 96),Z1341,Z1341⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5810,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2807,Z6857,Z2807,Z2807⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3830,Z7709,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),Z5150,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2263 44),Z6102,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3006,Z7055,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3207 u128 128),Z7218,(R u65 Z69 65)⟩,⟨(R u84 Z1024 84),(R (R Z4327 u32 32) u96 96),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1812 u103 103),(R Z5485 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2496 49),(R Z6478 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z272,Z3430,Z7368,Z272⟩,⟨(R Z1171 u24 24),(R Z4592 u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1954,(R (R Z5710 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u56 Z2645 56),Z6743,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u76 Z489 76),Z3651,Z7601,(R u76 Z489 76)⟩,⟨Z1365,(R Z4861 u72 72),Z1365,Z1365⟩,⟨(R u44 Z2150 44),Z5964,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6922,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u80 Z712 80),Z3868,Z7770,(R u80 Z712 80)⟩,⟨Z1500,Z5215,Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z6146,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3031,Z7089,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3267 64),Z7257,(R u65 Z116 65)⟩,⟨(R u84 Z1040 84),Z4476,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1830,(R (R Z5536 u32 32) u96 96),Z1830,Z1830⟩,⟨(R u113 Z2519 113),Z6536,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z303,Z3493,(R Z7503 u24 24),Z303⟩,⟨Z1194,Z4700,Z1194,Z1194⟩,⟨Z1974,(R (R (R Z5729 u32 32) u96 96) u103 103),Z1974,Z1974⟩,⟨(R u113 Z2726 113),(R Z6806 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z531,Z3718,(R Z7640 u24 24),Z531⟩,⟨Z1404,Z5059,Z1404,Z1404⟩,⟨Z2187,Z5998,Z2187,Z2187⟩,⟨Z2959,(R Z6971 u24 24),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z3979 u72 72),Z7840,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1565 29),Z5252,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2331 45),Z6228,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3050,(R Z7112 u24 24),Z3050,Z3050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u44 Z3072 44),Z7142,(R u65 Z24 65)⟩,⟨(R u84 Z923 84),Z4134,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1723,(R Z5290 u103 103),Z1723,Z1723⟩,⟨Z2382,(R Z6402 u24 24),Z2382,Z2382⟩⟩,⟨⟨(R u76 Z176 76),Z3333,Z7324,(R u76 Z176 76)⟩,⟨(R Z1118 u24 24),(R (R Z4530 u32 32) u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1866 u108 108),(R (R Z5603 u32 32) u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2556 113),Z6654,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z357,Z3564,Z7540,Z357⟩,⟨Z1309,(R (R (R Z4815 u32 32) u72 72) u96 96),Z1309,Z1309⟩,⟨Z2037,Z5758,Z2037,Z2037⟩,⟨(R Z2781 u120 120),Z6840,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u76 Z593 76),Z3774,(R Z7676 u24 24),(R u76 Z593 76)⟩,⟨(R u76 Z1455 76),Z5133,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R Z2240 u108 108),(R Z6056 u24 24),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2989,Z7023,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 (R u93 Z3141 93) 109),Z7179,(R u1 Z41 1)⟩,⟨(R u84 Z971 84),(R (R Z4212 u32 32) u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1763,(R (R Z5455 u32 32) u96 96),Z1763,Z1763⟩,⟨Z2435,(R Z6451 u24 24),Z2435,Z2435⟩⟩,⟨⟨Z249,Z3395,Z7345,Z249⟩,⟨Z1143,(R (R Z4552 u32 32) u96 96),Z1143,Z1143⟩,⟨Z1937,(R (R Z5661 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u113 Z2602 113),Z6720,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3613,Z7579,(R u65 Z447 65)⟩,⟨Z1348,(R Z4846 u72 72),Z1348,Z1348⟩,⟨(R u45 Z2084 45),(R Z5823 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2835 u120 120),Z6874,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3841,Z7730,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),(R Z5169 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6115,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3015,Z7059,Z3015,Z3015⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3216 64),(R Z7228 u24 24),Z88⟩,⟨(R u84 Z1028 84),Z4336,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1817 u103 103),(R (R Z5510 u32 32) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2507 113),(R Z6486 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z290,Z3455,Z7375,Z290⟩,⟨Z1177,(R Z4623 u103 103),Z1177,Z1177⟩,⟨Z1961,(R (R Z5715 u32 32) u96 96),Z1961,Z1961⟩,⟨(R u84 Z2664 84),Z6765,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u76 Z498 76),Z3675,Z7607,(R u76 Z498 76)⟩,⟨Z1369,(R (R Z4868 u72 72) u103 103),Z1369,Z1369⟩,⟨Z2161,Z5978,Z2161,Z2161⟩,⟨(R u49 Z2895 49),Z6946,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z724,Z3876,Z7774,Z724⟩,⟨(R u29 Z1508 29),(R (R Z5224 u32 32) u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),Z6156,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3035,Z7096,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 (R u56 Z3275 56) 64),Z7278,(R u65 Z126 65)⟩,⟨(R u29 Z1050 29),Z4504,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1834,(R (R Z5541 u32 32) u96 96),Z1834,Z1834⟩,⟨(R u49 Z2524 49),Z6552,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z309,Z3500,(R Z7508 u24 24),Z309⟩,⟨Z1198,(R Z4751 u72 72),Z1198,Z1198⟩,⟨Z1984,(R (R Z5733 u32 32) u96 96),Z1984,Z1984⟩,⟨Z2742,Z6813,Z2742,Z2742⟩⟩,⟨⟨(R Z536 u12 12),Z3726,(R Z7646 u24 24),(R Z536 u12 12)⟩,⟨Z1409,Z5066,Z1409,Z1409⟩,⟨(R u44 Z2197 44),Z6012,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2967,(R Z6980 u24 24),Z2967,Z2967⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R (R Z4007 u32 32) u72 72) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u29 Z1569 29),(R (R (R Z5260 u32 32) u96 96) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2335 45),(R Z6248 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u44 Z3055 44),(R Z7116 u24 24),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u44 Z3060 44),Z7125,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4012 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5266 u32 32) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2356 109),Z6272,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z139,Z3317,Z7310,Z139⟩,⟨(R u93 Z1076 93),(R (R Z4516 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,(R Z5561 u103 103),Z1845,Z1845⟩,⟨(R u49 Z2529 49),Z6580,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z323,Z3527,Z7514,Z323⟩,⟨Z1254,(R (R (R Z4773 u32 32) u72 72) u96 96),Z1254,Z1254⟩,⟨Z1996,(R (R Z5740 u32 32) u96 96),Z1996,Z1996⟩,⟨(R u56 Z2749 56),(R Z6823 u24 24),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u76 Z543 76),Z3733,(R Z7652 u24 24),(R u76 Z543 76)⟩,⟨Z1417,(R (R Z5091 u32 32) u96 96),Z1417,Z1417⟩,⟨Z2229,Z6022,Z2229,Z2229⟩,⟨Z2975,Z6988,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3099 u108 108) u128 128),Z7149,(R u65 Z29 65)⟩,⟨Z936,Z4152,Z936,Z936⟩,⟨Z1737,Z5306,Z1737,Z1737⟩,⟨(R u45 Z2394 45),Z6414,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z194,Z3351,(R Z7332 u24 24),Z194⟩,⟨Z1127,(R (R Z4535 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u45 Z1873 45),(R Z5629 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2576 49),Z6674,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3578,Z7555,(R (R Z377 u16 16) u24 24)⟩,⟨Z1323,(R Z4825 u72 72),Z1323,Z1323⟩,⟨Z2045,Z5768,Z2045,Z2045⟩,⟨(R Z2786 u120 120),Z6846,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z3799,Z7692,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1474 29),(R (R Z5142 u32 32) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2247 44),Z6078,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2995,Z7040,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3169 64),Z7204,(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),Z4231,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1786,(R (R Z5461 u32 32) u96 96),Z1786,Z1786⟩,⟨(R u80 Z2476 80),(R Z6460 u24 24),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z261,Z3405,Z7358,Z261⟩,⟨Z1148,Z4561,Z1148,Z1148⟩,⟨Z1945,Z5695,Z1945,Z1945⟩,⟨(R u113 Z2613 113),Z6726,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z466,Z3637,Z7592,Z466⟩,⟨Z1355,(R (R (R Z4853 u32 32) u72 72) u96 96),Z1355,Z1355⟩,⟨(R u109 Z2116 109),Z5874,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 Z2841 56),Z6890,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z692 u16 16),Z3852,Z7738,(R Z692 u16 16)⟩,⟨(R u93 Z1493 93),Z5178,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2302 45),(R Z6123 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3022,Z7066,Z3022,Z3022⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3259 u128 128),(R Z7235 u24 24),(R u1 Z99 1)⟩,⟨(R u84 Z1033 84),(R (R Z4380 u32 32) u96 96),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u44 Z1823 44),Z5527,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2512 113),Z6512,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3463,Z7491,(R Z295 u72 72)⟩,⟨Z1182,Z4656,Z1182,Z1182⟩,⟨Z1966,(R (R Z5720 u32 32) u96 96),Z1966,Z1966⟩,⟨(R Z2675 u120 120),Z6774,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z503,Z3683,Z7625,Z503⟩,⟨Z1384,(R (R Z4882 u72 72) u103 103),Z1384,Z1384⟩,⟨Z2180,(R Z5984 u24 24),Z2180,Z2180⟩,⟨(R u113 Z2933 113),Z6951,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z747 u16 16),Z3881,Z7803,(R Z747 u16 16)⟩,⟨(R u93 Z1533 93),Z5233,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2323 109),(R Z6188 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3043,Z7102,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 (R u44 Z3064 44) 64),Z7131,(R u1 Z11 1)⟩,⟨Z901,(R (R Z4018 u72 72) u103 103),Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5279,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2360 109),Z6288,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3322,Z7315,(R (R Z162 u12 12) u20 20)⟩,⟨(R u93 Z1088 93),(R (R Z4520 u32 32) u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1851,Z5567,Z1851,Z1851⟩,⟨(R u113 Z2549 113),Z6590,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3533,Z7525,(R Z347 u72 72)⟩,⟨(R u93 Z1281 93),(R Z4782 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2001,(R (R Z5745 u32 32) u96 96),Z2001,Z2001⟩,⟨Z2768,(R Z6827 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R u76 Z547 76),Z3739,(R Z7657 u24 24),(R u76 Z547 76)⟩,⟨(R u84 Z1441 84),Z5103,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2233,Z6036,Z2233,Z2233⟩,⟨Z2982,Z6995,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3103 u108 108) u128 128),Z7163,(R u65 Z34 65)⟩,⟨(R Z958 u20 20),(R Z4159 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1752,Z5424,Z1752,Z1752⟩,⟨(R u45 Z2398 45),Z6428,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3359,(R Z7337 u24 24),(R u1 Z207 1)⟩,⟨Z1135,(R (R Z4544 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u109 Z1905 109),(R (R Z5653 u32 32) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2586 49),Z6681,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3586,(R Z7569 u24 24),(R u1 Z408 1)⟩,⟨Z1329,(R Z4831 u72 72),Z1329,Z1329⟩,⟨Z2067,(R Z5791 u103 103),Z2067,Z2067⟩,⟨(R u56 Z2796 56),Z6852,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3823,Z7700,(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1478 29),(R (R Z5147 u32 32) u96 96),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u44 Z2254 44),Z6086,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2999,Z7045,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3202,Z7211,(R u65 Z66 65)⟩,⟨(R u84 Z1021 84),Z4252,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1791,Z5466,Z1791,Z1791⟩,⟨(R u49 Z2493 49),(R Z6472 u24 24),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z268,Z3422,Z7364,Z268⟩,⟨Z1167,Z4588,Z1167,Z1167⟩,⟨Z1950,Z5706,Z1950,Z1950⟩,⟨(R u113 Z2617 113),Z6737,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3644,Z7597,(R Z483 u12 12)⟩,⟨Z1359,(R (R (R Z4858 u32 32) u72 72) u96 96),Z1359,Z1359⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6909,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z696,Z3857,Z7754,Z696⟩,⟨(R u93 Z1497 93),Z5191,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2310 45),Z6134,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3028,Z7085,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3263,Z7248,(R u1 Z103 1)⟩,⟨(R u84 Z1037 84),(R (R Z4426 u32 32) u96 96),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u44 Z1827 44),(R (R Z5533 u32 32) u96 96),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2516 113),Z6524,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3488,Z7499,(R Z299 u72 72)⟩,⟨Z1190,Z4676,Z1190,Z1190⟩,⟨Z1971,(R (R (R Z5725 u32 32) u96 96) u103 103),Z1971,Z1971⟩,⟨(R u113 Z2714 113),Z6797,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z524,Z3710,(R Z7637 u24 24),Z524⟩,⟨Z1396,(R Z4895 u72 72),Z1396,Z1396⟩,⟨(R Z2184 u108 108),Z5992,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2946,Z6961,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z758 80),Z3886,Z7812,(R u80 Z758 80)⟩,⟨(R Z1552 u96 96),Z5244,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2328 109),Z6212,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3047,(R Z7108 u24 24),Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u44 Z3069 44) 64),Z7139,(R u65 Z21 65)⟩,⟨(R u84 Z920 84),(R Z4030 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5286 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2364 109),Z6370,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3327,Z7321,(R (R Z166 u12 12) u20 20)⟩,⟨Z1114,(R (R (R Z4524 u32 32) u96 96) u103 103),Z1114,Z1114⟩,⟨Z1860,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1860,Z1860⟩,⟨(R u113 Z2553 113),Z6610,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3542,Z7535,(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z4805 u72 72) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2033 56),(R (R Z5752 u32 32) u96 96),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2778,Z6834,Z2778,Z2778⟩⟩,⟨⟨Z557,Z3765,(R Z7663 u24 24),Z557⟩,⟨(R u76 Z1449 76),Z5112,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2237 u108 108),Z6052,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2986,Z7010,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 (R u29 Z3121 29) 45),Z7175,(R u1 Z38 1)⟩,⟨(R u84 Z968 84),Z4194,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1760,Z5434,Z1760,Z1760⟩,⟨(R u109 Z2420 109),Z6440,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3385,(R Z7341 u24 24),(R u65 Z233 65)⟩,⟨Z1139,(R (R Z4548 u32 32) u96 96),Z1139,Z1139⟩,⟨Z1924,(R (R Z5657 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u49 Z2590 49),Z6696,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3594,(R Z7574 u24 24),(R u65 Z440 65)⟩,⟨Z1342,(R Z4839 u72 72),Z1342,Z1342⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5815,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2828,Z6858,Z2828,Z2828⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3833,Z7720,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1485 93),Z5156,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6104,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3008,(R Z7056 u24 24),Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3208 u128 128),Z7219,(R u65 Z70 65)⟩,⟨(R u84 Z1025 84),Z4330,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1813 u103 103),Z5491,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2497 49),(R Z6480 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z281,Z3451,Z7371,Z281⟩,⟨(R Z1172 u24 24),Z4604,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1956,(R (R Z5711 u32 32) u96 96),Z1956,Z1956⟩,⟨(R Z2652 u20 20),Z6745,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z491,Z3668,Z7602,Z491⟩,⟨Z1366,(R Z4862 u72 72),Z1366,Z1366⟩,⟨(R u44 Z2151 44),Z5966,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6924,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z714,Z3873,Z7771,Z714⟩,⟨(R u29 Z1505 29),Z5216,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z6148,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3032,Z7092,Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 (R u56 Z3269 56) 64),Z7259,(R u65 Z117 65)⟩,⟨(R u84 Z1041 84),Z4487,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1831,(R (R Z5537 u32 32) u96 96),Z1831,Z1831⟩,⟨(R u113 Z2521 113),Z6546,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z305,Z3495,(R Z7504 u24 24),Z305⟩,⟨Z1195,Z4724,Z1195,Z1195⟩,⟨Z1975,(R (R (R Z5730 u32 32) u96 96) u103 103),Z1975,Z1975⟩,⟨Z2731,Z6807,Z2731,Z2731⟩⟩,⟨⟨(R Z533 u12 12),Z3719,(R Z7641 u24 24),(R Z533 u12 12)⟩,⟨Z1406,Z5060,Z1406,Z1406⟩,⟨(R Z2188 u108 108),Z6006,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2962,(R Z6972 u24 24),Z2962,Z2962⟩⟩,⟨⟨(R u80 Z807 80),(R Z3994 u72 72),Z7844,(R u80 Z807 80)⟩,⟨(R u29 Z1566 29),Z5256,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2332 45),Z6242,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3051,(R Z7113 u24 24),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3080,Z7143,(R u65 Z25 65)⟩,⟨(R u84 Z924 84),(R (R Z4146 u32 32) u96 96),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1729,(R Z5291 u103 103),Z1729,Z1729⟩,⟨(R u45 Z2383 45),(R Z6404 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3335,Z7326,(R u84 Z177 84)⟩,⟨(R Z1119 u24 24),(R (R Z4531 u32 32) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1868 u108 108),(R (R Z5605 u32 32) u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2557 113),Z6656,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z360,Z3566,Z7541,Z360⟩,⟨Z1310,(R (R Z4818 u72 72) u103 103),Z1310,Z1310⟩,⟨(R u56 Z2038 56),Z5760,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z2782 u120 120),Z6842,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u76 Z594 76),Z3787,(R Z7680 u24 24),(R u76 Z594 76)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z5138 u32 32) u96 96),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨Z2241,Z6062,Z2241,Z2241⟩,⟨Z2990,Z7025,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 (R u93 Z3147 93) 109),Z7180,(R u1 Z42 1)⟩,⟨Z979,Z4214,Z979,Z979⟩,⟨Z1765,(R (R (R Z5456 u32 32) u96 96) u103 103),Z1765,Z1765⟩,⟨(R u44 Z2440 44),(R Z6452 u24 24),(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨Z250,Z3397,Z7347,Z250⟩,⟨Z1144,Z4553,Z1144,Z1144⟩,⟨Z1939,(R (R Z5662 u32 32) u96 96),Z1939,Z1939⟩,⟨(R u113 Z2603 113),Z6721,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3620,Z7580,(R u65 Z452 65)⟩,⟨Z1349,(R (R (R Z4849 u32 32) u72 72) u96 96),Z1349,Z1349⟩,⟨(R u45 Z2095 45),(R Z5829 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6875,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3843,Z7733,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5171 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6118,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3017,Z7060,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3237,(R Z7229 u24 24),(R u1 Z89 1)⟩,⟨(R u84 Z1029 84),(R Z4338 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1818,(R Z5513 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2508 113),(R Z6488 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z291,Z3456,Z7383,Z291⟩,⟨Z1178,(R Z4627 u103 103),Z1178,Z1178⟩,⟨Z1962,(R (R Z5716 u32 32) u96 96),Z1962,Z1962⟩,⟨Z2668,Z6766,Z2668,Z2668⟩⟩,⟨⟨(R u76 Z499 76),Z3677,Z7608,(R u76 Z499 76)⟩,⟨Z1370,(R (R Z4876 u72 72) u103 103),Z1370,Z1370⟩,⟨Z2170,Z5980,Z2170,Z2170⟩,⟨Z2916,(R Z6947 u24 24),Z2916,Z2916⟩⟩,⟨⟨Z741,Z3877,Z7782,Z741⟩,⟨(R u29 Z1509 29),Z5228,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2319 109),Z6164,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3037,Z7097,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3276 64),Z7285,(R u65 Z127 65)⟩,⟨(R u29 Z1051 29),Z4512,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 Z1835 44),Z5545,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2525 49),Z6556,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z310,Z3501,(R Z7509 u24 24),Z310⟩,⟨Z1199,(R Z4754 u72 72),Z1199,Z1199⟩,⟨Z1986,(R (R Z5735 u32 32) u96 96),Z1986,Z1986⟩,⟨Z2743,Z6815,Z2743,Z2743⟩⟩,⟨⟨(R Z537 u12 12),Z3727,(R Z7647 u24 24),(R Z537 u12 12)⟩,⟨Z1410,Z5068,Z1410,Z1410⟩,⟨(R u44 Z2198 44),Z6014,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2969,Z6982,Z2969,Z2969⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4008 u32 32) u72 72) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5261 u32 32) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2336 45),Z6252,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3056,Z7118,Z3056,Z3056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3061,Z7126,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4014 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1595 93),(R (R Z5267 u32 32) u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2357 109),Z6274,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z141,Z3318,Z7311,Z141⟩,⟨(R u93 Z1077 93),(R (R Z4517 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R Z5563 u103 103),Z1847,Z1847⟩,⟨(R u49 Z2530 49),Z6582,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z326,Z3528,Z7520,Z326⟩,⟨(R u29 Z1255 29),(R Z4774 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1998,(R (R Z5741 u32 32) u96 96),Z1998,Z1998⟩,⟨(R u56 Z2750 56),(R Z6824 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u76 Z544 76),Z3735,(R Z7654 u24 24),(R u76 Z544 76)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5092,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2230,Z6024,Z2230,Z2230⟩,⟨Z2976,Z6989,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3100 u128 128),Z7150,(R u65 Z30 65)⟩,⟨Z953,Z4155,Z953,Z953⟩,⟨Z1749,Z5310,Z1749,Z1749⟩,⟨(R u45 Z2395 45),Z6416,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3352,(R Z7333 u24 24),(R u1 Z195 1)⟩,⟨Z1132,(R (R Z4536 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u45 Z1880 45),Z5636,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2577 49),Z6676,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3581,Z7559,(R (R Z378 u16 16) u24 24)⟩,⟨Z1324,(R (R (R Z4827 u32 32) u72 72) u96 96),Z1324,Z1324⟩,⟨(R u56 Z2046 56),Z5776,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2787,Z6848,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z3800,Z7694,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1475 29),(R (R Z5143 u32 32) u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u44 Z2248 44),Z6080,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2996,(R Z7041 u24 24),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3171 64),Z7205,(R u65 Z63 65)⟩,⟨(R u84 Z1018 84),Z4242,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1787,(R (R Z5462 u32 32) u96 96),Z1787,Z1787⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6462 u24 24),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z262,Z3410,Z7359,Z262⟩,⟨Z1160,Z4565,Z1160,Z1160⟩,⟨Z1946,Z5697,Z1946,Z1946⟩,⟨(R u113 Z2614 113),Z6732,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z476,Z3639,Z7593,Z476⟩,⟨Z1356,(R (R (R Z4854 u32 32) u72 72) u96 96),Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z5935,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6893,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z693 u16 16),Z3854,Z7739,(R Z693 u16 16)⟩,⟨(R u93 Z1494 93),Z5180,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2303 45),(R Z6124 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3023,Z7082,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3260 u128 128),(R Z7236 u24 24),(R u1 Z100 1)⟩,⟨(R u84 Z1034 84),Z4401,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1824,Z5529,Z1824,Z1824⟩,⟨(R u113 Z2513 113),Z6514,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3464,Z7492,(R Z296 u72 72)⟩,⟨Z1184,Z4663,Z1184,Z1184⟩,⟨Z1967,(R (R Z5722 u32 32) u96 96),Z1967,Z1967⟩,⟨Z2681,Z6776,Z2681,Z2681⟩⟩,⟨⟨Z504,Z3684,(R Z7633 u24 24),Z504⟩,⟨Z1386,(R Z4886 u72 72),Z1386,Z1386⟩,⟨Z2181,Z5986,Z2181,Z2181⟩,⟨(R u113 Z2934 113),Z6954,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z748 u16 16),Z3882,Z7804,(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),Z5234,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2324 109),Z6192,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3044,Z7103,Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u44 Z3066 44),Z7133,(R u1 Z18 1)⟩,⟨(R Z904 u20 20),(R (R Z4019 u72 72) u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5282,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2361 109),(R Z6354 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z163 u12 12),Z3324,Z7316,(R Z163 u12 12)⟩,⟨Z1095,(R (R (R Z4521 u32 32) u96 96) u103 103),Z1095,Z1095⟩,⟨Z1854,Z5578,Z1854,Z1854⟩,⟨(R u113 Z2550 113),Z6592,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3536,Z7531,(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),(R Z4783 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2002,(R (R Z5746 u32 32) u96 96),Z2002,Z2002⟩,⟨Z2769,Z6829,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z548 76),Z3741,(R Z7658 u24 24),(R u76 Z548 76)⟩,⟨(R u76 Z1442 76),(R (R Z5104 u32 32) u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2234,Z6038,Z2234,Z2234⟩,⟨Z2983,Z7001,Z2983,Z2983⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3104 u108 108) u128 128),Z7165,Z35⟩,⟨(R Z959 u20 20),(R Z4160 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1755,Z5426,Z1755,Z1755⟩,⟨(R u109 Z2409 109),Z6430,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3373,(R Z7338 u24 24),(R u65 Z221 65)⟩,⟨Z1136,(R (R Z4545 u32 32) u96 96),Z1136,Z1136⟩,⟨(R u109 Z1906 109),(R (R Z5654 u32 32) u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),Z6682,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3589,(R Z7570 u24 24),(R u1 Z415 1)⟩,⟨Z1330,(R Z4835 u72 72),Z1330,Z1330⟩,⟨(R (R Z2078 u72 72) u103 103),Z5797,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u56 Z2797 56),Z6853,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z618,Z3826,Z7702,Z618⟩,⟨(R u29 Z1480 29),Z5148,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u44 Z2256 44),Z6092,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3003,Z7047,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3205 u128 128),(R Z7215 u24 24),(R u65 Z67 65)⟩,⟨(R u84 Z1022 84),Z4314,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1799,(R Z5473 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2494 49),(R Z6474 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z269,Z3424,Z7365,Z269⟩,⟨(R Z1169 u24 24),(R Z4590 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1951,(R (R Z5708 u32 32) u96 96),Z1951,Z1951⟩,⟨Z2626,Z6739,Z2626,Z2626⟩⟩,⟨⟨(R u76 Z486 76),Z3647,Z7599,(R u76 Z486 76)⟩,⟨Z1360,(R Z4859 u72 72),Z1360,Z1360⟩,⟨(R u44 Z2138 44),Z5960,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6918,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u80 Z708 80),Z3861,Z7760,(R u80 Z708 80)⟩,⟨(R u93 Z1498 93),Z5210,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2312 45),Z6138,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3029,Z7086,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 Z3265 64),Z7251,(R u1 Z104 1)⟩,⟨(R u84 Z1038 84),(R (R Z4470 u32 32) u96 96),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1828,(R (R (R Z5534 u32 32) u96 96) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2517 113),Z6528,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3489,(R Z7501 u24 24),Z300⟩,⟨Z1191,Z4683,Z1191,Z1191⟩,⟨Z1972,(R (R (R Z5726 u32 32) u96 96) u103 103),Z1972,Z1972⟩,⟨(R u113 Z2719 113),Z6798,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z525,Z3715,(R Z7638 u24 24),Z525⟩,⟨Z1401,(R Z4901 u72 72),Z1401,Z1401⟩,⟨(R Z2185 u108 108),Z5994,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2953,Z6963,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z759 80),Z3888,Z7834,(R u80 Z759 80)⟩,⟨Z1553,(R (R Z5247 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2329,Z6214,Z2329,Z2329⟩,⟨Z3048,(R Z7109 u24 24),Z3048,Z3048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3070 64),Z7140,(R u65 Z22 65)⟩,⟨(R u84 Z921 84),(R Z4031 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5287 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2365 109),Z6372,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3328,Z7322,(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1116 u24 24),(R (R Z4526 u32 32) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1863,(R (R Z5601 u32 32) u96 96),Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z6612,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3543,Z7536,(R Z352 u103 103)⟩,⟨Z1304,(R Z4813 u72 72),Z1304,Z1304⟩,⟨Z2034,Z5754,Z2034,Z2034⟩,⟨Z2779,Z6836,Z2779,Z2779⟩⟩,⟨⟨Z564,Z3767,(R Z7664 u24 24),Z564⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z5116 u32 32) u96 96),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R Z2238 u108 108),(R Z6054 u24 24),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2987,Z7011,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u45 (R u29 Z3124 29) 45),(R Z7176 u24 24),(R u1 Z39 1)⟩,⟨(R u84 Z969 84),(R (R Z4210 u32 32) u96 96),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1761,Z5451,Z1761,Z1761⟩,⟨(R u109 Z2421 109),Z6444,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z244,Z3392,Z7343,Z244⟩,⟨Z1140,(R (R Z4550 u32 32) u96 96),Z1140,Z1140⟩,⟨Z1928,(R (R Z5658 u32 32) u96 96),Z1928,Z1928⟩,⟨(R u49 Z2591 49),Z6704,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3595,(R Z7576 u24 24),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z4841 u72 72) u103 103),Z1343,Z1343⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5820 u103 103),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2831,Z6869,Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3835,Z7721,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),(R Z5157 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6106,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3009,Z7057,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3209,Z7221,(R u65 Z71 65)⟩,⟨(R u84 Z1026 84),Z4332,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1814 u103 103),Z5500,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2505 49),(R Z6482 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z282,Z3452,Z7372,Z282⟩,⟨(R Z1173 u24 24),Z4616,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1957,(R (R Z5712 u32 32) u96 96),Z1957,Z1957⟩,⟨Z2662,(R Z6752 u24 24),Z2662,Z2662⟩⟩,⟨⟨(R u76 Z496 76),Z3671,Z7603,(R u76 Z496 76)⟩,⟨Z1367,(R Z4863 u72 72),Z1367,Z1367⟩,⟨(R u44 Z2152 44),Z5968,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u56 (R Z2863 u24 24) 56),Z6928,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z715,Z3874,Z7772,Z715⟩,⟨(R u29 Z1506 29),Z5219,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2316 109),Z6150,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3033,Z7093,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 Z3270 64),Z7260,(R u65 Z118 65)⟩,⟨Z1042,Z4492,Z1042,Z1042⟩,⟨(R u44 Z1832 44),(R (R Z5539 u32 32) u96 96),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2522,Z6548,Z2522,Z2522⟩⟩,⟨⟨Z306,Z3496,(R Z7506 u24 24),Z306⟩,⟨Z1196,Z4728,Z1196,Z1196⟩,⟨Z1976,(R (R (R Z5731 u32 32) u96 96) u103 103),Z1976,Z1976⟩,⟨Z2734,Z6808,Z2734,Z2734⟩⟩,⟨⟨(R Z534 u12 12),Z3722,(R Z7643 u24 24),(R Z534 u12 12)⟩,⟨Z1407,(R (R Z5062 u32 32) u96 96),Z1407,Z1407⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨Z2964,(R Z6974 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4003 u72 72),Z7846,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5258 u32 32) u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2333 45),Z6244,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3052,(R Z7114 u24 24),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3082,Z7146,(R u65 Z26 65)⟩,⟨Z926,(R (R Z4147 u32 32) u96 96),Z926,Z926⟩,⟨Z1734,Z5296,Z1734,Z1734⟩,⟨(R u45 Z2384 45),Z6408,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3337,Z7327,(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1121 u24 24),(R (R Z4532 u32 32) u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1869 u108 108),(R (R Z5606 u32 32) u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2558 113),Z6660,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z366,Z3572,Z7542,Z366⟩,⟨Z1315,(R Z4819 u72 72),Z1315,Z1315⟩,⟨Z2039,(R Z5761 u103 103),Z2039,Z2039⟩,⟨(R Z2783 u120 120),Z6843,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z3793,(R Z7683 u24 24),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1468 29),(R (R Z5139 u32 32) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2243 44),Z6066,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2991,Z7027,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 (R u93 Z3150 93) 109),Z7182,(R u1 Z43 1)⟩,⟨Z980,Z4216,Z980,Z980⟩,⟨Z1770,(R (R Z5457 u32 32) u96 96),Z1770,Z1770⟩,⟨(R u44 Z2446 44),(R Z6454 u24 24),(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨Z257,Z3399,Z7353,Z257⟩,⟨Z1145,Z4556,Z1145,Z1145⟩,⟨Z1940,Z5666,Z1940,Z1940⟩,⟨(R u113 Z2604 113),Z6722,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,Z3632,Z7588,Z455⟩,⟨Z1351,(R (R (R Z4850 u32 32) u72 72) u96 96),Z1351,Z1351⟩,⟨(R u45 Z2096 45),(R Z5836 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6876,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z671,Z3847,Z7735,Z671⟩,⟨(R u93 Z1490 93),Z5173,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),Z6120,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3018,Z7062,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3254,(R Z7230 u24 24),(R u1 Z90 1)⟩,⟨(R u84 Z1030 84),(R Z4339 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u44 Z1820 44),(R (R Z5521 u32 32) u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2509 113),Z6496,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z292,Z3458,Z7390,Z292⟩,⟨Z1179,(R Z4644 u103 103),Z1179,Z1179⟩,⟨Z1963,(R (R (R Z5717 u32 32) u96 96) u103 103),Z1963,Z1963⟩,⟨(R u84 Z2669 84),(R Z6767 u24 24),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u76 Z500 76),Z3679,Z7609,(R u76 Z500 76)⟩,⟨Z1380,(R (R Z4877 u72 72) u103 103),Z1380,Z1380⟩,⟨Z2171,(R Z5981 u24 24),Z2171,Z2171⟩,⟨(R u113 Z2921 113),Z6948,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z742,Z3878,Z7783,Z742⟩,⟨(R u29 Z1510 29),Z5229,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2320 109),Z6184,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3038,Z7098,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 (R u56 Z3278 56) 64),Z7307,(R u65 Z128 65)⟩,⟨(R u29 Z1056 29),(R (R Z4513 u32 32) u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z1836 44),Z5554,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2526 49),Z6558,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z320,Z3503,(R Z7510 u24 24),Z320⟩,⟨Z1200,(R (R (R Z4757 u32 32) u72 72) u96 96),Z1200,Z1200⟩,⟨Z1987,(R (R Z5736 u32 32) u96 96),Z1987,Z1987⟩,⟨(R u56 Z2745 56),(R Z6819 u24 24),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u76 Z539 76),Z3729,(R Z7648 u24 24),(R u76 Z539 76)⟩,⟨Z1411,Z5070,Z1411,Z1411⟩,⟨(R u44 Z2199 44),Z6016,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2970,Z6984,Z2970,Z2970⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4009 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5262 u32 32) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2337 45),Z6254,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3057 64),Z7119,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39649 ok39649)
