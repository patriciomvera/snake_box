import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s20887 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954818023496) (lf 57349) (lf 57349)) (node (lf 103916265447573) (lf 8559964864919107715080) (lf 103916265447573) (lf 103916265447573)) (lf 16309182611) (lf 1135041812513980596)) (node (node (lf 81000834017453136196747268) (lf 9372062977818008420398) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 516139) (lf 972874286065451022) (lf 516139) (lf 516139)) (lf 6510338135) (lf 2072827)) (node (node (lf 10478164998020038606860) (lf 1130484879457419272) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1459221259681832964) (lf 972874287676063782) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 16577781959) (lf 3375425)) (node (node (lf 95119232770189) (lf 138001998282822) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769540) (lf 129755526299716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13503521126143666995246) (lf 3408255))) (node (node (node (lf 9463472261) (lf 138554572243056) (lf 9463472261) (lf 9463472261)) (node (lf 65424633159703) (lf 972874285662797832) (lf 65424633159703) (lf 65424633159703)) (lf 135804116164759) (lf 140204444672231)) (node (node (lf 1215997189164187654) (lf 9298059833138968330294) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4362575901) (lf 7674737328758622568468) (lf 4362575901) (lf 4362575901)) (lf 942181) (lf 14093884496544902529086)) (node (node (lf 3020201989) (lf 1130484879725854732) (lf 3020201989) (lf 3020201989)) (node (lf 15503794375) (lf 882806693846089784) (lf 15503794375) (lf 15503794375)) (lf 1080992019110461640) (lf 3260747)) (node (node (lf 8707709976289488437388) (lf 1130538758749208632) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 127557308317776) (lf 59928551661581) (lf 59928551661581)) (lf 62129856946257) (lf 98967589650476))) (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651925142) (lf 7674737322161552801800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 123709622509769) (lf 9372063017957162926262)) (node (node (lf 29139004465171) (lf 138551351017536) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564735) (lf 107762206408726) (lf 1564735) (lf 1564735)) (lf 7852564549) (lf 3195149)) (node (node (lf 127005338427527) (lf 138000521658388) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745223) (lf 1098992670099800144) (lf 57730333745223) (lf 57730333745223)) (lf 68726792233005) (lf 3162467)) (node (node (lf 8781442908838841073806) (lf 1130531064315183192) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 16040730767) (lf 1085498367919587536) (lf 131953073193006))) (node (node (node (lf 109960357789828) (lf 8855355984270085161004) (lf 109960357789828) (lf 109960357789828)) (node (lf 8120639541) (lf 6789068428839538032652) (lf 8120639541) (lf 8120639541)) (lf 2056403) (lf 136905775554745)) (node (node (lf 963870385950048390) (lf 9372026963314640552008) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2089151) (lf 972874287541846052) (lf 2089151) (lf 2089151)) (lf 7986815079) (lf 3260709)) (node (node (lf 1400875) (lf 1130537656955863062) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 127555697705016) (lf 110514274869385) (lf 110514274869385)) (lf 139104127590573) (lf 3277173)) (node (node (lf 12148170899) (lf 1130538762775740532) (lf 12148170899) (lf 12148170899)) (lf 1513262256791060552) (lf 68727597867061) (lf 1490998)))) (node (node (node (node (lf 1204357) (lf 1671244) (lf 1204357) (lf 1204357)) (node (lf 103915996881045) (lf 6789140484234552836104) (lf 103915996881045) (lf 103915996881045)) (lf 48934106488855) (lf 69827109511255)) (node (node (lf 112710479093893) (lf 105565196386356) (lf 112710479093893) (lf 112710479093893)) (node (lf 1548459) (lf 7674521155976508391444) (lf 1548459) (lf 1548459)) (lf 12986944728738600517712) (lf 14020088513050675347548)) (node (node (lf 14832345229) (lf 1130504670667014152) (lf 14832345229) (lf 14832345229)) (node (lf 125907571875973) (lf 7674674288259443916838) (lf 125907571875973) (lf 125907571875973)) (lf 1908841) (lf 3522881)) (node (node (lf 97318390243469) (lf 138004548419692) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262142083443769480) (lf 8560226107782356140102) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507192058031) (lf 94568469331996))) (node (node (node (lf 10000375941) (lf 139654889193596) (lf 10000375941) (lf 10000375941)) (node (lf 101717107957927) (lf 11812274184) (lf 101717107957927) (lf 101717107957927)) (lf 1108004270019068054) (lf 136905775440055)) (node (node (lf 11745222791) (lf 131953610063926) (lf 11745222791) (lf 11745222791)) (node (lf 4094009373) (lf 114359142055956) (lf 4094009373) (lf 4094009373)) (lf 1925349) (lf 1148555360443678910)) (node (node (lf 125906229502117) (lf 1130512367516958732) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 1062950678941237304) (lf 15503909063) (lf 15503909063)) (lf 7449976939) (lf 3244369)) (node (node (lf 11142328850567594852366) (lf 1130531062973005892) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323589) (lf 127557845188696) (lf 130306155323589) (lf 130306155323589)) (lf 1657386792662138960) (lf 112161729380396))) (node (node (node (lf 10134560903) (lf 98967589650476) (lf 10134560903) (lf 10134560903)) (node (lf 1515577) (lf 7969930263337716285448) (lf 1515577) (lf 1515577)) (lf 123159866687688) (lf 66528440393817)) (node (node (lf 99516339626117) (lf 112163608428616) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309039) (lf 114359276273686) (lf 4228309039) (lf 4228309039)) (lf 16443580645) (lf 3244303)) (node (node (lf 126456052375686) (lf 1130531059751780372) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729796874309) (lf 1108004267401068632) (lf 57729796874309) (lf 57729796874309)) (lf 132507057873101) (lf 3342691)) (node (node (lf 106114751783085) (lf 1130538760896692312) (lf 106114751783085) (lf 106114751783085)) (lf 16040648847) (lf 1085497268139327664) (lf 100067638165556))) (node (node (node (lf 13422895236) (lf 136350985551916) (lf 13422895236) (lf 13422895236)) (node (lf 106115288719541) (lf 91268860657676) (lf 106115288719541) (lf 106115288719541)) (lf 6510321741) (lf 136905641238745)) (node (node (lf 3825393673) (lf 136353133035596) (lf 3825393673) (lf 3825393673)) (node (lf 1441187619047702584) (lf 7969822192339821985828) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449927751) (lf 3326247)) (node (node (lf 15772000427) (lf 16845668388) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 7674737355146901635140) (lf 128107668906183) (lf 128107668906183)) (lf 9298240007368016167084) (lf 3424633)) (node (node (lf 16308920467) (lf 78074452492296) (lf 16308920467) (lf 16308920467)) (lf 14027432137) (lf 13724936103172250566708) (lf 139650191573046)))) (node (node (node (node (lf 80273610948740) (lf 139651667968076) (lf 80273610948740) (lf 80273610948740)) (node (lf 9002857885867424759956) (lf 6789149491433807593480) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 119311441748167) (lf 69826975260727)) (node (node (lf 918820095354028164) (lf 9371846808334429126708) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 2056383) (lf 882802293920530452) (lf 2056383) (lf 2056383)) (lf 1585320401457315920) (lf 139104664527037)) (node (node (lf 1564815) (lf 1130522262853320712) (lf 1564815) (lf 1564815)) (node (lf 125357748953220) (lf 107763280150566) (lf 125357748953220) (lf 125357748953220)) (lf 136905372803303) (lf 3227973)) (node (node (lf 130304007577741) (lf 2056368) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 118760544075846) (lf 15772262603) (lf 15772262603)) (lf 17114718443) (lf 105563585773596))) (node (node (node (lf 13221666949) (lf 9371765730346996776988) (lf 13221666949) (lf 13221666949)) (node (lf 135802102669479) (lf 8560117987306438590472) (lf 135802102669479) (lf 135802102669479)) (lf 66526963769431) (lf 140204310323415)) (node (node (lf 10134659219) (lf 7896107289032050409536) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 134150351650836) (lf 12953559213) (lf 12953559213)) (lf 1990891) (lf 3187075)) (node (node (lf 125356406571173) (lf 16845471756) (lf 125356406571173) (lf 125356406571173)) (node (lf 1646665) (lf 1044942877501489220) (lf 1646665) (lf 1646665)) (lf 16040943787) (lf 3318163)) (node (node (lf 97318524477583) (lf 1130538759554515012) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 135254426697816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192107185) (lf 138550008840236))) (node (node (node (lf 11208351879) (lf 9371765739143089799212) (lf 11208351879) (lf 11208351879)) (node (lf 4362543159) (lf 118756383326216) (lf 4362543159) (lf 4362543159)) (lf 778333) (lf 66528440164409)) (node (node (lf 98966516703364) (lf 131954818023496) (lf 98966516703364) (lf 98966516703364)) (node (lf 12953575599) (lf 129752439291926) (lf 12953575599) (lf 12953575599)) (lf 15906676933) (lf 3375389)) (node (node (lf 7046750245) (lf 16845537300) (lf 7046750245) (lf 7046750245)) (node (lf 57729259970569) (lf 16510222454) (lf 57729259970569) (lf 57729259970569)) (lf 130307900154029) (lf 3244397)) (node (node (lf 105564995961004) (lf 1130538761970434152) (lf 105564995961004) (lf 105564995961004)) (lf 130855843971214) (lf 16443662547) (lf 1474612))) (node (node (node (lf 11476770955) (lf 100067235512366) (lf 11476770955) (lf 11476770955)) (node (lf 105565532897460) (lf 101164465455116) (lf 105565532897460) (lf 105565532897460)) (lf 6241755165) (lf 1121531563521933528)) (node (node (lf 5972860937) (lf 9372081008709192351820) (lf 5972860937) (lf 5972860937)) (node (lf 12953575609) (lf 114360215797796) (lf 12953575609) (lf 12953575609)) (lf 6912794663) (lf 3277107)) (node (node (lf 1417261) (lf 1130512369261789222) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 8560226106682844512324) (lf 128107132035269) (lf 128107132035269)) (lf 9298240007367613317292) (lf 3375485)) (node (node (lf 64324987297813) (lf 7305577260705321746440) (lf 64324987297813) (lf 64324987297813)) (lf 16174948553) (lf 139104933028069) (lf 131954281152576)))) (node (node (node (node (lf 2483134469) (lf 2031736) (lf 2483134469) (lf 2483134469)) (node (lf 31339772698647) (lf 828759097586679816) (lf 31339772698647) (lf 31339772698647)) (lf 119311441649815) (lf 113039213253971786519593046)) (node (node (lf 1171471) (lf 7527136373262611120182) (lf 1171471) (lf 1171471)) (node (lf 1126004373065187498) (lf 7231952420594004721684) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 15101305041) (lf 1139548160517701820)) (node (node (lf 1843393) (lf 1130537656016338952) (lf 1843393) (lf 1843393)) (node (lf 1468229558448218118) (lf 118758396592166) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 132506789388489) (lf 3211591)) (node (node (lf 8707709976289488486564) (lf 1130531062167699512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 8560262142076933308496) (lf 1679437) (lf 1679437)) (lf 17114718383) (lf 136349911810076))) (node (node (node (lf 4764803079) (lf 109961632350236) (lf 4764803079) (lf 4764803079)) (node (lf 105015642742935) (lf 7969876220142187741192) (lf 105015642742935) (lf 105015642742935)) (lf 66526963769417) (lf 9372063017957968363734)) (node (node (lf 14161207443) (lf 117660629778496) (lf 14161207443) (lf 14161207443)) (node (lf 16980091061) (lf 7674674279463350894614) (lf 16980091061) (lf 16980091061)) (lf 7852597349) (lf 3449251)) (node (node (lf 6912663591) (lf 1130537656418992142) (lf 6912663591) (lf 6912663591)) (node (lf 40136939708425) (lf 1062958375522631750) (lf 40136939708425) (lf 40136939708425)) (lf 68727060930637) (lf 3473761)) (node (node (lf 131403384971407) (lf 1130538759688732742) (lf 131403384971407) (lf 131403384971407)) (lf 14027415751) (lf 132507057856721) (lf 105564793733166))) (node (node (node (lf 13356032135) (lf 9298023798844391161900) (lf 13356032135) (lf 13356032135)) (node (lf 4362543157) (lf 130851011411976) (lf 4362543157) (lf 4362543157)) (lf 1810643) (lf 66527500640313)) (node (node (lf 14429642899) (lf 8855401035659521736776) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 792724804888477732) (lf 1564855) (lf 1564855)) (lf 15369543845) (lf 3490077)) (node (node (lf 3825508361) (lf 1130517865746268182) (lf 3825508361) (lf 3825508361)) (node (lf 57730333745161) (lf 108863999754296) (lf 57730333745161) (lf 57730333745161)) (lf 139104396091597) (lf 3285391)) (node (node (lf 131954281685164) (lf 16846258284) (lf 131954281685164) (lf 131954281685164)) (lf 62127843418185) (lf 16309182643) (lf 139650057355316))) (node (node (node (lf 24740957888523) (lf 9298077843139431333934) (lf 24740957888523) (lf 24740957888523)) (node (lf 136352328261812) (lf 114358605185036) (lf 136352328261812) (lf 136352328261812)) (lf 15101304989) (lf 1121531562716496056)) (node (node (lf 1261056277933637640) (lf 138555109113976) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1613893) (lf 130852890460196) (lf 1613893) (lf 1613893)) (lf 15638257831) (lf 3359035)) (node (node (lf 11068532865973856010252) (lf 1130537658029604902) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107668971721) (lf 8707836088069808390212) (lf 128107668971721) (lf 128107668971721)) (lf 69826572574767) (lf 3506557)) (node (node (lf 99517816152213) (lf 6789077433839769534472) (lf 99517816152213) (lf 99517816152213)) (lf 1080987069898653896) (lf 1135043461982863588) (lf 112163608428616))))) (node (node (node (node (node (lf 1161938600137375748) (lf 136352864600136) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 101716973625493) (lf 82472499068936) (lf 101716973625493) (lf 101716973625493)) (lf 133055269986450) (lf 1135043461982748852)) (node (node (lf 95118293049483) (lf 7084369478396991160372) (lf 95118293049483) (lf 95118293049483)) (node (lf 94905178124558540946620442) (lf 101164599672846) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 8523620447) (lf 2089211)) (node (node (lf 10537312397) (lf 1130485978969063432) (lf 10537312397) (lf 10537312397)) (node (lf 1459221259950268420) (lf 1044931881714122790) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 16577781927) (lf 3408193)) (node (node (lf 130303739125925) (lf 138002669371472) (lf 130303739125925) (lf 130303739125925)) (node (lf 7969930299079227113608) (lf 130855037943876) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16175194347) (lf 3473791))) (node (node (node (lf 10000343173) (lf 139654083887216) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123407855638) (lf 1044931879700856840) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 135804116066455) (lf 140204444672215)) (node (node (lf 11745222795) (lf 9371846809433940754486) (lf 11745222795) (lf 11745222795)) (node (lf 8389140541) (lf 8560181044298291658772) (lf 8389140541) (lf 8389140541)) (lf 942187) (lf 14093884496544902398014)) (node (node (lf 3557072901) (lf 1130494775330652172) (lf 3557072901) (lf 3557072901)) (node (lf 13490512007) (lf 936849889374634040) (lf 13490512007) (lf 13490512007)) (lf 1117020816129425608) (lf 3457357)) (node (node (lf 1433647) (lf 16845832248) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 129756331606096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856913489) (lf 100067101294636))) (node (node (node (lf 4764917767) (lf 139648446742556) (lf 4764917767) (lf 4764917767)) (node (lf 9076626847213796245654) (lf 7969885227341442498568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 136904298930391) (lf 9372058511608756486326)) (node (node (lf 3557007381) (lf 139650862661696) (lf 3557007381) (lf 3557007381)) (node (lf 4362592311) (lf 108861718052886) (lf 4362592311) (lf 4362592311)) (lf 7852564517) (lf 3244301)) (node (node (lf 100067236438150) (lf 1130504671472320532) (lf 100067236438150) (lf 100067236438150)) (node (lf 48933166964745) (lf 13960085584) (lf 48933166964745) (lf 48933166964745)) (lf 110016382146554406048989228) (lf 3195235)) (node (node (lf 8781505959783715651726) (lf 1130533263338471512) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 16040681671) (lf 8892402629997261095088) (lf 136351119769646))) (node (node (node (lf 109960357789828) (lf 9298077842039919706156) (lf 109960357789828) (lf 109960357789828)) (node (lf 532537) (lf 7674521151578461880332) (lf 532537) (lf 532537)) (lf 2056395) (lf 136905775456473)) (node (node (lf 1543675913) (lf 9372081006510169096264) (lf 1543675913) (lf 1543675913)) (node (lf 1581121) (lf 1044931881579905060) (lf 1581121) (lf 1581121)) (lf 7047274567) (lf 3309861)) (node (node (lf 3154485291) (lf 1130538756467507222) (lf 3154485291) (lf 3154485291)) (node (lf 119311039013063) (lf 129754720993336) (lf 119311039013063) (lf 119311039013063)) (lf 130307497500845) (lf 3309941)) (node (node (lf 16308936883) (lf 16846323828) (lf 16308936883) (lf 16308936883)) (lf 1513271052884082760) (lf 13724936103172250681444) (lf 131953610063926)))) (node (node (node (node (lf 1138823) (lf 131955086458956) (lf 1138823) (lf 1138823)) (node (lf 134702322458773) (lf 7969732104954111623176) (lf 134702322458773) (lf 134702322458773)) (lf 65426915254295) (lf 69827109511223)) (node (node (lf 112711552835717) (lf 9150449850652492824628) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056381) (lf 82473304375316) (lf 2056381) (lf 2056381)) (lf 12986944728738600517712) (lf 14020088513050675216444)) (node (node (lf 990895282651824268) (lf 1130511267736879112) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 125358017413317) (lf 7969822193439333613606) (lf 125358017413317) (lf 125358017413317)) (lf 66528037642313) (lf 3547567)) (node (node (lf 130304007577765) (lf 138004682637422) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443753096) (lf 8707800060372300988486) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 17114734831) (lf 95667980976156))) (node (node (node (lf 11074117765) (lf 94568469331996) (lf 11074117765) (lf 11074117765)) (node (lf 101717107957911) (lf 7231952413996934955016) (lf 101717107957911) (lf 101717107957911)) (lf 1108004270018969750) (lf 136905775308983)) (node (node (lf 1171591) (lf 136351656640566) (lf 1171591) (lf 1171591)) (node (lf 8389107757) (lf 118757188632596) (lf 8389107757) (lf 8389107757)) (lf 1990885) (lf 140204511772862)) (node (node (lf 125905692565637) (lf 1130531059214909452) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430036103) (lf 12349472824) (lf 14430036103) (lf 14430036103)) (lf 16040960235) (lf 3342675)) (node (node (lf 97318524510375) (lf 1130533261996294212) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 129756868477016) (lf 130305886822541) (lf 130305886822541)) (lf 1657386792527921232) (lf 1409068))) (node (node (node (lf 11208302727) (lf 7084369473998944649260) (lf 11208302727) (lf 11208302727)) (node (lf 3825655861) (lf 8560226073697495678984) (lf 3825655861) (lf 3825655861)) (lf 136354476007638) (lf 66528440393785)) (node (node (lf 85771907383428) (lf 8855355999663247949896) (lf 85771907383428) (lf 85771907383428)) (node (lf 8523341879) (lf 118757322850326) (lf 8523341879) (lf 8523341879)) (lf 15638241477) (lf 3326223)) (node (node (lf 1035927981531652230) (lf 1130533258775068692) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120437257) (lf 14496956504) (lf 44535120437257) (lf 44535120437257)) (lf 132507057873069) (lf 3178857)) (node (node (lf 132503030849709) (lf 16846094424) (lf 132503030849709) (lf 132503030849709)) (lf 130855844004038) (lf 1990771) (lf 105565196386356))) (node (node (node (lf 1138699) (lf 139649520484396) (lf 1138699) (lf 1138699)) (node (lf 136901614297269) (lf 882802293383659532) (lf 136901614297269) (lf 136901614297269)) (lf 8389402717) (lf 136905641238713)) (node (node (lf 5972877321) (lf 138552156323916) (lf 5972877321) (lf 5972877321)) (node (lf 175926223028284) (lf 101166076067876) (lf 175926223028284) (lf 175926223028284)) (lf 7449927719) (lf 3457325)) (node (node (lf 11745452171) (lf 138000521805862) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 8560181070686570725444) (lf 119310502125705) (lf 119310502125705)) (lf 8855504637150434525356) (lf 3449251)) (node (node (lf 1089971177462849682) (lf 792714907404632072) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 15101206733) (lf 139104933028083) (lf 109964048269376)))) (node (node (node (node (lf 1089541) (lf 1753174) (lf 1089541) (lf 1089541)) (node (lf 9002839869819446395028) (lf 7674593206973476683784) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 135804250415315) (lf 69826975162455)) (node (node (lf 918828891447050372) (lf 112162266251316) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466539) (lf 936845489449074708) (lf 1466539) (lf 1466539)) (lf 1585320401323098192) (lf 1139548161054703836)) (node (node (lf 12751913102) (lf 1130531058946473992) (lf 12751913102) (lf 12751913102)) (node (lf 125358017388676) (lf 108862791794726) (lf 125358017388676) (lf 125358017388676)) (lf 132506789404873) (lf 3260741)) (node (node (lf 130304812884133) (lf 1130511270958104632) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 127556637229126) (lf 13758980235) (lf 13758980235)) (lf 16040943791) (lf 109961632350236))) (node (node (node (lf 13221798021) (lf 105563585773596) (lf 13221798021) (lf 13221798021)) (node (lf 135802102669463) (lf 101164197019656) (lf 135802102669463) (lf 135802102669463)) (lf 6510288983) (lf 140204310323383)) (node (node (lf 12013707411) (lf 112163071557696) (lf 12013707411) (lf 12013707411)) (node (lf 16980123837) (lf 90170020102166) (lf 16980123837) (lf 16980123837)) (lf 133056612319460) (lf 3318163)) (node (node (lf 125355869642884) (lf 1130494775464869902) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120453701) (lf 1062957276011003972) (lf 44535120453701) (lf 44535120453701)) (lf 9224444023324234301610) (lf 3375457)) (node (node (lf 131403519221927) (lf 16845930564) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 134155988795496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192074449) (lf 139649520484396))) (node (node (node (lf 13355835527) (lf 7379562415175108132908) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023607) (lf 8707908112678497615880) (lf 66524816023607) (lf 66524816023607)) (lf 761939) (lf 66528306077785)) (node (node (lf 1237015) (lf 136352864600136) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 130851950936086) (lf 1581247) (lf 1581247)) (lf 15906676901) (lf 3391773)) (node (node (lf 3825524745) (lf 1130494776001740822) (lf 3825524745) (lf 3825524745)) (node (lf 57730333810761) (lf 7674728341350577111096) (lf 57730333810761) (lf 57730333810761)) (lf 139104396091621) (lf 3162479)) (node (node (lf 131953275027628) (lf 16846225512) (lf 131953275027628) (lf 131953275027628)) (lf 130855441318030) (lf 16443662515) (lf 131953475846196))) (node (node (node (lf 11476787339) (lf 9371765740242601426990) (lf 11476787339) (lf 11476787339)) (node (lf 1116998273120780468) (lf 7969876222341210996748) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 8389369885) (lf 1121531563521933496)) (node (node (lf 5973155861) (lf 136353804124246) (lf 5973155861) (lf 5973155861)) (node (lf 12953575601) (lf 118758262374436) (lf 12953575601) (lf 12953575601)) (lf 16040927463) (lf 3326259)) (node (node (lf 59926403915789) (lf 1130522264866586662) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 8707800059272789360708) (lf 128107668906181) (lf 128107668906181)) (lf 1957999) (lf 3391869)) (node (node (lf 93091568025198314593337364) (lf 7674512142180183867400) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16175079633) (lf 139104933028021) (lf 136352327729216)))) (node (node (node (node (lf 4630618117) (lf 2064508) (lf 4630618117) (lf 4630618117)) (node (lf 65424767508519) (lf 882802293115224072) (lf 65424767508519) (lf 65424767508519)) (lf 135804250415255) (lf 140204444672243)) (node (node (lf 1215997189164187654) (lf 105565330604086) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1548349) (lf 7674674278363839266836) (lf 1548349) (lf 1548349)) (lf 15101272273) (lf 9335178535360133824700)) (node (node (lf 15101075613) (lf 1130538755527983112) (lf 15101075613) (lf 15101075613)) (node (lf 12027736550504451858438) (lf 127554489745446) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 136904835899593) (lf 3227975)) (node (node (lf 8707655931444491223180) (lf 1130533261190987832) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162629) (lf 8707836094666878156880) (lf 59928820162629) (lf 59928820162629)) (lf 9372026984762366017710) (lf 138548935098396))) (node (node (node (lf 1543626759) (lf 112160655638556) (lf 1543626759) (lf 1543626759)) (node (lf 135801968320663) (lf 8560172030501967134728) (lf 135801968320663) (lf 135801968320663)) (lf 6510288969) (lf 9372063017957968363702)) (node (node (lf 945853788350218387) (lf 123158187999296) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12684992669) (lf 101165136543766) (lf 12684992669) (lf 12684992669)) (lf 7047258181) (lf 3482023)) (node (node (lf 10847144912193109417990) (lf 16845488142) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852103) (lf 1098987172541661254) (lf 48933703852103) (lf 48933703852103)) (lf 68727060930605) (lf 3490145)) (node (node (lf 131403384938639) (lf 16845946950) (lf 131403384938639) (lf 131403384938639)) (lf 14027415695) (lf 132507057856689) (lf 109962840309806))) (node (node (node (lf 1122313) (lf 9371810775139363586092) (lf 1122313) (lf 1122313)) (node (lf 4362543157) (lf 134149546344456) (lf 4362543157) (lf 4362543157)) (lf 1810635) (lf 13872496543862660726840)) (node (node (lf 12282159239) (lf 9298122893429356281928) (lf 12282159239) (lf 12282159239)) (node (lf 17114325175) (lf 6789149506826970382372) (lf 17114325175) (lf 17114325175)) (lf 9003074085041038983332) (lf 3522845)) (node (node (lf 7046897701) (lf 1130522263792844822) (lf 7046897701) (lf 7046897701)) (node (lf 114912455614661) (lf 8560226100085774745656) (lf 114912455614661) (lf 114912455614661)) (lf 139104396091565) (lf 3408241)) (node (node (lf 3691421747) (lf 1130537662861443182) (lf 3691421747) (lf 3691421747)) (lf 62128917192781) (lf 9224480056519836713138) (lf 105565330604086))) (node (node (node (lf 42334217805837) (lf 9371864819434403758126) (lf 42334217805837) (lf 42334217805837)) (node (lf 516157) (lf 8707836057283482812428) (lf 516157) (lf 516157)) (lf 16980353229) (lf 1121530463204868280)) (node (node (lf 237595) (lf 139654889193596) (lf 237595) (lf 237595)) (node (lf 1459221259950293061) (lf 828759099599945766) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 16577847527) (lf 3506491)) (node (node (lf 97318390292645) (lf 16845684774) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013001) (lf 118760409858116) (lf 119311039013001) (lf 119311039013001)) (lf 69826438324271) (lf 3539325)) (node (node (lf 134702322573477) (lf 7231799291609604079624) (lf 134702322573477) (lf 134702322573477)) (lf 1522279351986053138) (lf 9298276040563618513076) (lf 1638472))))) (node (node (node (node (node (lf 1106053) (lf 138551887888456) (lf 1106053) (lf 1106053)) (node (lf 134702591025317) (lf 6125057697579801018376) (lf 134702591025317) (lf 134702591025317)) (lf 1761367) (lf 2023543)) (node (node (lf 112710479093899) (lf 7379517383576880857140) (lf 112710479093899) (lf 112710479093899)) (node (lf 1564861) (lf 107761669537806) (lf 1564861) (lf 1564861)) (lf 8523604055) (lf 2056435)) (node (node (lf 14832345237) (lf 1130494775062216712) (lf 14832345237) (lf 14832345237)) (node (lf 125907840344261) (lf 1062946280223637542) (lf 125907840344261) (lf 125907840344261)) (lf 15503777959) (lf 3440961)) (node (node (lf 130303739125901) (lf 138003206242392) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560226109437932765320) (lf 134153572876356) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507192090799) (lf 3506559))) (node (node (node (lf 11074084997) (lf 138555109113976) (lf 11074084997) (lf 11074084997)) (node (lf 93696104703966975552176150) (lf 1062946278210371592) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1108004270019068102) (lf 140204444672183)) (node (node (lf 1171595) (lf 9150503894947532996662) (lf 1171595) (lf 1171595)) (node (lf 4094074909) (lf 8560226080294565445652) (lf 4094074909) (lf 4094074909)) (lf 1594336947366314084) (lf 14093884496544365527102)) (node (node (lf 10773348927599370608644) (lf 138000521592844) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 127008023060679) (lf 972878686393663544) (lf 127008023060679) (lf 127008023060679)) (lf 1117024664621465800) (lf 3178833)) (node (node (lf 61026049777679) (lf 1130512371275055172) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 134154378182736) (lf 114912724082885) (lf 114912724082885)) (lf 62129722695761) (lf 105564659515436))) (node (node (node (lf 4765048839) (lf 6641611587432091074604) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651826838) (lf 8560181037701221892104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 136903762043081) (lf 2039929)) (node (node (lf 29139004465157) (lf 9150548936441364922432) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362592303) (lf 8560226081394077073430) (lf 4362592303) (lf 4362592303)) (lf 6778560549) (lf 3326221)) (node (node (lf 126456052433063) (lf 1130512368053829652) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729259986953) (lf 1062968271127281752) (lf 57729259986953) (lf 57729259986953)) (lf 110016824868412175078228012) (lf 3228003)) (node (node (lf 8781505959783715618958) (lf 1130534362850115672) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 13624729743) (lf 1085498367919390896) (lf 138550143057966))) (node (node (node (lf 109960357789828) (lf 9371864818334892130348) (lf 109960357789828) (lf 109960357789828)) (node (lf 8120705081) (lf 82472767504396) (lf 8120705081) (lf 8120705081)) (lf 137453719142602) (lf 136905775456441)) (node (node (lf 3825393685) (lf 117661435084876) (lf 3825393685) (lf 3825393685)) (node (lf 1441187619047702584) (lf 1062946280089419812) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047274535) (lf 3162407)) (node (node (lf 11745468587) (lf 16845553686) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 130854232637496) (lf 128107132035271) (lf 128107132035271)) (lf 139104127393965) (lf 3252619)) (node (node (lf 12282388627) (lf 16846340214) (lf 12282388627) (lf 12282388627)) (lf 1513271053890756680) (lf 13724936103172250681396) (lf 136351656640566)))) (node (node (node (node (lf 1204359) (lf 136353133035596) (lf 1204359) (lf 1204359)) (node (lf 6936804533563976614036) (lf 90169080578056) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 65426780905495) (lf 66528440148023)) (node (node (lf 112711552966797) (lf 109963242962996) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564851) (lf 792723704303091732) (lf 1564851) (lf 1564851)) (lf 1585320401457348696) (lf 14020088513050138345532)) (node (node (lf 1237135) (lf 1130512367248523272) (lf 1237135) (lf 1237135)) (node (lf 112163609419908) (lf 101166210285606) (lf 112163609419908) (lf 112163609419908)) (lf 8121098345) (lf 3178821)) (node (node (lf 103915728511117) (lf 138005085290612) (lf 103915728511117) (lf 103915728511117)) (node (lf 1486246156249423882) (lf 114362497499206) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 140203907735727) (lf 98966515908636))) (node (node (node (lf 13221601413) (lf 7084369465202851627036) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091751) (lf 7674674271766769500168) (lf 105015777091751) (lf 105015777091751)) (lf 1108003719927611542) (lf 140204310421719)) (node (node (lf 1433743) (lf 9298276005921082507318) (lf 1433743) (lf 1433743)) (node (lf 8389107741) (lf 8707908119275567382548) (lf 8389107741) (lf 8389107741)) (lf 1925351) (lf 140204511707326)) (node (node (lf 125906229436549) (lf 1130533258238197772) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044231) (lf 891820490170613828) (lf 127008023044231) (lf 127008023044231)) (lf 15906726059) (lf 3490135)) (node (node (lf 131403519221931) (lf 1130534361507938372) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898132676) (lf 130856380121176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507192107241) (lf 131952938975276))) (node (node (node (lf 13355786375) (lf 100067101294636) (lf 13355786375) (lf 13355786375)) (node (lf 3825655861) (lf 114358336749576) (lf 3825655861) (lf 3825655861)) (lf 136354006221000) (lf 66528440295513)) (node (node (lf 98966516703378) (lf 9150503904843137646664) (lf 98966516703378) (lf 98966516703378)) (node (lf 8523341871) (lf 8707908120375079010326) (lf 8523341871) (lf 8523341871)) (lf 15638241445) (lf 3408153)) (node (node (lf 3825524773) (lf 1130534358286712852) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745221) (lf 15570698344) (lf 57730333745221) (lf 57730333745221)) (lf 139104127639757) (lf 3211625)) (node (node (lf 132504104607919) (lf 1130533264412213352) (lf 132504104607919) (lf 132504104607919)) (lf 114362766901390) (lf 7986913395) (lf 109963242962996))) (node (node (node (lf 1006739467) (lf 8855401020266358947884) (lf 1006739467) (lf 1006739467)) (node (lf 136902151184567) (lf 1098975075497836556) (lf 136902151184567) (lf 136902151184567)) (lf 6510321693) (lf 136905641107641)) (node (node (lf 5973155863) (lf 139651667968076) (lf 5973155863) (lf 5973155863)) (node (lf 175926223028280) (lf 107763145932836) (lf 175926223028280) (lf 175926223028280)) (lf 7986798663) (lf 3359023)) (node (node (lf 15772016811) (lf 1130504672680280102) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 108864805060676) (lf 128106595147913) (lf 128106595147913)) (lf 9298240007368015970476) (lf 3187075)) (node (node (lf 1482805) (lf 6789068426640514777096) (lf 1482805) (lf 1482805)) (lf 16174948557) (lf 136905641320629) (lf 112163071557696)))) (node (node (node (node (lf 872488965) (lf 1835104) (lf 872488965) (lf 872488965)) (node (lf 9002857884217955877012) (lf 8560036922513145774088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 119311441748119) (lf 69826975162423)) (node (node (lf 918828892453707914) (lf 131953475846196) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 2056371) (lf 1044931880506163220) (lf 2056371) (lf 2056371)) (lf 123709890961617) (lf 1139548161054703804)) (node (node (lf 1581213) (lf 1130533257969762312) (lf 1581213) (lf 1581213)) (node (lf 1630279) (lf 8560226090190170095654) (lf 1630279) (lf 1630279)) (lf 136904835915977) (lf 3293509)) (node (node (lf 130303739076749) (lf 1130512370469748792) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 129755660517446) (lf 1925323) (lf 1925323)) (lf 17114718439) (lf 1277980))) (node (node (node (lf 7231862348606289805445) (lf 9150449837458353291292) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617327796375) (lf 7305793433487435923464) (lf 100617327796375) (lf 100617327796375)) (lf 5973401673) (lf 140204310192311)) (node (node (lf 14161191059) (lf 9150503900445091135552) (lf 14161191059) (lf 14161191059)) (node (lf 12685058221) (lf 91269531746326) (lf 12685058221) (lf 12685058221)) (lf 1876069) (lf 3326211)) (node (node (lf 125356406513796) (lf 1130522263255973902) (lf 125356406513796) (lf 125356406513796)) (node (lf 48933166964805) (lf 13154779204) (lf 48933166964805) (lf 48933166964805)) (lf 1941613) (lf 3408225)) (node (node (lf 131403519221903) (lf 1130531063107223622) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 135255768875116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192074417) (lf 98967723868206))) (node (node (node (lf 11208417415) (lf 105564659515436) (lf 11208417415) (lf 11208417415)) (node (lf 466999) (lf 127552476479496) (lf 466999) (lf 466999)) (lf 778315) (lf 66528306077753)) (node (node (lf 5838921751) (lf 138551887888456) (lf 5838921751) (lf 5838921751)) (node (lf 17114341567) (lf 134150485868566) (lf 17114341567) (lf 17114341567)) (lf 16443547845) (lf 3440925)) (node (node (lf 7046897703) (lf 1130504671606538262) (lf 7046897703) (lf 7046897703)) (node (lf 48933703852041) (lf 8560172056890246201400) (lf 48933703852041) (lf 48933703852041)) (lf 132507057823949) (lf 3211631)) (node (node (lf 1080969475564880044) (lf 1130534364192292972) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1712209) (lf 16577880275) (lf 136351522422836))) (node (node (node (lf 909820592747806859) (lf 7379562416274619760686) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 136351858475188) (lf 107761535320076) (lf 136351858475188) (lf 136351858475188)) (lf 15101305037) (lf 1121531563521802424)) (node (node (lf 5973155849) (lf 136355548954736) (lf 5973155849) (lf 5973155849)) (node (lf 12953526449) (lf 127554355527716) (lf 12953526449) (lf 12953526449)) (lf 16577798375) (lf 3424565)) (node (node (lf 11068532857727317475340) (lf 1130531060959739942) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119310502109321) (lf 114362363281476) (lf 119310502109321) (lf 119310502109321)) (lf 69826572574827) (lf 3416479)) (node (node (lf 101716973740197) (lf 8559955857719852957704) (lf 101716973740197) (lf 101716973740197)) (lf 132506252353741) (lf 136905641205941) (lf 138551351017536)))) (node (node (node (node (lf 4630683653) (lf 2080894) (lf 4630683653) (lf 4630683653)) (node (lf 30239992635415) (lf 891809492369981448) (lf 30239992635415) (lf 30239992635415)) (lf 135804116164807) (lf 136905775538391)) (node (node (lf 148435076464646) (lf 9150449851752004452406) (lf 148435076464646) (lf 148435076464646)) (node (lf 4362575925) (lf 8560117993903508357140) (lf 4362575925) (lf 4362575925)) (lf 123709823844560) (lf 2089087)) (node (node (lf 15033958556) (lf 16845438984) (lf 15033958556) (lf 15033958556)) (node (lf 1468229559387742214) (lf 129753513033766) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 136905372803273) (lf 3293511)) (node (node (lf 8707709976289488486540) (lf 1130534360702631992) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 118761215164496) (lf 44535388872717) (lf 44535388872717)) (lf 1974385) (lf 139648446742556))) (node (node (node (lf 2617368583) (lf 117658213859356) (lf 2617368583) (lf 2617368583)) (node (lf 7010591510958326464662) (lf 8707745983091911983112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8120967257) (lf 9372063017957968232630)) (node (node (lf 1220629) (lf 131954281152576) (lf 1220629) (lf 1220629)) (node (lf 16980091053) (lf 7674728322658879438870) (lf 16980091053) (lf 16980091053)) (lf 7852630117) (lf 3514795)) (node (node (lf 100617059360903) (lf 1130485979774369812) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 13288996934) (lf 57729796874311) (lf 57729796874311)) (lf 62129722466349) (lf 3514795)) (node (node (lf 7010555477762724118670) (lf 1130533262801600592) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 16040730823) (lf 132507057660081) (lf 112161863598126))) (node (node (node (lf 598025) (lf 109962706092076) (lf 598025) (lf 598025)) (node (lf 66524816023605) (lf 135249057988616) (lf 66524816023605) (lf 66524816023605)) (lf 2056413) (lf 136905775554793)) (node (node (lf 14429642887) (lf 9371909869724328706120) (lf 14429642887) (lf 14429642887)) (node (lf 1564847) (lf 91270471270436) (lf 1564847) (lf 1564847)) (lf 1892455) (lf 3178789)) (node (node (lf 7046733833) (lf 1130531059885998102) (lf 7046733833) (lf 7046733833)) (node (lf 119310502125765) (lf 114361557975096) (lf 119310502125765) (lf 119310502125765)) (lf 132507057627309) (lf 3457393)) (node (node (lf 11289920813158069854226) (lf 1130538762373087342) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 62128917192777) (lf 2007157) (lf 109963377180726))) (node (node (node (lf 9887652997285959254020) (lf 136351119769646) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 499755) (lf 118756651761676) (lf 499755) (lf 499755)) (lf 14832738461) (lf 1024123)) (node (node (lf 1286173) (lf 1130480481410842632) (lf 1286173) (lf 1286173)) (node (lf 1459208065542299652) (lf 882802295128490022) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 16040911047) (lf 3522875)) (node (node (lf 97318390292621) (lf 138001058758712) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035209) (lf 8707908145663846449220) (lf 128107132035209) (lf 128107132035209)) (lf 69826438291503) (lf 3359103)) (node (node (lf 134702322573461) (lf 7674521149379438624776) (lf 134702322573461) (lf 134702322573461)) (lf 16309215443) (lf 1135043461982863540) (lf 117661166649416))))) (node (node (node (node (node (lf 1138821) (lf 139651399532616) (lf 1138821) (lf 1138821)) (node (lf 134702591025301) (lf 792723703497785352) (lf 134702591025301) (lf 134702591025301)) (lf 65426915254343) (lf 69827109511283)) (node (node (lf 95118293049477) (lf 9150404814656219037748) (lf 95118293049477) (lf 95118293049477)) (node (lf 1548467) (lf 118756785979406) (lf 1548467) (lf 1548467)) (lf 1843297) (lf 2056427)) (node (node (lf 12684861581) (lf 138000521560072) (lf 12684861581) (lf 12684861581)) (node (lf 112713432342661) (lf 11812519974) (lf 112713432342661) (lf 112713432342661)) (lf 9076870068535266164902) (lf 3506497)) (node (node (lf 103915728511141) (lf 138004279984232) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262138234951729288) (lf 7969930297422576746566) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175194343) (lf 3539327))) (node (node (node (lf 13221568645) (lf 139654620758136) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730989123407757334) (lf 1098975075229401096) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 972895731106496662) (lf 136905775440087)) (node (node (lf 11745222795) (lf 9298077847537477845046) (lf 11745222795) (lf 11745222795)) (node (lf 8389107765) (lf 8707800032884510294036) (lf 8389107765) (lf 8389107765)) (lf 1892581) (lf 140204511772910)) (node (node (lf 99517413499013) (lf 1130504670935449612) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 1044936280431722552) (lf 118210990497927) (lf 118210990497927)) (lf 1117024664621449416) (lf 3211601)) (node (node (lf 11142112669538808283150) (lf 1130522266879852612) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871693) (lf 8707908156658962727000) (lf 130305886871693) (lf 130305886871693)) (lf 1657386792662171728) (lf 109962706092076))) (node (node (node (lf 9597689991) (lf 7527055302971760164908) (lf 9597689991) (lf 9597689991)) (node (lf 9076653868811560468630) (lf 108860778528776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 136904298930377) (lf 66528440393833)) (node (node (lf 99516339626131) (lf 9372062987713613070400) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523358271) (lf 8707800033984021921814) (lf 8523358271) (lf 8523358271)) (lf 15906709733) (lf 3162383)) (node (node (lf 126455515504774) (lf 1130522263658627092) (lf 126455515504774) (lf 126455515504774)) (node (lf 48933703852101) (lf 1098997068146311256) (lf 48933703852101) (lf 48933703852101)) (lf 139104396091627) (lf 3260771)) (node (node (lf 8781505959233624260750) (lf 1130537661385048152) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16040681615) (lf 1085498367650955440) (lf 139649654702126))) (node (node (node (lf 13422895238) (lf 117659287601196) (lf 13422895238) (lf 13422895238)) (node (lf 991289) (lf 90169349013516) (lf 991289) (lf 991289)) (lf 1810525) (lf 136905775325369)) (node (node (lf 5972877333) (lf 131955086458956) (lf 5972877333) (lf 5972877333)) (node (lf 1441187619047702584) (lf 11812503588) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986864231) (lf 3227943)) (node (node (lf 11611234443) (lf 138000521789476) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 134152767569976) (lf 114912455614601) (lf 114912455614601)) (lf 9298240007368016167116) (lf 3342711)) (node (node (lf 16308953267) (lf 76974940848136) (lf 16308953267) (lf 16308953267)) (lf 12396716473473078755400) (lf 13724918087124272316468) (lf 138550679928886)))) (node (node (node (node (lf 1204363) (lf 138552156323916) (lf 1204363) (lf 1204363)) (node (lf 9002857885867424759972) (lf 792724803009429512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 103367511432038939215151126) (lf 69826975260759)) (node (node (lf 774704907278172292) (lf 7896107282434980642868) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1564843) (lf 6789140490831622602772) (lf 1564843) (lf 1564843)) (lf 1585320401457348688) (lf 139104664527069)) (node (node (lf 1564823) (lf 1130517864806744072) (lf 1564823) (lf 1564823)) (node (lf 1026932878649892996) (lf 7674728331454972461094) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 108807751488355205487820872) (lf 3195205)) (node (node (lf 130304812916909) (lf 138005219508342) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679563) (lf 8560262136579375169606) (lf 1679563) (lf 1679563)) (lf 16175194287) (lf 100066027552796))) (node (node (node (lf 11074183301) (lf 100066027552796) (lf 11074183301) (lf 11074183301)) (node (lf 101717107859607) (lf 7969822176946659196936) (lf 101717107859607) (lf 101717107859607)) (lf 1777753) (lf 140204310421687)) (node (node (lf 3422724115) (lf 109964048269376) (lf 3422724115) (lf 3422724115)) (node (lf 12953559221) (lf 127553281785876) (lf 12953559221) (lf 12953559221)) (lf 1990887) (lf 1148555360443678910)) (node (node (lf 98967590576260) (lf 9396248588) (lf 98967590576260) (lf 98967590576260)) (node (lf 1035945575462789254) (lf 936856486444400708) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16040943819) (lf 3391835)) (node (node (lf 105015240155303) (lf 1130537660042870852) (lf 105015240155303) (lf 105015240155303)) (node (lf 8117504253868195217548) (lf 134154915053656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192107217) (lf 136350985551916))) (node (node (node (lf 10134610055) (lf 9297978762848117375020) (lf 10134610055) (lf 10134610055)) (node (lf 4362543159) (lf 8560262102494514708488) (lf 4362543159) (lf 4362543159)) (lf 136354476007624) (lf 66528440295481)) (node (node (lf 98966046916740) (lf 117661166649416) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575607) (lf 127553416003606) (lf 12953575607) (lf 12953575607)) (lf 16443613413) (lf 3424537)) (node (node (lf 2617548809) (lf 1130537656821645332) (lf 2617548809) (lf 2617548809)) (node (lf 48933166948361) (lf 15839133804) (lf 48933166948361) (lf 48933166948361)) (lf 139104127639725) (lf 3309929)) (node (node (lf 132504104607917) (lf 1130537662458789992) (lf 132504104607917) (lf 132504104607917)) (lf 130855844003982) (lf 16577896691) (lf 112162266251316))) (node (node (node (lf 9597722763) (lf 9298276000423524368428) (lf 9597722763) (lf 9597722763)) (node (lf 136902151184565) (lf 11812306956) (lf 136902151184565) (lf 136902151184565)) (lf 8389369933) (lf 136904835801273)) (node (node (lf 3825377289) (lf 9298276018015710412876) (lf 3825377289) (lf 3825377289)) (node (lf 175926223011896) (lf 108862657576996) (lf 175926223011896) (lf 175926223011896)) (lf 7986798631) (lf 3457327)) (node (node (lf 1053937981860438154) (lf 1130511269750145062) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311039013061) (lf 7969930296323065118788) (lf 119311039013061) (lf 119311039013061)) (lf 9298226494919463764140) (lf 3219847)) (node (node (lf 64325255864357) (lf 7231790284410349322248) (lf 64325255864357) (lf 64325255864357)) (lf 15101206729) (lf 139104664576181) (lf 1572928)))) (node (node (node (node (lf 4630585349) (lf 1966192) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424645268) (lf 91268592222216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 135804250415303) (lf 69826975031351)) (node (node (lf 918828892453707908) (lf 7379562420672666271798) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 2056363) (lf 11812372500) (lf 2056363) (lf 2056363)) (lf 15101305049) (lf 1139548161054572732)) (node (node (lf 1843357) (lf 1130534357481406472) (lf 1843357) (lf 1843357)) (node (lf 1468229559387750471) (lf 114360350015526) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 136905372803301) (lf 3162439)) (node (node (lf 6936768500368374268044) (lf 1130522266074546232) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663115) (lf 134153707094086) (lf 1663115) (lf 1663115)) (lf 16040911023) (lf 131951865233436))) (node (node (node (lf 1105927) (lf 9371810766343270563868) (lf 1105927) (lf 1105927)) (node (lf 135801968418967) (lf 7674728314962298044424) (lf 135801968418967) (lf 135801968418967)) (lf 8120901719) (lf 135805189939383)) (node (node (lf 12013723795) (lf 9371864829330008408128) (lf 12013723795) (lf 12013723795)) (node (lf 12685058205) (lf 11812388886) (lf 12685058205) (lf 12685058205)) (lf 7315726437) (lf 3416479)) (node (node (lf 3691372583) (lf 1130533258372415502) (lf 3691372583) (lf 3691372583)) (node (lf 57729259987013) (lf 1044943977013116998) (lf 57729259987013) (lf 57729259987013)) (lf 68727060930667) (lf 3440993)) (node (node (lf 96218744414351) (lf 1130537660177088582) (lf 96218744414351) (lf 96218744414351)) (lf 8707854109071898083468) (lf 132507191877809) (lf 100067235512366))) (node (node (node (lf 13355901063) (lf 9150449846254446313516) (lf 13355901063) (lf 13355901063)) (node (lf 8120639543) (lf 129751499767816) (lf 8120639543) (lf 8120639543)) (lf 104576584825608356753915930) (lf 66528305946681)) (node (node (lf 12282159251) (lf 139651399532616) (lf 12282159251) (lf 12282159251)) (node (lf 12819292335) (lf 135249997512726) (lf 12819292335) (lf 12819292335)) (lf 16443547813) (lf 3473693)) (node (node (lf 7046750217) (lf 1130511268676403222) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874249) (lf 107764488110136) (lf 57729796874249) (lf 57729796874249)) (lf 132507057823917) (lf 3244399)) (node (node (lf 131954281685166) (lf 1130537662727225452) (lf 131954281685166) (lf 131954281685166)) (lf 53331750395977) (lf 16577880243) (lf 138550545711156))) (node (node (node (lf 1155085) (lf 112161863598126) (lf 1155085) (lf 1155085)) (node (lf 136352328261814) (lf 7969930265536739541004) (lf 136352328261814) (lf 136352328261814)) (lf 16980386013) (lf 9187586568371679461560)) (node (node (lf 1261056277933637652) (lf 138554572243056) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 869299194305118384) (lf 129753378816036) (lf 869299194305118384) (lf 869299194305118384)) (lf 15638257863) (lf 3359031)) (node (node (lf 11068532865973856059404) (lf 1130533259983028262) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595131529) (lf 8560262135479863541828) (lf 128106595131529) (lf 128106595131529)) (lf 69826572574823) (lf 3473789)) (node (node (lf 101716973740181) (lf 81372987424776) (lf 101716973740181) (lf 101716973740181)) (lf 132506252353737) (lf 139104664461493) (lf 139650862661696)))) (node (node (node (node (lf 4630814725) (lf 136355548954736) (lf 4630814725) (lf 4630814725)) (node (lf 65424633258023) (lf 936845488643768328) (lf 65424633258023) (lf 65424633258023)) (lf 118211661586583) (lf 136905775538359)) (node (node (lf 1215997189164187654) (lf 7896107283534492270646) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4362575917) (lf 101165002326036) (lf 4362575917) (lf 4362575917)) (lf 843877) (lf 14093884496544902529118)) (node (node (lf 3557138469) (lf 1130481581190922252) (lf 3557138469) (lf 3557138469)) (node (lf 14430052551) (lf 134151559610406) (lf 14430052551) (lf 14430052551)) (lf 1117024664621465828) (lf 3342663)) (node (node (lf 8707709974640019669132) (lf 1130537659237564472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 8707908152260916215888) (lf 59928820162573) (lf 59928820162573)) (lf 62129856946281) (lf 95669054717996))) (node (node (node (lf 4764852231) (lf 136349911810076) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651925158) (lf 107761266884616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8120901705) (lf 9150697582724241866934)) (node (node (lf 1946329107) (lf 136352327729216) (lf 1946329107) (lf 1946329107)) (node (lf 16980091037) (lf 8560172038198548529174) (lf 16980091037) (lf 16980091037)) (lf 7315693637) (lf 3547567)) (node (node (lf 127005875364007) (lf 1130494775867523092) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 1044949474571255888) (lf 44535120453641) (lf 44535120453641)) (lf 68726792429613) (lf 3539297)) (node (node (lf 8781505959783715651750) (lf 16846028880) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027382927) (lf 132506789224625) (lf 1425454))) (node (node (node (lf 9195012228) (lf 9298059827641410191404) (lf 9195012228) (lf 9195012228)) (node (lf 466997) (lf 792714907673067532) (lf 466997) (lf 466997)) (lf 1728715) (lf 136905775554777)) (node (node (lf 14429905047) (lf 9150666034429723279432) (lf 14429905047) (lf 14429905047)) (node (lf 17114325167) (lf 828759099465728036) (lf 17114325167) (lf 17114325167)) (lf 7449944167) (lf 3227941)) (node (node (lf 7046897673) (lf 1130533258909286422) (lf 7046897673) (lf 7046897673)) (node (lf 128106595147973) (lf 118759604551736) (lf 128106595147973) (lf 128106595147973)) (lf 139104127590605) (lf 3482023)) (node (node (lf 12282405043) (lf 16846274670) (lf 12282405043) (lf 12282405043)) (lf 12396716473473078755400) (lf 68727329415221) (lf 112162400469046))) (node (node (node (lf 9887797121270128132100) (lf 9372026949020989390894) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 516147) (lf 90169483231246) (lf 516147) (lf 516147)) (lf 16980353181) (lf 1040507)) (node (node (lf 10478164998020038606868) (lf 1130481580922486792) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11953940561512800755716) (lf 936845490657034278) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16040911015) (lf 3350935)) (node (node (lf 130304007577771) (lf 138001864065092) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906121) (lf 127556503011396) (lf 128107668906121) (lf 128107668906121)) (lf 110621361578709332567834670) (lf 3383707)) (node (node (lf 103916265447589) (lf 7969669054559328321544) (lf 103916265447589) (lf 103916265447589)) (lf 14430134419) (lf 1117027414004498612) (lf 123158724870216))))))
set_option maxRecDepth 524288 in
private def p20887 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cac1fd438d8e420e32141c6fb0505077637981dc8d6b1bc40ee40038d6a000a64ec03f1939320e1a18c82988b011462246998d021a622edc6850bb51a9e34186a68d571a0c35546ad8d061ab2299c6870a651a5e34086968d2b1a0434a46938d021a4a34dc6810d351d6e156875a97df01545f74cb78a0232da605c0551815327e0288c9e98570b6c61540958d0602525f2c05917c92f0e23d8bc299db0a4c147823e99d7037c0a14ce98d8e1c320d0c04b0362051a0cdc19b05120682673c45b079d33961b5806699c7167c2874ce1804e0d840324cc7803a331a66fc52b0acd33760eb878703b12eee16b8bba8dd31bfc3744cdb84520a6266cc38f0765335e023806099ab009c1ba8c2e99a714ac5db4bef84762fba5f9c65f17e5334622f842c999f08c4666c5030289332e1c783ca999305240a38229035d331e25d8300998b2efc1724cc3985a119405c8402998302d42324cbf80aa08ec0a54cbd89c60c6265dc0a7002132e6204831a98f7138c63d4c8b8a06322a607c599181d319602b8c64996f015c211832e9827120c6094cb58b6a14823b6c38f08c91b1e3b686c68eaf1d943ab46f98efe1be41414cb385ea076224fc49f063132c60118060995f18ac1214cad8c5610aa655c02300bd323e27a851e8e1f1c3c3b78045191d32a6010805e994f00840304ca588be1092100c1a30b0107de10081f70531328e1c783ce9943040c0484c6589ee0da46324c9f8362301220ec41d08c9327627483189937040c014809080e701cc0b74c998c3612ca641c0391905325e2e98298992b16ec28f4c9386be14823a1c2f503ad1c563b7874309491ace3598714992313dc1af84cb0a45323e38c8c44990b132c6424c8d8a5615aa645c231029131d663a8566991305b414c4c87802e31ca642c0311909302e27c8c0a990b0dcc1884c8389da101c18d418d800a0034065417d831a05f414c4c8197b61c6263fc385089d31de002800d18ed1c5e38b870c98fb12c42cd4415882a119263dc31918f330c43a54c778206032a63ac4b10bf131ce2608300986f0d8461b4c71889e0c7c2254c6f89da103418d42458a020134197424384860a341224c6d899219a42914c6b804201ba634c5f903c615c2633c0250dcf0134032409b81361b9c364c7650d91319620c832e98c712bc0d88c6180a2051a10bc37f00cd084e10b82870425317e18f842497b301645ec4be785be2f9a62ec02100be002c0494c098c4a302262dc02b025d180e1338263111517f61c783cc8ae3180c25585fc8adb15c4254856c8dd71d7c3754c5985ae08f262bc4a718ab12a42cd46ef835219fc37747178eda1c5c18c406f80de024a629c2990c83175c0f5463d8c7a12bc320414b8a06052a628c47506251bf6141870b0df9313e26c8312989b06640d081670121312e31d86390476109a624c06f0121311e0b38010988b13c418c4c43808a0c6a370c6e10ec31d643b04c4183be0a6261fc031019530f627f84b28bc31f442f0881a987730c43924c3986ea30de0138310986b12cc34285d508c930ce279851e8ee71b8c0924769858a0b9a35bc7730d6e1cd424646b98d721da2618c76d0e2d30be02480608d1319f43444c2d8d0a30b236fc4bb06920bfa361c6c30dbd30b62e88464812f02c4065409585c21ab2003c095000e025a612cc25091930ae34186350d55305616a8c1497fb0b145fe469f8cfe182434f4c29855615043464c27891e30961758c238e761cf43834c218a5603422d3c46f0a72169a60fc68305aa1ab234cc47b0d3130761ca86870b221ab4147853281a31a0434b86990b9e133c25940cd819a00240684069804a135c102813480cf01a40028066983701240334c1980620c3260bc42108c93056341861b0d55304e24786a518231af439946cf8ed61b3a607c2df0d513036265830a981708bc0a44c0985b61aa2603c52b033d301627c81469807079c14c4c0186ca2ffe27b832e97fb0a8c1754bfb8062033a5fcc0b101c11d8e18983e906211d4e3b687528d671acc3b14bf78772107c2324bf589b200cc1874bf38b9e18fa0d7c1af03560a625f8c475071e0fac1d746af8d06052c27f85030d5d2fbe281814897db02b40e14beb815a05940e14be3871e2f8a5f4cbd5091d2f9e34185990d592f96282814a97c70fa41d746c38eca1b0a3a8c7650ea12f862e785f897bf11dc15c8bdd8d021a625edc76f0e1d2f66282814897af1b4c39a4bd58db21cd2396c73d0e591b8e38a87310dc52f4e23d83b4978b0ac45e246a98d061aa25e8c70f0ede1d3243ac2c7059a21d25e7c5e1054e1a2a5e6c52b0ad1149e0b281be8a4b1494253852697970bb43bc475d80ee14d45e246bb8d761d725e4c6bd0ee12f061528bc0978f091c14981c6978b05940ce46e58dca1db43864bc38d020af42b2869a8b5314342d4475b8cfa1d6a5e0c67d08e617843454bbf8e061b4e3ba86d2977b1df4173485f85460a7c42f4bbb83be1e1e0b282b505311e0e07d847301fd1df636c87028eb711cc345474189aa0c42384c78705ce1afe35f87088d631ac43a084a48ddf1a943c1875f0ddd1bb63bf86ec8b4f169c346875b0db31dd43b946bd8efe1df2249c0770339124617582ef8efa1dfc38042ed8d7a1b6213dc2ef04f60bb2228c49308a212425dcc25105860bb25dbc3950795) (ReplayFast.packedGroup 6 0xb843554e159846123a709c5f30d2938462c580949c1f11cc0804e0d8b2a18843534e0b871e0fac1d94e0987e61272703c0311b0938162b286989c0716442594df387da336264cc621193109fe1708112844f00946f94225844e09fc112457f8a5215fa686c4bb190e194c6864e0186ce329a6ffc0310625338e25b8ce2986f132c61b4c75899e31d26fecbdb1bb137ee1f485fc9bf3011c1e6408b8ace022c2b443ab89a200b41d54dd989760bfa1adc35b1bb12fa65f4868c832b00ac0ca4df7805e37ca6f1c0331be51b062dd84f91bc501f6360807c832b134c0ca8132991f19946474df58b76131c2b54d3b8b76131c69d4df3831636726f8c023019537be01c870d186234fa6f6c5bf1a6537ae04c83cc9bd32f3c17f4de78a020cba6f2c473055a1a32696c0591a59378e26385209bc31fe43c9807b0f4d377e2b983ca9bbb17ac2ed43a989a20ea26edc07b0f3d0c6e01c831a9bb313446ec43a987520c2a6ecc3a9061d375e1bb83109bab12b42b74dd386e619bc2914dd18ee60bfa682cd0505fd348e28280591a45373e03d81008a9315242aa84b29b0711ac6c14dcd8c56037c2144dcb857e11fc6d58bdd0bd6370a678c3f1063e02b4678452f8d0e14bc2324dc988da359a6e3c0d901ba00426e2c44f0855370e2a98547096537062f785f7096536fe2418d5d182212326dec4af094e17fa6aec2cb1ab936ee5eb848e9b7313543a0831104fb0224085417988be10a20bac17904fa05d26dbccd107a536d61f68ca29b670e3c1da4db196e2292c19c8b88964b2c84592834f143136be1a5834914a936b65ba8a3f06ae2dfa6d5c2bf0d2d364623f8d909ad70a7c6c941c58c461aaa0e0c1c5051e0702394c4691ad61ca22c6c58d05be1ab2173c2e71b530bbc3514da788d61c8a6d2c3ff0175368e1598bdc9b4301440a14d9f872e01d26cec4d3026535be05e8d6e98fb12bc63e4d9b88de1a326acc5d71ab1366626981309b2f15e43504d9589f6166a6aec4831ab9364e0b181769b230afc5ee4d8f88de1ca2646c5f30d2d31662678c8c827b04f462c454b8aae152c2594d75890a35d2396c2c70d45103e396840e9b1b11dc15e82db17ba1aac356854f1af535fe15e8d7e9b1709641734d898af21a926c3c1df0421361626883109b070b9c6c0c77d0d1935fe23b8d6c828b13fc0a24d7d8e2a1c626bdc4fb01a135e635e86a49aef053c5814d758c121a8a2d5c50d0b552ece2868bb29ae70ab423985350d1935c619484b29adf17741084d6d8ab62f726b5c7790dfe12226b4cc2d0bfd359e06180fe8f031e0436c87229acb085414981989ac70a3c0cc4d6197921a2a6afc6170d45357630586a28eef13cc290472d8e5a1e12390c4d702610e8e3bb8721074504be017812e9ab713340984bc786da2f1a649c4cb1925356605981ea8b6716cc2904d57899a147a3a3c0510e8d355601581329a8b00bc6a24d538ba607aa691c4d90066348a105c02f09ae082c09a4d5186ba0c326a7c4d5062512a625884a90bfd35360588203019d352e26c803306212f465e882fe9a931044232474180621d026a3c3c508c935162668d43840604d26a0c4c505fd34fe19c831886e316fc1b885209a7b0e442994d3b89ee148269cc1df048134de016875e9a6b16fc0ec4d338cde0de42924d3189ee19bc697c3690a45061e0c38cc9094e04d409981f502f606bc14c822d0285061e0c381ff025d34b628281469a57135c09a4d29804a0192693c4cd026534960128cfc9a4705240a38135177604ca690c4d90269347e1bd80669a3b16fc2904d1b89b204ca68cc189026532e617a81d0876f009402f43b18762116c1db45c38aba170a3a3c1bb0e8d2fce16c82408a5b010c65c41858a06061211dc5eb0965061611d8bf280e30614296807085fb01b41ce82fc8e4b0b3c17b449f80360e7424f4457891a115c39a449f87c61c9c3928bdb1862127a1d5c3ab0625345e28181469a2b05b42594d1388be0f3a650c38f072e3282688c6430b9e19ea687c53100e301c40b74d0d97a2143a685c4f3098e16b428f4d09809a017a683c39b0dbd34165e783e29a07064462e4d01871e0eb267fc2db053133f6024805e99f711dc3494cf98e7a127267bc4b70b4a143a115c22b01c133a62ea840285fb027c67482fc8ed7006c3b54cf5850a091a679c02709960c3a678c58f07a133be01386e699d700746394cc783c202ea031c04b00c532560f280ba8eb31d6456f4c4f99020c6a625c38f075d1c5e27187169853012c3a44bcf8df61c425e3c04d17fd1dfe16c811287270e4c03a477585ae2f1a24fc49f05fd1dbe27e832e8ed70e7436f476588be0f323afc4cb06211d66571815515b11d260d9874789fe051a04dc09b02751d16282832e8e7b116c1e6473b8a06312a33ec05519d5169e33e85a68e6300cc627472f808e017a395c4c719291ca633e8c288d3f121434f40ff81f603fa080c0fb02011a8633f86a08d4719fc35147238cfa2f3a345c67d0d151a3633e868c8d4b19fc352470b869a331a36dc70b0db51bfe39e873a83bb1bfc0ee40038dfe000a365c6ff0d951b1637f86c48e3b1cc438e47218ebe1c8a37ac76b0de9115e3ba84568def1dfc37b46b58eb21ad237dc7650e511b063b786c0894b1d2425246f38e8e1292378c7450949115e397845687f7)) (q (ReplayFast.packedGroup 6 0x3402f45e9805634aa2f2c02b00520832250c5e9094217927a8c3d3063e0fe27a7c1d916553d3604b8f2e9e970844017820e843f040c10f4f498042018a289c3f10a260c841c24f47866235027a2c1c717b23baa7a1c22f0362044a7a0c155142d303e1f4831f015a17f22ccc0ad1c520e3c2cc8c0f1e7f0f3c77583e9196d3ac60b580850725070618f8eb0827b02b42c781c081b7036c09e4f3d8e121a92797c20d1e5e04ca2b4c4d30ad13cee1578f188f0b1e143524e4383be17d42f68e4299131a1c64445938b26165c25940d781b6035c0084f39815a38a479acf3500aa06f279bc20f005e025a733c6851ccd3cd60e181bd09fe0522799c2b9191935ee23f8d911af614ac04a427d88fa0adc13e4f3187fe119275ec29f05d535c61e783d1072a35c26aac2d91d79087e7978d550419069e10f81a69e5f083426b82109e5b0e542b74f2b80ae0382726c1df1c993ca610784d31ce9032e05a80ca9e4f003c0654f2585aa074c17b41779d0a05da791c4d317993c8616382ea9e3f18941204f1d8a3a19ea3adc77d0eb53c2e1cd8d4083530b342bc81a89d3b0ca41e54ad995b2307a3c2c2ed0f093a5616a82f6942b056c5814a1185aa3a52502c3f11d391bae26784c90b811b5e5088a0502b628520bac6d70dd605d25e8c3a117a135de6228b5895c7156c6c84ad98b223c2a503ca0715c635dc5114a07940e055c0ae8ad89e37036c06b8c468283367c2cb80110282071a6bdce171af6025278cc2d105ed358e6b182f69e2f13ec2164d978592365a78acca91e2728a4583814f15cd3bce15a81f51de5281e5038151141d3afe15a81271d7d3c4608683d29e1f13fc2cd4f0d8d5a1aac2c8862e9e1716546e04f09856a17dc2b086949e0f002c0a14f05810601d271dc51d1c751e0e15687829e070c841e84f0187fa18742f68e769dff152c73984b29dfb33f448e4efb866e290277cc3c908553bde2278b4a8c670ab43194ef581ce27da779c18305313bc673d81129ddf116c1e94eed920e25f40af89869dd70e3c1e94ee988c60f4a773c31f07953abe7578a169dcb268c4e9815b12d13b8e4d189d302be2472630c50318c13b8628f8c3309ea1aa276fc4f50c753a662b98e989dbb383470186ac9db72d8476cced302aa054c52a4ed7859a35d276ac1f905313b4e5868a1702b22b72768cb5f159603a45284ecf83be189411f4ecd80920382765c4fb18fa18ea764c0550e913aee0248eba9d8f012c0a44ec585a60bda761c6050ae61a82760ccfd0e5e044a727ce4f0ef538e62ab8e3897db072c0b282dd17d93afe04381969d7b18ac06f82409d77011c0894eb985b63a52237c46f073e1a326dbc0551b6d3ade00281429d6b023423e8cd89d67147422283f1063e0e241c0802700be01240558eb18eca109a757ca0d02a22952750c1df1d122eec3428ea09c6f0b0c71b46338f061d6c05e86329d5b0784058820c9d570a4c10a4ea985461a2a753c6350d513a962f98daa97db163c5f64ea38ab6384a6cbc60b1b2d3a860ef8bbb05ae1a1c7214e9f89f6190a74ec51d07113a6e1c783b51ca2352a74cc6050d513a5e18f83828a6314c403946af85c2051435786a69d2b162c3564e938ab21a62748c31f07a13a362c78e8c9d1f116422f83b49d1b02b46da42df8b320b7a745c68702d20a62744c2b5025217d41074e6f811a39ba743c1290bea084a73dc0ab1cf51e1e0f08786997702a465d427d819209f26b5cd6b1d0b1bac36b4e83856a155c094819e9d0301540a34e7f818e03240084e7d8806119273dc0a500211abe65f86af00a209fa2c4c4450b1139e61498289041d39de0f185da9ceb083c108802f02650b7e16f86a702ca02b47148bef038d39ce1ca85329ce307840084e6f88fa042a319c5dd042918be319862e9cdb117c1e54d278056349a735c051029139a628e85c69ccf078c14c4e658956129c31f4e639c820852730c29902d212ca72fc74b1862327272ec00f01c117562ea84b29cb707d414c4e5983ea067a317c62f0965395e3128e169cab05a469e4e5385862ef2728c3e919b1393e35f82ea9c9b0b6414c4e4b849209ea68cc02b1a3139263bd86bf1c45366e29c8d9a9c8f0c1426d4e4584c609ea721c4b31c7a04fc11f4e418526067a71fc19b033e05940eb4e3d8c3e18a425945838b06161c2594bf383be2fca71dc3f10b8d38e615a81cb025205940cc4589863e10aa2c2c5850b1212ca71bc25105c9127e199849e982719fc6094d0d86b234326c1c2a31b0536e626a8db89b130b346c44ce389be338a69fc0391a7d374e2658dd29acf0a946b34ca1805232821b8c4cb06e138d600e8300845702dc1154e338552373a6afc2cb1abd384e15c8e129c1f0ab47074e0b88ea382a700c04d1c01350600f8d40992713dc6494c87869e321a0c2c41b03091cae27c872a98df010c6374dff89aa37fa68dc0331a3536ae23f8daa99e70ddc679474580b21d12718c46907b6123a6e7c4711b9d38be23882e9177e373a6b7c2ad08e61b4c36c80ff1ade1d6a6afc4851abd38b624282c70c1236a47114e2b871e0fac1e743f588ea0fd424e4db9861611f46dc4e2985ba02b40894e2789061232712c48108da1232711c26504f5388606f877e9c3f11d41f5849c9c3b0fcc1e7845b0939386e21984509c33123460886a29c2f) (q (ReplayFast.packedGroup 6 0x400451f4b1f963e28340a68a32963f3b4c51f8745066a291a58ec80107ae202a589c51b00cd2b960ac8ae48fff131c3ff8b4f0cca133426387ff200e295c58e8db315ed1b8e00f86e316251ffe3318665163a146c26684c709961ffc8014b13824a05340f78b1e942f2bbc589814d16b11ffe03387ff1ffe285a6b1c01f03de1dca50bc53b0f4d1ffe6b18a171c3e2cc43ff4a178392019c50b834f20032bb40ac8b56963b400c265851b0cca2c7480085390ff1285e51f8a0d14660cd40a68a471a5a285a805caf116ea3ff400f87738ee60c0a804c3dd0ff13ff65788ba503de2d7258ec4c7099a146c3328ffc95ef2d8c57b814d16393ff67fe900795ee05645b150058c562f62801c4cd0a36199433180671ddf2d7c8018af29b6713d402581490c562f1c26584c70a36327c6148f491dde36ca801c15914a1358e1588d62a003019c7ffcfff01ea0d3c5ab4fff947e28cc19a80ed148e32dc50146e38dc60c0a7fec06714ad2bbe577833515d93fee15986949ff310f42284e59856a0a4c72c464b8546389c57087350e7e1b6435f8ea90c960ba27fbc2a30a76360475e4fe18be63f827fac46d0f29318663082e89f6b0acc7494c619f6a1c1a218c481086212323bfcc610efd3e6e1668ae09d9f09ac7674dc9857a3e6a200c2a51b9107a60f4840097d311ac5f44ff3856e39fc738821498ff31c463f4ff1887622ba662c2a119893fbe1618fba9af3120c6bc848c9fdb10647f34873858e0b141618872947328e41a48a4e909738cc4254cc5998a040250fca1f029e2bfa5e5cbcb1b1d124e6b78e0f0526124a7f5cd8f0f493fa623183ce9fcf015c1974b378a0a12ca3fec43b08661ff2598c43b0ff52c560ae814f16292cb6243844e943b2874598834506a22cb2598cb3106722cda72fce5f19c531e66718c791a7d3f962fa8fe49c5f38bc1864fe58252136a77fc4b302d23bfa50eca2314360cdc50e4fe3894e0cba7f0c2b90d3535e66bc87328e5b120c396477f97de1dfc6664fdf994a0f4a613c483058e0a7c6134fdd89060b1c613427b88a2308c13d4fdb88fe1a6a7ecc2c718253f360288fcc9f93118c1e5407380e63932401c8031baa3f247e748039006201c6df87dc9faf0d445b74fd59a9606241d84fd3805a0c4243bc46910ed3c861518f209fa3134c2b74fcf90220f5c4034fb7856e39fc7388fb69f9b368468b8d389f9711a44044e6d9cda10b25facbf50616306426a821296472c8c50f815315fd3f261eb8dbf0fbd233621e88cc9f8f1324266820e9bab37544014e6388d62302462c60b0c2e231245cc433117138be0198e629c330aa47174ae189063862510cae11602053c5104e7d83c20a540f18e7c9db70adc7388e7f0421398665f84249bab0f5c40645e5894e3752048c5e5012122d615a8e6090af22d442b8e3310693b6613b82129d571b4c7194b87970e2e641a28a489acb0ad46b24e5b89a20c2a67fc02519ad07fe0ff8e5a95b71a0c0ef8cfe9413043405d46d79db63b64504815102ba1b5a504ca0902ae2b6a731c2b5005a00c47314b039d562bec581815f141d3aae7558a2302aa2862755c15702a62c9a626c32f095e100a0cdc4cd099231340cd819900523aaa7e2c48702393f0e2358ea89f8339c414c4fbf8efa09ea21cc81908721fea75ac55d07da3ad27dec45b0795393e1518e4f1d513eee1288d829f731b646c748bf887a22fa258c4b102dd23ae235846911d53ede085801108b202ea7dac6ff08a13ece219843d11e53ec621e865a9f5f0a7c15187b09cbb10cc21e88c48017002c72e4ea79c662efc75e4709858e1c246ba417580f614f40ba8e328a9b3834753854d18393a9e6c98ea7050a1aaa298c07b0a7a14c2547c2f5151d31666d58c591b213eb6267856a9f571c847d4c11f15cd315661984f318a93e9e03d8a6084530a6411481bc9f4b11fc0684bcd898e2f327d1c2d50d5517ee26b85fa9f430e3c1f483ac9f3f135c3004f9d88962d2a6bdc6671695190615f8d7a846f08dc3204d2b804a04d6695813509a61a52770c4cd1dc117562ea84649f3715842f886948c8302dc3204f9988b2317a737c2bb1cdd3e5e0ab8b069f2b05445254f7b9ef632aa7c9c11f04be2baa390c7211b321a527c8c2b31ed30b3c7b44f8f805e065a7c6c0df195d3e2e06f8e289f130a741754f8785461a327c2c3fd08c93e0e30e83fd08493e061ff80bb052a11927bfc50118693df63048bb09ef700340674f519ea20f3a0f9c24d03e53de601183849c0b0af47024f77857a17ac34b4f75857a0a627b9c4d30acd088e12682228bb317641ff81ea9e7b079c11f4367858e3cf2030c36700c1100620085da9a23344433c4f718ba617fa7b7c29d04b93db612d8cc51acd3dae1e081129ed309b417b4f67894e166a12ec2c704ba0ba27b2c5590d253d6638086bd1ae93a9e64c8e8588f6157c2f886929b9f0b6c7534d9388f61a6434b854d0abe08ea5e0c4f7096514c66c98e851b9d06e60da81d4818b06e429840c197823d62001c0c1018a000a7b1c02b1ec3133409a41ab835633b27afc15d164d3d76266819a97831b6c3bd8bc09eb7177433a4f5988e6359a7abc2c305d11d7615684730da61b64707875d0d193d560b28f3985ba3ce2690c0331a413c660e68f188eb7047c57542e585461d6c1724f538012) (ReplayFast.packedGroup 6 0x28320bacb6d069e2e420b9c0ed1405048e0918a5106722dea091c335068628fa050c33100cd007e00c81ef02490056020866509ea198c5af801f002a02845198c3716b20cec5ae817316550286198834316b232dc0914015803e199402080151466009c6eb40158cc619945af8123003e199400a8b5906be32da00ac66517de2c3400f866509ea005438f8c44802b1b140868a8316560dc45ae801514e2053c0908aea80ff062468d4015802a01b40a78aeb1a36378c0b88b63073e01fa00fc665165619943318b5f003e28cc050812381d62aea090c1891a4d0286332812316ae198c5af865d16ce007c5198c870e1a30c4050804109ea191409083830a3a015c5f78b0d02ea2d941e4814f01e22bac54f802f016204cc008818902f6367a0bacb5716be2d9c64387130ec213042b9814f15d605d40f685e70b9612cc0788a9f1bee00bc10481f91ce604cc1478e8a82eb2d745ab8d5b1ec6062c53883b116c60e742d088e6824332dc0908b588247010427a85bf0a4219945ab866316be19745b3801f1466321c3868c3101420d945ac812302722c340758bef1575048e5198c870e1a30c4091401f81421974332866316be2d5c5b3804109ea2cac00f8b5d02e70df468e401f898205cc2028bc716b2102455d8bef161a05d438c8bdb05f631cc71a839b003e2a7c5b18df715d505d65e38d7682e713040b98b5902ea0bec3868c3102722c345f7804b157632ac0738a9e82eb0e641cd839d16c6340c538417386da019a09cc4f11885048e2048abb02432fbc6228b0c814319945ab866316be010427a8331068e2d7468e8b2a8083048c26584cd0a36199427a8663014201046d98eef069e0cd458f8a0d0c5605347698a4700b20522020c6630cba131c265812100822dec05081f1099a12d45798baf1756007c0f785390a761dca020c0a1024207c426584cd0a3612d4332865d09ea04e429d8041170a2bb4803814d166a2c4464f8f4918522fbc7638a8514ea2e0c560862b007600645e3812516da1b7420484e918620c72020c12103e204e429d85390142048c26584cd0a3612d4332865d09ea198c1a38335201605cc3158ec7142e1b8c56e8cb71c020efc1de8a6714fe2acc0208af9003608640d284eb06061b9409d4173866a12d45e38aef1ac62e5a09cc1230996131c266866509ea2e0457b8335009605245ca862b178d02860908123099619943318b5f16ae0d3c51981230cc619942638b5f09962d5c19a834703e2133428d84b516ba2d645758b63077e32dc5e38e01003e14e45418abb077a18ac5388303007601b45b28bd90e1a2c3436381a50141048609c87ff0fea048409184cb099a12d4332865d0cc619145898db31dde0d3c5068a3314b6007c12c84a10dc20492090c7ff0a2e13340b8817503b2048c0f884cb098e133428d84b50cca1974331864502422d145998b2915ca0cd40a68a2516722c148028bc68243048408f853d02e6128c1278301166a0d1c5a5430196820c0459744a3964a056450d8a2706030c0c35984a0849f0c04181824f0e262d1c3b084a086032c84535814d0042018c57e424f866a0c0c389876109422cec7008a6c82eb07645734139824607c43ff84c70a2e13343328d911c263724742813902ea093c44983d90a7a2e8c69a8b4e849f09643ad4175909209647a7413990aa22244598833023e05d2091c7ff0a3622bc32e86650a36133426384cb0272093c12c8aeb0cba199428d84cd098e132c09c824f04b2048c08f81390ffe132c26384cd0a3612d4332865d0c8a2d9c5ab8b6316560c0438887130ea21d842f184a30a8a0e6c7fe8d351b922012127c4b50c8a2234350824f0bbe15da350cb6716ae2bac00f84a10d660c022efce130c0a18ac31281df11b6238c744848504c60b1c42f82e68aef22847098884827307c43ff84cb098e133428d84b50cca19743318853115e223c09c88a3049e221209cc65d0cca146c26684c709961ffc0f888af054612d4302825902722d5c5b38b6315d60b1c2ef85390a6e362c6a087010e1a1af435885770d4104e644781f109ea1974332851b099a131c26587ff115e12d412c8b2b16ae2d9c5b18aeb0bbe14e429b8d410e1a30c43588895161a04e44488405113d22567358bd9199a2a0c5ac81b3193a2d92448c14f09e228cc5e38b58911f146c31288d70c0a197433284b50a36133426384cb03e2198c3ff8853115e18ac312888f05460b1c12c8d8b16ae2d9c5b18aeb0e02177c29c85370d7a3504350870d0aee1ac2447c891112a223a429c4b511ba214c44b81ed04aa228a429c62b03be22c4744820f10a6400c29d8bab172a2bdc2048bef15a123760f684b504c6228e5ab8b6315d614e429d801f1ba1227e44f862b0c4a237244fc89f0c46228a44ac2c7090a1b9e6d48f2083e307c428b87ff04c622f20f8c1f10a36145c46841f183e2197433284cd0426146c265866316be2d5c7ff8023066a0d3c5ac86e7146507c628b88950a36145c0f888d0a00f2d5c0f78aec95df132c2668af315da2bbc1a78bc7141907c628b87ff117a198c332851709961ffc28d84cd200e09645af8335069e07c432e866516cd07c65198aeb16b207c40268cb1153d401e45e825916ad400e1428287196e1d1411e47ff8cba131c3ff8ffb103540060a68a128fff1ffc28b88169b67)))) (q (q (ReplayFast.packedGroup 6 0x272c2fd89e3009e010c4f243839a3e2412097c6850d06140c118863a8087272c33380a1006e1a14341812f0706138c2bb86390c76101420d82310a8a25bc49f895319d6010c62745778a0625ec4e580370142199c09783830a8b272c2fd8045006e32f4251c71917b61b8a1c1c9a9129233ac3868c310706140c622897487071a1434186390c761014118813912e904be33380a1006e1a1434186b1040604bc25a84a709a609d431c8231080a347c37489a9122627344ba801702721c644c38bdb03120bfc1d0892a86f700941018f7a809f028418a804f0b3a0e0c251837b138220ec1c3437b89460e0c027859d09da028401b85fb06f626cc2a28913123212ec323850f0e9a1d2c5ed8c310dca31bc480871f1205151602789b30142274c01c84ed006e12ec63d859d006e151428744dd8aee2462251c0370ff50e0e027859d09da028418a8037136613744e08997094612ec0aa850f12e61d2c6188c6f12b6193c0af83831221193e692838689bb177c4d9804f0976167427680371346193c0aa815f0a1e1d2c6188c6f123a13740318952907700944d384bb09da00dc03489c70c8e143c3a6874b17b630c43728c6f128e35344ad480b83120ed238ac6870d0606cc787457f922a15a448344dd804a0dec617404f809e02844e989cb13be26cc4c884dd13b21a1c341857f094e166c0d9897b02ae347c48e457f806e15fc68c8931074237643868c3118de259438a880b1d9225ea405c1571df91c563438685004a30f4374c91d0b67055c4bd457f8026006c099818912611516302857f0bf6151226ec5691321013e2ef804f0b3e07e626e8990809f028402784a70bbe272c01b81f90dd217ec2d988df06f63b8a374c4ed014200dc2bf849511be143c1bd874d0dd23b8a0fcc0a1009e129c2ef84ed0c0a00dc32281f9092a19cc287874d0dd32f6c35886e393c626cc37289508d6300bc6a141f98c8a0c54050804f094e177c4e586050ae6141c27680370d0e1a0410585fb1366254425d801d0a1e1d343a58bdb18620bfc637839912ca159c02a89d9074224c40fc8ee28bc7266c0af891480c700941bd80628bbf02844e9404f8d0e1a1402784b28b6718142a244dd8ad22762027c0a109a6013c4ec859f13a5013e05084d70afe134c25a84ed006e013c4e6850f0e9630c46378c9d12be043449b404f8142137426b857f006e013c47a844511a115fe4e9831b8c8e278a027c4d7096a1374050803713a614a427686830a1e1d2c618875318de327435885cd12c224e4027831b0c1e23842bf837b034624640a3857782ae25e218dc8d906360dec48c44dd89da028401b89c1134e12ec09084d309ae270c4e3859f0a521734323850f0e2a1d32090c6870d0a12ca050c0a106f2133409084dd0b6617e423083150c0a10944c285771319137626681210d0e1a144c784f5096504860508379099a15a42df85df0a3e13d42fc812108c20c5421289d7138615dc5da412181420de426685f9024215a42df8c330a3e13d42f184dd0a521b8c4d789a7136212f464185cd1af91b8e4e584cd0b7e147c26e89e30c9337bc64345f98d0a1a042fc45e3806e26b44e289d513ba005c25f8c830e322f6c6398e3513b6082c4a645df814216ce26686870d0a145425940a1806e26442b485bf01421a0440288010ff214e44ec4121923a0df467f8315099a048477445778c92101c479412189e616ca050c5cb08c611742b48121076900de0508037066215da2e5c46308ba0ebc0ca83ac80ff118c22e8de300fe0eca01bc0370662178a09dc6450d0a1a0c4d3813b0dc626c209dc6450c9e191c4c986c5135d04b64d5856912fd00de3428687006e12cc27e84dd08ba118c7bf875b10160d241a6835109760cc46338911121e241448d8917077e23fc0d289070bbe15a448a85290b021d5438a85cd123205542fd8908806f202c1a4834d06a20cc40018c67121d000e26b84d309760a4414a83bf000600dc02b8059009a240c4828911122a246447f84e5077a245c29481a5025a246c389823d0b9504b62e68221094a1ba409d4003894e0efc26b84d309760be4231828b08ba0cbc1de8849004a00bc015812d1222245448c88ff122e240408588fd076a3fb420b84df0a520e840368903123620ec449803b0b9a000c252484980ca2472405c7ff00ba244c1988c668fff133435945cb8d0a1a0c28085ca8ee7005c683475b8d0e1a1459b4317880e0c5a38fc02f1a991c4e34286830cce1b8a372c33719d51b1634286810d891b8e28084170c711b864db8647137117ee3428681040a19b42fd46dd8d0a1a04363c2051f3d1b1610285fa8aef352c2bb89ba8d671a1c3428bc08d4300ac0c4806e8ad316f42b4464b8cbe17e22f4c3a105fd178e6a589b28ad31a1c34085688bbf1a1c340859d0b3e24542b4c18b0ad1172e20b86428aef26cc19c891c8a8b268c32789e489d7111421244a38c9e19344cb44a189fa262a24ac4bb097226ba1f3c39b097e37a41f343b185661a5a1c1c04b1a510dc624a8d4886cb09bc78c435f87b614e45f4431d863a20842a0880a863b14f429d880e8607080c62d43019c4e308c7ab4259858e11ac325424f8af2304a10cc2b908ee32320fcc37b194d05d610285e88247048c0ba8a4683e307c452880f313ed07c607a80ef155507be7698153029a) (ReplayFast.packedGroup 6 0x25fa031c03709be000c2d184bb00ca010c287874d17b61dac02683d50b96012c0ca812d1249010e00183d50b961a14322806301da194c32689d713c20dec02185010a9503b6343846308ba270c4e384d30c8e3dfc4e44065809a0094032406980c2000c1ea85cb139a04b44c3406180c201a2073c74903623fa2050cd2d0b1e239a032c36b00c901a60348003006e1a1c3428913122e242c25b84fd073612cc26b89190142039c67b874d17b60bea073c91309ca1384482891b00b21d246458eec8143191c329865512362444389890880d3000c01b80611226242c483806911fa1dac38886fb0b420612034c0030ae60f542e586a11fd101860128d088007013c00187ff13a5000e001804f807e26ea001c003137e0ef44ef4003937e142403080031dda26fc00180a100c207e448e80e717b6057c0fc84b7006e0a2c14a8993002e013c6ec8069124d039e26f859f0a521d540ab815f01e625b2001c0a100c2137c0fc859f0a5212dc01b80030e9a1d2c5ed875313221b7407980ed121624640278ceb11fa039c48040f3840234b2076c6dd17b607e425b803702ae25bc4bc804f19d6248c49f80e783120c0a001c1f9096e00dc28786450d8a1a1c231845d01ce03b432989e51efe1c4c097897302ae000c09d40ed923227840ab812f12f1039e32286c50635028603084df03f2167c25b803f006e26944c0890d0142039c5ed874d02ae143c4b88645025e1b1437040e7806e013c494818902ea316c4db820319d62512050c15f132901a61cc8189000e087c62d4061807e26ec012804d00c1000e48883630005010e34386811fa100fe0508043062a1a1c2318683062e00fc27980690b3602b41e640698b6a264201fc9b3007e0e6c1ce8069139a0654495406980d20c5c4d9803f07360e7402185cb062a00dc231812d01ce2734496897703123464350815518b6135c49b899b0406128c076403f862e26cc02185cb007e03cc4c3837b139a12fc01b871512ea06843508409125503ce01f80430b960c5401b80f311960e14012872f041503ce18b803f00d21c5402185cb06f60c5423185a512ee055c48a80f3079901a602183e3062d00fe18b80430b9600fc0348195025a24ac24a8383123d0f8e18a8463079a0e0e3a3896b02ae0e0a034c03f062e010c2e5831508c6172407383e3092a01a4350892302ae03cc47e40699266247c0ab806911fd125618a84631bd50f8e18a8463125600ac0c4806f079900fe2ce83171366010c18a803708c60f8c073803f139a25d425f84098e1e013a01fc463062a010c18b80e7136600fc49d80f30dd10f8e02185cb025a26421c1c0f3120d00fe01f849e86f71a1c3408f72862f0c540218fc88417010c0d0c31508c60f320c2c39f07c504b6343868109a6062c2b740f3804a1cba076c03f1979039e3a383cc8143010c4df406983123172027c01b0bd1012e654892c808702844e9804b008610bc18a86850d06118402786450ca61934031891913c2055c39d897880c7135c2fc404f89c6012c0218037009e242c0ab896f12fe0e0c2b489ad1356338c3a58c31190614b44d88bef12ad013e02784e30142010c217831500960e1c342868100c61b1c0508043009610bc18a838709c6013c03180690a6a134c2b486b10afe03c44a040699322010c271804b00d2275c324891480d3010c21780a100960c541c384e300d2137401b846308ba1a0446a80e70a7614e442e880b1191039e686891c80d3010c1c1891d09c600dc0348c7913b501a62718d0d0b3a167c38a89de80c73bb4484856902ae178c4b68063133e34342ce859f0e2a2672031c03708c6117426b8d19076a018c493404f8142010c217831500960e1c01b846308ba09240af81550cb23bb448589050afe15a402784d71a320ed447e806387422322027c249085e0c541c380ed11a6240c5f786768097010c0508037004a012c26b820b0bf201a40998645009e039c25d80631286055449f89410ad230a40c4894b129a2484671801b17a1039e01b80a10086009402584d70bf201a402784e30c8a264c096815512de25fc61489ad19c61d2c618852d12ae2fbc18b89b080c7012c03489a301e6010a027c99919fa03b44ae404b80860284025804f00c634944ae406381da2662027c37b12923494073895c8097010c012803709c6125402589af009e14b467e8960809f00dc38c871d17b61d3c71a894f06f6267c0aa865912f226342b48c2913ae338c4ed404b8096013c0318185006e138c021852d0e322f6c1bd86e2830b010c01b84e30a5a1c743a78461062a10bc06984270ca61a141488683052a08f432184fb030a05544ce897d19c615a44cd418581da25b2031c04b004a018c67e895302aa2552031c025008600dc0c28d2512a601141bd893d0e2e1c2a027c06300860284027418599fa255a027c653076e0c542178461084a01244b18407009d018e18a8043085e1184212865301421024027c67111e5012e02583b6808700dc0278043030a177c0318997139219540af8155122225cc4c285030ad230a40d089c3138a397c49a40638bbe010c05089a302aa3b8c031897a870716dc38a4185809e02843428681030a27044e789d109ae192a0c2c9cb13c6135c021804f0d0a1a040c2864b134106160af81550706082c031891b1202061407289028087)) (q (ReplayFast.packedGroup 6 0x11ec34d492187d617f2110cb1904422b2a48fc91f145e053c574491f829a054c505491d805e3d822d0c7070dfe1c0435e82c7090611ac2d0890492370fac665488d829a2bca41cc88d018620e248ccc970d2d1bbe16686ee922f10f4612491580f635ac71944dd9b5a13745d08351149907be0f78b0d15d6053c5194911829a2c6a484cb61161a054457545698ad23abc56e815715e92416235870c920307247aa48ff8566364a11cc5c70a56172211ac239046a0a6247ec61f03ce0902479c2bf1fb5238e26484c70d252386004800501c1237e27984cd196923761558fbf0d19217642e840091b7035c71448d9863e32b245dc26b1175060e00181828cef11f433b413b869204ea00fc4c3003d234e0018ee491a316b45e6471780121c5a17dc26b05f5233e2a88e549197000c4b4422985ae08a210fc2b7043d22ee16b8e429173396c71748b18b063bfa457c18b1fa9228e0018ef2914309ac75041878006061a0ffc00303fd227e16d8f0c912f1c54355489585660b5434d489383ce176a34dc69b183d071616a81c4892b12542464891887a1512447c6811ee922262388cc4910b120c6dd46c1863e1b0242fc2b91c99217636987350e25214e77c86a690930854336820c90770a8c729868a88632f54218480b94a22b2c0718aaa8fff11ec7b247f988ee38223b9c46b1c9d0c5e23f83168b431a942d0848e8497092c575476b95be28640a78afa8eb32fdc7ef43f787ee39a23aac2a51ed91d4e18e87a90f5a14e43d8474f8e9e27f455c80ef15111d3e3a789f301d22a6a3a7c0e501c628b23a6ccbb03851d2e18f8dfa8e770b14753472589922f8238fc43309191a6e34d86aa8e3b0ffc06c84288e2f003c0068eda8e2b18c431684b28e2710cc712470f858e09946ba82ef0aed1c361518d8105d515961c782bf08fe15945e1808d1ca236e45e9470b863e109a374c2c71f11029e0b28083014e367a371c38f1e7d0a5615082950aed1b86163829d08e63db236ec3ef09391b1e15c86968d8b11dc355869b0d59064e2ca8e028307060c0c982988baf13d42eb84b28d831d9462f46b7867a0f7c61d8cbc8d530af47bb8dc917ba1a862a784b28d3713ec6108bdc81db14ac0764687888e14743384677860e02241d7463f8efa08c210dcb5f1762086c58c46398c7e2b6c31c43ab805a0eac18984d50d3501be0c8806e8ccf188c353454588d6120c2a24659821a10b232ac0270619194e68b82410285193e36180808c9b00c43af464b9f721c0a324c4731989191e001896b12ce053c48343ad800625a41d689a3000625a40338159123918ee34286831dbd102e2538638875b1a1c34284611322019c48e815d029e274c4bd8c0b09f21b044b284b3099626cc1d68ded0b7e272c2fc834f13ca10a420588ce875b26cc4ec846308ba26fc1d6834b07361fe22fdc293051208322fcc52509ea17a602085208bc722e445d45df8b721a522e5c5cf1e7916de2db85cb14ee0e6c53945cb873e0e845b745b7973629ec1ce8b788b670a7461244b7858e120c23584b68aff0ba42348e148aef0a8403f456f859e15ba293c4831b11093e166824e85a30b440e48526834306846ae456f84d234e22b4ceaf029e057458d450f8eb2143c0a68a148acf0b5435445458d6e1a32298c33d06ae28d2296ca1f15e1143e57d8151164d13961ea848e86070abc18144df8596304a105c20b08010cde51f8a47066e295226ecdaf1b590a5e15485308517000c14b828b0392066225fc2a31b3512de1518c2487c711b41f144b5886630921c1c2af0705128e58e83db201112861a28a36893f198c70b449598460ba2245ceab0e6911be1718fc488130b840e243e389160ec65eb8400870709bc17b437b8ab236421b2c2bd0ab61a521b1c2bd1ad90c6e067810a84bb0b1c12e4317857e042a181c2690e490bf62f982b904210bee0ef82db1e3d097614e8f5904b90a565df80fe84630a8c71b422d83be09a4167823c844738cc105cbd708a108061638ae083f30b6c76741a1982212220c2c1c9178905d623b849c82770d4477d412f979638ca096c2af06c903ce15780e783be09a46b740a183b6088a03fc2c705d101a615680658da61b642378e0e80c70df42df852480c308b466d405f9e4e326a027c2ab0a7611ac346404b86661c3c78540438a563d9c2b3403788ee0ec2019cd23000700dc01980030e6201fc4c14033800600cc26c8762807f0ab45de8de4806f0f54001899100fe1cc2001c00307aa013c0258d2d00b2039c02787ff130e013c025875b09ae12d45ec80430ffe00fc02d8003006e16944bf877317b61d344c68eed0462263c27086470a1d012e02787ff13a616cc01f4043809e1ffc01f800307aa172c2318043025a27340ab89771a5a01643a481b1079d010e02787ff007e261c4c4815709a61d6c4b5403f807e010c3ff804a808700fc021804b921a009402f800307aa118c6fc404380060f542e5806100d2010c48a812d120d010e0268063025e012c03180f300ca04bc34389d509fa010c25d804d00060f542e580370d06006c1ce876b17b61d34050859d0b3626241e481a30e9224dc4bb803d05f9028601b850f09ca02844bb412f80060f542e586870d0a134c09684a1096503ce3438685135626b426980ed89fa12ca031c00307aa172c03189ab025a) (q (ReplayFast.packedGroup 6 0x3884737808d08fa0aec13e80c7134a24940898be5051e0b041c98e7f065a0c9c1108f0113760c441c884b284432cc41838487103a113c5438ae11af22c6411081a50f6d048e737863b01661d2c046847d060e2cc440e812302260b046bc85731dd518ee0598e211cde023423e82bb04fa031c18389a5124a044c14882c113760e3c3a58eeb08ca2cc418885731d1e35e429a87f710523eec3f443a581661d2a183c46b103502ce4e780b31cde0434046847d0a0502ce059831f075a043423e841708222542059c0b3075a39bc4e7808d08fa0aec183802f06361db219bc7f70fea1fcc3ed86570f950c1e0868e29016639bc08683071662273c4c78111075a023423e82bb071e3ad41d7846519620f541d283ff08a21cfc35f81d7125a0a4c4e48653180a392c19b87ea860f02cc2438e6f021a273c046847d089e140a11ecd21070d02ce08689cf022202cc737808d057611142158cad084e3e0c6ac83ff06363a2c4d689ae816704344e78e6f011a11f40888279060e0ffc05988cf085a08f475a89d0847b0aec0b2823d053218ec46943079cde023423e8307019d27466ca8962860f0c1c5f149cf9cde09f40638e7a939315a40f7866f0cca10aa3abc757124d0e462a883910769271e4a68e7a876717cc5e143af875e381c1d949b7842a198410648b9824e0aec08584590e1622e44e141cb8576042c22e8317039624945dd8127136e38fa4e2c0c90576014c1928c471cce26fc2a5819e9387019c01a48b9857636e445c49b9857607fc4dc49c19d1222d24dfc0031da926ee14781291d0626e60eb8196894336c409d84a116d126de63a8ed8936703746e38c4700e918e6064863893430c5c0648dab188e07f4447408381062682068c0d11c4118e606e80d90c7126c62de83f8863711641ff831a935f2fec0118386935b145428d84b291af10ec46b423d82ca0aec14c8003032e06c413c823c9253019c526492585ba24a246acb5f157603ac51945d5836232ba19bc925066d140e1c7850307fe119438583ac8a0721d41c78e7b17f6008c0178c4b076a0fa41df85630aa20eb421585d509ea140c2b44875871e1d2c1d6846507fa0ffc5fd83b50ac6154425983291dd613ec2154123871e036408680cf17f61d2c0118c4b076a0eb41ea8bf70ac610542328eeb02460ff42b9859310ea304c23588d4934f129c30048cf8a5e233a4d2c0dd021a371c62383929347117c77349a1810e371a275c46109d60eb24cec627065233444ce499f810e008c18b499d890e189c194842b085e11146bc83f91bbd266e213842d085e17fe302820081a336ac2548dbd08fe0aec0688dab08fe1a040868d910ac217fc1fe89508023020c00849998ac217fa4cbc4451325159e0a28ccd0acd265640683db103d264e1f886a2932339ec06e86399b8e311c31c41bf890e25a2030c0610ea216140df498f801a0014067498d81c62a7a4c5ccfb0be217ac33485830b8106f62f78dc10b06144c781832118d6011c1e58317072e39fa05bc0b7037926266e48c9889b70a7c6124011810e004211aceb101ad029e15e82dd02ca1d4434080a7015a38a446d8235010e071c1d583170b2600bc4aa85f10ac2136a350c5610d4125a67d98f9c8083186c35580410ac617d44b4476188d6123c5ea8d8e89271b4c249475782be3d02378c0670dad16062c087570de1179e2f387610de51d463428c028a87150c3a886f092f325e41884985888e3c724b6c2b112d9260e0e78e9493030eb46a3497f888e1b720f2c1e519751e1e16c897f02251c5e12883668397072c0b282bb05ba38e47338ebf0b0a070c3a680c70f0e07842308a0881b709f415b81df04d6361c06d87171cfe32ec758497f81ae3c6c31cc3971e090d7e7338638854f0a9c1af4383839e0e0a4bec1df1add092e08f824a922b150448a497b9b92186a4bcc0090805186e355861b1db9124616384911b1125d616e8bea84f7099413d40b7816e25d22d0c5a117f925de151846b1fb925d602a80e092e714745ff49719c1a1aa24b7c32f001a100a245c48b1c6125b60e78f6892d70a8471b49698252391a26ac2bd1c0a0c2c72d84d50d29225e2c8889683cf079c6ee49678c4e18742594963863e0e3c1f483ca92c31c044afc6bd0d4525761f4838f0e96119433b895b87fe39ea4abc48506cd24e66e3811290a7214c13f46a3863e1a9435185730c0a24e2044c37b0a3a0fc41d58380810b0214044801092ab132426388f291bb14ec46e49539f060e04182858292a3351c216494f8c6a373c1e1842c929b0ffc06c80c7198d252e70b841b08462e42218c46b08621c8a1d5c2bf08fe0eac18b80311bfe0c4c26888f2929319b434b49478c0a385a2cbc1370449107e1c784751c5202b471589210b2e3f9c20f83ad08c925162388754861b0c3418580051fc5250e0ef8d54928311e424e493f872e0e041c480271b8d24f613285769273329477349378a72379249ac2db0d8924ce1578c40925b040c7c780ce830306040ff492b8bba1b647e149299976044a13dc43d04f5249e5b08a5502a62c6a492c92516fe0ce45c9492586a20d145b643a5874a33045fd4923855a2fa2445c24d04a2222a3c0c05317fd0dde01383770ebd017e014805e8caf11ac3c08d5c8ca30b1c151825908d60ba432886571ac21cb234dc2d50566) (ReplayFast.packedGroup 6 0x9c6a743af92120ebc0aa815b15b9104e49387571466055c58643c783f60a6211bc6a10d29067618f8f83046e145435486a108b21a5432e819c846f372433c867b0c56189c4b385f31d1607cc11b870a82d324740bd89be804b0e540b48ec106fa00840128c071dcd0eee58c888d16bd0ebe4888af4828b263455d40918526059c048414397ca36840a28143199a36da1d2c4d712cd0e4e297859a833b19d433c84c903390e1e62b8c7d0c021ddc339419d8cf2109462f83290a41065e0cb819d0d610cde3158336833b06742698196866f19d433c84c90c0212bc2e58e8111f907c60f88014864f118c77383ac863711ac234887883e70ff42ec8e8b0965076e0ed80c303e50c261ac834d146d0c0621e88c685fb17cc79b82fc85830e040138388851f19f44a842738a721e5a130c2c3058a1eda100c7dd07ae1f7a0fec42f0d4507ae15e845907fa1a5c4cc8bdc82970e3c1f683ca820b00ac62440b1888a02c2064cbed06c637241b284590bd622c42c186270a220ca4283867d085902ce128830081630fb418f851d12a6258a053c3c31a91020e40e8817049e1efa03ec7bb100e093c400404396ba2aa40778a4c802300447e240238f2a030c3e8401183fa0a3c0218683090e008c2278011002711f44ae40118086121c009828f0046385c13f80ab00fa040c08480111f0225341ca83bb01061c541d589551ea631fa043c7f107b61fb203ec04300260a3c70b86310c5a09fc05280ab057601f47db808304020982041c28f0086004c70b8635016609cc17080a7012a17847b5899516b901f60218013051e008c70b863504fe02ac16f814b082618b4341807d020a11941e3809480fb121c22782df012a064c0958309006a0dfc13b81d70a1d008e009804304fe02ac147832d010e01f4011842707fe0042011c04310a618d415d807d084e11641ff8023021501f618f8326803f1b0c00f4013808601f400980b1051e0cb4021831b0c6a008e17082df03d61abc0648023005e09cc059891f1615004e021801300fb106c70b40138086020c22c833718be18d418f833108fe0a3c19680fd02e22f9c5c882c1197e0424086894d16320b840f58a7d150e3114009806d00fa1c6219bc4870106116c737828f065a010c227831b08460c9c2c58f10864f121c1fc84a317390c6e70b804281070aec041810a851f102402142618e2a1a8447984d71c7d08062a784a911e507ae4c88ef0816707ac1d280b3113907f67088042810f385c170868308fa023473780870a060e3c60b41eb874a099412d8886810f2534043417985c2373c31a8e2101be03463a38390814f15c405340b384c2220a053cc2b04e62d9a043c27d134a3bc2021c81d0166010c3f7808701a20eac0f5842f1f960b1c2418b31014e1c0438386bd0dfe139435140a795c60b1c0bc81fd07b6029c7ec41eb885e11fc7f08f010ac2153c59886a112ce145419283870856267c67e40d18166010c3f78087058e3f2c6bc8e270e7e1afc06880a78ae62b8c16381790af208040b28e29015a0b7406c80dd038e223c05381eb095e0522100c2c71f121ed20fecf890f9d05e67c487d281a31fbc0598fcb0086021c571847f1fc23c0435082c705762674041810d0c72042a043c32d0fde02cc7e58e270e7e1afc1008043010e05e406887e51ede1f220bcc2c7074a182c174829d0fa9021e3f780b31f96389c39f86bf008625345dc81791c420b6473d80ab010e26820bcce230fc9010e40e881b0fde010c59884b680eb09ac4a14043903a010c222831b00ea1fbc163881b008611140bc82a303fa1c0c36c8fc30bba09c433a41fd84c60ba20bcc7ef058e120c0bc881a80eb206c3f7804303fa0a3c03a41fd90361fbc02181fd051f0b1c24181798c0a1b9a03ac44500ea020c15d86391f32042a03ac71d0576044c2158179066e0a3c1938011021601d473f431b81be23620fec94d088a0aec088810d08560cdc214805308c2004408580c9138a32ec62389b9053207f433a4043808602cc18d433788b210a218dc8eb1c420cb440e8483091a1cfc35f831b0fe6209411887e4863736fc3ed86510fcd010e243832d0636113c0e580b3090e0c6c227810d0086014c4a680111cf6032445c41cb8ae2072c5d7431b863e010e02180b305760c6c1c94043965a0cdc02180b307273f2c1968571103a0b045d780df0bc210ac2ff87f2866f010c15d831b8636021c0598fcb065a020c215894d19760eba196c43d10310c6e086894d084e11641c9810a808702cc021808701060c6c0818fcb065a256c216432d903a10bc3028413065a080465d8c95066d0c6e0218087138d010e0598fcb0576010c0858459021a20744cd87ee8397178440c4043821a38a4243810d039602cc7e5842f05760cb4302842d08be0ff41ff831b17f6008c017804307e2144c63f85191161010e7e58e3f0a6a010c1e583d508a21cd436c85511f0e206a2a8c7f70fe21fd43e587ed09060a9a1d2c2571115072e0598fcb085e0aec1d2810b08b204344a6842d03960ebe302832c874b031c1c9c0c91cf50e460ef8246865b2074110c2011f361ee2059c5650165048e2b18551096502ce1108123016639bc046847d074a0eb4196838f10ea2fdc1d7432d874a0eb4091847d071e3522160c2730ae22ebc5af85e111161f92110c1230166))))) (q (q (q (ReplayFast.packedGroup 6 0x9946304237858a3af20fac1f5106d081615c85f70d29080e1298d5d05de0a7c3b441fb8556169a0fac82d106a07ce21e81a1890606820f8c43b119107ae320811c8397218443288630b42211a0b4c1690f610676719879e83373c042fa84b28333315c076416984621e8a012c0251f160094480801082ab10e440141478fce1d743c7413597ca17a421340d98db2124a03ec7c30f8a369c3da4043887a209a012c011004a073c08a8ff5090e01f418180d9065a010c40e8ef7025635e457085730c0a0fc418f819907a104ae165860081b3004401281cf056209bc762407d802204540668011004a073c08a806380462a5a028cebb0a31012622f8950808700445088024805f05745734025804a0044017804302860b3c69680490efe145406f8fcd0b9501260a1826903d6050c6968ccf045e10b2021c02f002200940a182cf0086012402880df1f990146012801102860b3c28a40498ae220642f0826716cd010e0178011004a050c13481150bb100be008802502860b3c6158d2d090e0ac4136802f1c0a37247e581f100ce135425183f900fa143c250402f804a050c008826d0c560ac47b482cf1a5a121c2758075028618ac6158d2d066e00bc22283871dd6014464f8c63028e269c339402f828618ac6158d2d066e11141fc83871f7a0f2c1e8845f051d00ae2bc8d78804b010c00882b11d8a0044012804905e2018c1968e0500860ac40258b4b0056347c1bf802f060634ac272402f9c0a3f2c19682750bfe04ac06c402b865a38140258b4b063e00440318fcb056200ac1bc8c5516863ef42ff869711c60c0c27a402b856215a40958135005600bc54b8317004504ae45182050d29018e61580630d59012e24385d28093010c00882b11d8a0094021812b00220bc40258d1f0256121c227837f18e2055427283b7008e01241e887651e2e0e4a0aac01118561ab429782750252139206cc53915e1012e0088487004a010c0958c71089e03644b1874b07d2012c62a8569070a348408681f480970fa45a18963185614bc13a83050ac604a402540d98022121c0128043025631c4227815502d203641bc84cd18aa3a4464781999dce06060868cd081b300441788025008605a43988487025631c4227832d14520e141ea84510e6a1b640cc8181024e03640868324833315c418388190bc22ecc30e416980863c4a0aac2f1056230ac35586ad04ea14bc094856908561c94685819a82570cb45a5406384ea3c242974043804a004417a804305e604ac0314153804e0c4a031c51b065a0eea021c01105ea0bcc01282b1008605a4196831f02a6018c68f851b076e011c0248e910eca0664765842c80c72c645af8155029a2ea4579806318aa0edc02383d082a70c7c20981ef18aa000c0c5817b099a39cc14c85d702a60de40c4cee707a23ef422f810d12a1054e5288b1902a62d7a0b4c01105621a0c61586ab0d5a080c2978f530312146c0b4418982f604a46294169865a072c58c8b5f02522232021c52500ce104a012c011056200947628011056200940218e051b9205a42228fcb038a08dc2c4810d03121b020b4c48700ce128c1fc852d164609bc358813500560c5c0118a928087004415880251d8a010c1838011038a00940b4818987aa020a0b4c067088a1322021c011004a0ac47b480431d8a111418f82b104de0bc40f9823d0ad1010e00882b11d8a00440e28b3116960c1c33785691452352c02183d500ba01f2021c4dd0ff5009600882f305ea0ac40218067063e11147c1819d02d200944d641698cf60ebc1d284d703f63a2a021c01105e60bd415880431c0a05a40c481f1888a06720c4c48709460fe42314169831605ec1e386951c26223c00485068087004417982f5056207bc2098169000605ec266829903f6010c22281f10ce9010e00882b105e60bd40f78487082613340c4818b02d2148446f8d4b084a0ca402183f91dd63a3c32c45ff932a159c6df85ff07b61f7a249cd73092514567108f070a2918763e987231041180616687b68bff1f8c4118dbf103d176606680230bb117a65f28e608bb315c440c85e11561174e25183f9089e2e721c9c31f1d2206143b283928acf208c1ed8810832f39bc046819680972c1c59e8b4f166a012c5734325960e3c4c0ab8b4d1a660c946ab42039856159c2098ee103dd05a6209816903dd07d609381f50406369473d412b8d020ac40c5817b078e1a5414c812b024e3dc22e5c1eb08590f1e340818b02f60f1c09a459b8a5613cc2d6859a8b172aa45ba8ba1174a1b945c6456195522b240718a4c878f0f1c34a4551821a37120cdcd650206066a29ccaff02a22cfa297c2d5112d147e16787508a3707bc10b83ae820b07240b282b1020913d66de851e81b3044c06c8939072e26ca215c4c71eb90c9619284f50855146665583b7042514567108eb71271144e3a5844e833306141e883cd0eca10b44a786370725061618f873c820b061408281988a1f13e429045079f1a354a021c1ef008622bc25142378c3a08da281c4230cf513965838b4d02a22b9a264c31f04de0ac47b482d3099207ce33281f289930e041c480271d8108de3138661046d108e1c0842307110e9633c83a50cf5118e2318af083f7174c0fd860088c7118c516814f1611118e0ac9000884b189c2f441f38a3614540f98c5e8847) (ReplayFast.packedGroup 6 0x1cd436981150111021e0528439002202940228469010e0f5c0128fcf0f4e120c24687350da638cc08a8792810f02940438d91090e113c5ce89b11695021e0528487089e004402280a5010e0094003868108d2121c5ce8a7d00e60b4c7cd82cd1af218142b9816f1c42044c5438759034a116409a8b1882df0efc2a84087802204540528487004a021c003844f14f904e64188e3310a10296052810f07e20de2087c011008a0454012881d021e0f6c40b410f890611a424787350da6043c1278088821f11a424787350da60322052c0a5008a00441968025022a0fc418f868108d22074241848d0e6a1b4c04482cd1f3635e43028573031102962348011004a0294241810f07b6265421e848d0e6a1b4c08a80c8821f11a40528483091e1cd436980250022045404480250022045423480a50906123c39a86d3049e03263cb8e330f5902960228025002204540398007004a074c5374089833a1e2a021c79d0f66010c11140879bb61e2a039c79d00f61eca025c79d0f660a5c4114045802207140228a110872012a022c011112a11fc61581c50d5e28440128007010e01141ea83db030a1f8c3cb87ad0f82043416480fb1c66058c03d82a914ca0bb4534892f043a0a0a022c02506620b543558c1f00e60f047b5841b0089021e21e887d107e21a414b88f4808b10144a58b1914fa2a1c022813900da1c6c364809c80e70c7c1528331112a11fc60f8405162e06145c6813901560294062871917b601cc0668023155101ce16a82b30d022b641028fc1098e13447bc858a802301cc04481f103f601cc0c080891f9e120c043827b002205ba044c0890302043c0fd83d5010e01cc0e08011039615b40ea831d169d022604380730302043c0fd80891f9e08dc6ea8259101d02260fd8073010e043c0c0827b00220f5418f80c901be23ac4768089133615cc4d140c980e6021c08782bb030209ec0fd83d501920ba40fe846b063623bc47888a70406218a0fec7070dfe1c0435e88ed090607f471342bb853e0a8c4314237887623320c0c011021e38442b681d50ea62d3a087c23703f60f540878fc51b56372c2f585f10c4e0ca42c38d7103020f2a0cbc2bb032d01ce1cc8072833331f40cc42a58a5e307a0edc2a503b5082610489be859f0b3c49943a5804a204a0f3c61f03cd0e8e1b08cee8727011c654438783923cea0a0ccbb0281094e16e874c846f07ec11b84a2837b0264377410f80e620340438073021e384413d843d00222044241816f8f523f2c26d410f83f6128c11b8fc5057e11fc0de8025063e1a046d58d911b7a12a42a98dc31f4a35a42e88397085a05bc0878918846f0c7c0fd83d5090e009408e8dab1b22334c7d640c984ca09444524073846e01cc0fd83d7010e0e1c0648025100a1eec12987a68193384423483d707aa03241108fcf058e120c3d38b310f9a0a7c12d8494870f08dc25181fa846f01cc0fd8237010d0de6222831f0a3a0e04160831309a2108c50286930e5e061211bc44507aa070420483db07aa00943e087ad0536159c11b848312c101ce043837900e63844234802505363ebc1c38483122e20943e182530f5d0e1e14d8387105101ce1bc846903f60f5c0438e1100e600944038dd50f4e10e414d848304ca0a7c24a407386f2384423481fb010e0f54012829b00e61f0c41387af09060a7c11b8c2507261c0214dc2c5058e1f1a039c43d004a0c7c340846903f6021c1ea83a309060bbc6df89170ae60a6c14f829d1d222edc3d180730f410e8e708881c837b07ec1ea81bc86f307ec1ed808706f2009441087c104a61eb21bcc46903f60f6c04383a3004a159c40f87ad058e120c1bc43a383f60f6c04380250f821eb439d86410f2d0e4e217895e86f30a7c48b427b858a0b1c43d408985de23a2043c7ed03f6021c1eb87ea810f02240fd83d50382021a044c08904f600943fb88b30fea1e943f982ab0a8222420e0c445063e147450281c106c70b043974065855a019439a41bd9b22151c2a9847f06c636ac1d581bc84433c047098f330aa6370c22d85831d3902263f6808703f6121c1eb82210fd60c7c22280890239070618f84450a3a0f3449f81c0844307ec1ea827b07ae11a43dc87f30fee1fac166843d1b7e0c7c17782210fb615cc30280df1cd90bbe21e8d7884f73844043c08703f509d62ef867284a70b1412941fb85de009413d87c503f608f63cf87bd04ea1f1a0fdcc2b04f600940fd8261081208f213dc1fb04f60de41c9897711d90e4e0fd827b06f225dc1628025070f094c3d9437984f607ec162802505de38443a9890484f707ec01282ef04f620a44758faf1fb909ee0fd82ef081209ec4124337842a14d472043258ec2363c2a08455074507ee17781fb062f1fdc24188b3062e1d844604317804a21520fdc02505de025470887ed0fea1e942b981fb0fe10bbe18b87ef064a009417782c709060cdc03a8877091e1cfc35f8f89184e211219bc0250f6e1e7c3de8251053e15fa177c2ef062e1f1a192c31705de1fbc0128325058e08f63cf87c3053e08f2192c27b11010c5e01287ef062e120c7e5848f0e7e1afc11b87aa862f0bbc40e42f180f61e92147c46d08a21ccc39a86bd0da6215c14788b71b7e2262147ce33051e357442d42ef8c823f12147c84b105909d6241876084a71504482423d887a)) (q (ReplayFast.packedGroup 6 0x1b6403e808303961e22041c6d300d238cc3d8407d825a11a42418433091a1ccc35e8d5f00ca11a424687350da604d409c81c10f1203cc3d84065825a10cc23480d900ca020c1ed87970e261ccc39a86bd0da6357c6b387e30fa604bc03e4083825a03640418064814b077c052408388d2020c0b281c91e720724241843308d2122439986bd025e3e440a383e301ce1e620a3c7d501cf039c34f407d8d020ac43e087d31dae3e6c1348e4d103e181467685f317e619cc02a8c0480cb0364096807d07b62084032879680fb04b4241843308d2122439986bd1abe1cd406c82b100fa05540e4814682ab11a43f1824f0f6d01f609680d900f9039e2b9897480fb120c219846909121cd4158807d039204bc0d087970f360a9c3c6407d890610cc23484890e661af439a812b07c601f413680e71042093c3e240e78db224dc4be87d280fb1b640aa80e700f904ae3cb824f0f150366096843308d2004424381cf01b20f540ce855b034a17142b98d7917da04aa0cec0d9025a10cc2418469091a1ccc39a86bd1abe2fb40ce896d0fce01a43c7419d82aa01a40ce40d9825a10cc008848701b206940e782b11d8a0d94241843308d2122439986bd1abe07c43368b4a83e310cc243863d08962ec430488aa834b073c4b68303020b112c06680231555036609682d301b22fb4241843308d2122439986bd1abe10cc24187b70f1e3b5c1f187e507061f2206cc2b101b2059428f81050aae152c2c2813f05a104160b281cf05620a2c08282291d8906861f1875d0fad03664b68483025a10cc23484890e6a1ccc35e81cf0db20ac403e826902aa03640cec78b1dae1e620aac7c51dae209203ec433090601f476b879907c61f52096c011102502ce46286091139029617e8bf280ff19e4120823f0a223a02032c0650e250046008880880c7388406f8f9104da1752024c53d014900460088be70091012e49b87ac80930044012804b00c60f541ed80490ace128c3d680ad1f16120c14f8e910fc615cc38b404980c600440248cf11f9d0126025801100c6012414f84691f1605547598201166202ca031c063009600942348011025a069440e8483091e1cfc35f86e903420a7c0ce807f04a21f9475287c8834307c475287a082d30a7c14e87a0825b00947c5812d0f6620a43f485411fdd04b67d784690906123c39a873f0db21afc0b4807f1b1e09443f3406388de012e012801100c6012c1ea83db0ace128c3f88483015a3e2c08a8e910fc603242b982cb0f09012e0fd804b00c611a4008812d103a11a424181f4825b1a0401284870f4a1ecc1598483091e1cd436981c1025a07c43d185f309be1a5c2b9845b015a3d42096ce2101be0b3c0db822c8097012c08a83168097018c0128753025a06842418073009620a20d0c7611042122c3cd412d8f121ec43d984831245018e00881a107ae05540fe81cd025a0454066806283fb3acc3f5415588d200447c58cf102a901260128cf1009106860d081fb822a1fba0f9c0ad06520f4a0d0c0250022121c00381a103e607f4241807303f604720fec46903eb123c39a86d31c661e520f9c02510d6009423484870906123c39a86d3023a11a409681c08343009400381a5002211a40d081f503e601cc0fd41f388d2120c24787350da638cc0f941fb839a29ba0f9c79903e61e3a0fac86b08d207c63d181f30f5d074e71981cb9b1e1e6a0e0c7891ace1e820d2cf8b002106860fa828f087a0c044428856833b120c1638916814b0a7c7538281014906267f587f482ef0b5c620416f84be180a097c269070d0296719807b02ed01261eb87a680230044404404581be15ba021c57905dd0046008804500860f6c0528049104204bc08a879680930294022801100921f1409781150f1501260528045002201245088829025e043e08a879c8093029402183d707aa011423482cd021e201402481c11049012618f82cd087a0bbc7cd8dbf0ae6181402487e6821f120c1558d8f0a821dc42a286bd085e264c59840a580860f6c1eb83d508d20044012879f0f4e1eb450887b3014a07043d740a5859a0c7c012843d05de3e6c6df85730c0a1e8c024c3271d223b9c7de80df0091012e23483248087012c0218025008a00443e2810f038a0292025c043004a1e7a021c043008a012c0084143887a21a2025c143004a05bc0e28115009505be012816f014a208414b81150f3502966c787790dfe04547fc80a482df00943d54143804a11a4241824f091e1cd436c88211b1e1eb2021c025008a00440218a11021f08f43e240438022010c0e2810f103a11a424182cd091e1ccc35e89971661043e0088043008a045401281c508a21cd436c810f09061eac09cc4510e6a1b4c0a141358f461ca43f34043865a00445088045022a114439a86d3004a11a402184831f36181405281a1026a037c2b78139028738cc394879a82731e2410587a0826b1e8c3f3812f0f1d043e4148d8f0f6502963d78825025e1e62043c4ff1d0101160528b31014a01141eb87fa808b004408a813500220114052810f010e009422887350da60acc003816f00e629e409c85bd1c26060209cc02500e63da409c8143026e29a20b7c0a50022043c043813508d23e6c302816f0301061617a81ee8303033403387fb004601744fb416f856617cc110826f04e904d6008802508a2) (q (ReplayFast.packedGroup 6 0x3ec33f8483059a0cb46bc8f9b1b7e12342bd86070e661cd437c86d3020203fc03c80bf0d6a07741c683fb08ad01d640e8819004a02241cc8075016204ac3d8884d055a0b34241859d08da2cc46bc8f9b091a15142bd857d0c221cd40d3c6d90d1612f42a1412b80ea1f8424180b102c60aa4166867f08da03ec5988d791f3612342b987331b6a1bb437c8099034d01f63df807d0fa102160ea8b4a80fb021403e846f0aca012a044c2b91d250216044807d009611bc171848706f60754042896880fb0224237812b00fa0b141d2848103f20094171848711f638440eb8968825701f4162812b102612040f581f988d60a8c25a41eb890e0b8c47d81699c2207544b4407d82d20e94012804b090e1a74737827d018e112c7d98e7b096e1e1c31e8f7d00f905a6243812b05c607444b4407d80fa22b2095c2e301cf0044042c94d04fa00442438e7b0e96113c21c8b4b03aa0fb46da85b10109024640e8d5f0fc10226025808908f6024479987b481230224073804b03fa381416282e3090e05a417587010d7a149c0f587d88113039c40d846b03f21ed4044879f074a04ac04187b70e6a24ac048408988d63fdc02782610ef201d404441f988d616841628bfd1fee1c1c37f808310260e9420487b281cf039c0fc882103fa1f4a0fcc1f9103507f60fa804a83f3012c171848703f103b61f68e7b010a36d42fe855501d907e61bd811c83eb11ec79940e783ea395c0fc87c70f6a01d4073881283f307d41628e5708d619145fe8773120a1c0438386bd0dfe020c0fc881300ea1f620fac1f5115207d409588130812094432281fd040221fa0fec2310e021af4235825110760b0c6c181f9104507d6708887303ea21c43228bfd0ee6241438086bd03f21fa20face1103e904ae24082c3054611ac128812a83eb07f40fa420189060b0c151846b1b063d5c41d8367097a1c0429486bd0e5a173430a858083eb0b0c151846b0c8a09441188d8310761c0425e86bd0f8e120c1b3872d09ce14a40fa41fd858611ac32282510462360c41d87010d7a07e440e408588fa0e3c73d8df3079a0cac04241f9897a120c352872d0afa15ec0fac5cd0bcd07c60b88b4f1b323ea20e5cb4d1f2e28a20cec1a5033907061438cf4834b06941848126834b0d1c1a98355147506865258b87068229020ceca3914910626018830e82f7038c553417789f612ca0b3cb07199a2d420aacec30d81027e04f86cb0949051e6e482bd1c1a25ec4b8828d028e307411d8694828f11642a786a10d1e26242ed413d85721b1209cc781079d04d62f78dc2825f077c10a412987721072093cb7117320d3c525410584f205dc13b40f996ae29c41ce8b5c81a3077c06882b5020901f621984830596185c03e845315c1012e025880881e72f24027407d9abe035403e40a19d460282073c433096d036633f82cd1f361bf4307861301e50326135897c81430ae42f98e1304d6077c7944091856a0b6413581df1b0e3d2c1078e8b1d12082471e80e681131bfc0418812810f189417d81f9010e1a9a041c4810e3d012e02584690022204c032c43309020364246404b81220194008804b102610cc041864108d2204c24080a0810711a42408433091a1cd43698088809702440328469025a1204219848d0e6a1b4c025864101061e52025c11500ca04b42198481142211a424687350db21b4c06483db02721e2402587b08143123439a86d90311024604880a10fde045403282df00220194409843305aa0ad424380f9183e385c27d8ad912f63fec1af844b02fe2d2a07cc01100ca284423488130866120424687370d721b3c39a86d90e661bdc09480d51c2e181412a822501f2049c0ab826f002a2d82094c78f0fce24dc3f14127826e055c7d887c28143024403284690022049c40984810866123439986f70fb61f2c05082c905be1ee2050c0d5128e0282093c06517ce045400880650122204c21982b1090e049c70b80cd00462aac225865f1312153c34a412788d210cc240848d0e6a1b6436987330dee284409384011f461e2c3c7860501aa09342cb41278fae1f4c49b878c812302443f741058db21b4c31940d18d060ad4726816705b6077c7458129024e18bc06b86a701a209fa048c11500ca041409680911e12227a048c065056a09a44c184690866120424687350db2077c16d86830022121c72b8e4d01220c0c0bf817b041e08342ee844b1bfe16dc1ea812f1ade09cc344412f90422094133812e820b07ec0328011102610cc2438e57020904be39b86b90e721aec28685a91d323ec2095c43309290196032881c81e71ad437940e79e362fca032c06508d2004440984331c4e036639f80a58d7e3912032c0650fdd02263d28e330f21019640e811500c901f630b840e80cb01f41598065025a10cc2418469091a1ccc39a86bd0da6357c07383db019203643c780a5011207347148f19045e04f2073c12d00ca11a42418433091a1ccc35e8d5f0e6a1b4c15980d90f121e3c07980c9025614f4714812f0f3209b407381df05f904be39c86bb0b5503ce23484830866123439986bd1abe1e3c3c487350da60acc0528089039a0c0c7d5878c814b0acc2418433091a1ccc35e8d5f0f1e3b5c7cd87990c0a09b405280e78f121e343908f9281b31b4c041ce330f5501f6032812d0866120c234848d0e6a) (ReplayFast.packedGroup 6 0xf43378b4a807b007c01781ed0026010413e82dd007a1cbc01281cb036e07fa020c165032d00f600f802f007a07b40098eb100f2204c13e800b086601147f9802519fa01346bd8040808b002c00f81ed002600bc03c803d04fa11f42438d1b0266367403a86711f42112201ec1ed002601e4409800b0cda0112017c00b003e09bc7e24025969a00bc514401f83da004c16e8051056e045413e801f02ca02347378e670412031c71f81410245007e028827d022a07b40098079056e002c16e81d9004a007c01e867300aa3ce201ec0751cea0a4c0f18e9f0385007e0f68013004a04540ec800b05ba17d42f6801f0cba19a471481a31e6a02140b68d15043e26b427c87fd0079009615b80a3015239fc012401f83da004c00585f50266007c714402b808600aa00fc11503b20adc756801e80a307b4009848700a20e1c08e405585260a2402a405183da004c05681ed0026014471440559f8e39d2028c487023a0abc0f6801305ba0204028807d05263d12028c1ed00260b740288055090e047415782f7035a06cc7338593099a0612040c05503da004c005808105ba3d142f685f51a2a13dc7754081801617b42fa81ed0b26004a02ac1ed002602b40f680131c52121c08e82af001607b400982dd00aa19ec339841b17de23847a6829303c63a7c0e34055810201545ec814909fe3baa040c00b0bda17d40f6801305ba020404b81330bf6164c0e340818bda17d416e88e1071e164c7a281f31a2901f67a58f4c803f238467e80e100aa2c0a005c04b001607b47468012801707b400980ad009607b40098be703da004c03e80890016045420282b701fa0e6416e848703b205c40b28e05011a39bc2258fb30412272c5438a7d15e6067c66e810500da00642b18c6916be020400f8bae801707b4009800b1c51021e0ef82af035e08b2005c08900fa10140f68013090e112c7d9800b13962eec243811d19660b3c0d686e30355002e03e84051f66121c225808903da004c31e800b11c2068c08e82af03920bd4047808700aa00f2044c07d080a06fa043ce711e99021614980b680fb204c0f6801300fa3a34008407d825a204c0f68013015a01f40f6801305ba044c06e80850112021c17a8b4a81131d2c21c408796be021c5d4874b0a49021e0af815b14a20edc5794085890e144a041c363071100f65438a7d17622c6410d806d007a13bc04d407d83da004c24388130022047403cc2dd129a09f465d8eb1127101d625584a70c8501c669e84b280d70fb468040138f7e004c3e8404588662d2a021c14501de03a45454041956e2cf42068b508057280c51980e513ed00967388f2e802700940158013022a3fd41d28e1100961a6c02080830e6a010c3ca80d11035010e1d28ff501061ccc37b88190fc2035412b860d0b2d0106170826f182a3e8c02086210c3617e40918e891d0e3f940f08c3e804b00ac0098e111c2e1814012826919661f8409b8166804b00ac0098e11055e3c92009c02b0026010c0128487023a012c1708683071e11f473786ab08ca031c6744043890e04740b482e10d0600444a6827d071e11f4778846508421aaa009c02b00fa121c08e82e10d06121c0098025010e1abc02582b704fa0e3c23e808d1cde119406385e31cfa39ec2018ef1053212ac7958ecd0bfa37ec3b18449076a060c0bf8a208027012c00986411c22010c23e838f056e1a0c17d826b15b630246618e791a1e3c8c74d4043871e1a0c23e8465056e0b8473e8299008609fc0628094808702e400584b10805004e70881d50c8a0b84341869d080a00440bc8667129a004c311827d071e11f435785910b2a39ec7f88ef1082a066c49c8a8116022d245a3806b007a13bc2e68619013a1b2c3b3402b808a01f4038810f005601c4025847b1e663ed416680750f323fd4021879680eb0454038c04b005607d43c88487009622fc044844b06f61594042402b80f2012c0578fc504fa02c401580ab102610cc166804b1cc635e42b9847d04fa0adc1c783ed016636d40a58e7d001a031c4b9810b0222043405d8461053201c42e0402b80f202bc0158813004a1fd43f880750f4900ae16684330fea1fc4235802a8163022405840b39cf636d2058c0b1102639740258e63059a3e6c6bc8605016615cc16c81df1b6a04340a58d2d048d02c616687f50fe21fcc2358042815f01e446140ab9e0225340764089804a039a03cc1150f2901d60798526808b012c03e804500f2207423682cd00ea022423d80ab1af23e6c2bc80af0c121eac1d988f4815f0e944364089859a120c2368813086635e47cd848d0af2182430b8735117a0abc47b88f5019222a203ac2cd08da01d423d808901573ccc7d94079903a00943d582cd08da01e4044cd790af2205a03cc16309062cc440b874b0af206f2022c08900fa011403c881d059a16741cc846d102602ac15684331c4a35e47cd85450e6a15ec2be860f034d02ae40982cd07da11b42198d791f36181430486170ae636d40a580ab015e23e44b985c3039e1fd2057c85910de213c137810d17e501e640e808900eb204c40d8433059a19fc0b182a908da03ec7128d791f36151439987350e7e15ec30b853f0df21b4c06c80af01fd011603e802500ea191403c814310d611b47cd8dbf0c0a2134022885480f301d41cc881d02c60aa4322840508da)))) (q (q (ReplayFast.packedGroup 6 0x18e31f84be808b116424e4037802611dc031804500e200da022c04500260864138806280e319b4704406381ae01c40098d7f043201d422380670232045c03f8063018a033401180da80c7004c08b8d7f00e2001c03a807f088e086406680a1018e11dc08c80bb0a2219a433185bb1b861a5c0f4828904a6018a050c98b002501c605d855900e2170203fc013088e02ec1858e5b0dd633ea03ac7f900250116009847700fe154c2a38e3d0ab6156405080bb022e0b640668007008a14742dc85111bea303424e8dc3018e19a433781e91e7a23f434b8e810512094a022c07f0ab2004c08b80a1019a04642ad80bb1b3201140e885c707ee0ea40338075107228746968a0680eb001c54a8a5f152203644f54063819a008c070404581ba004c03f85590ab6045c00380a1019a154c2a38e3d0176018c2e383f70752031c022849b0ce10116031807f0aa6151c71e80bb0d0217ac3488dc3008a05ac03a406380fe02842ad8d990026156408b8007019a0b6423b85530a8e38f405d85bd093a111c4a480671cb600d47a1828905b2070403181c681c3074454b40dd802601fc08b80a10aa6151c71e8679088e060202ec05d0ff5036e0038a6113da2a7454c80d986a23782062c263018901fe03f8bdd019311dc009407f817601fc2e08d9105660fcc08e40c584be1f2a03fc0c51b2216fc03f811d08ee33ec334849c80ff145c28880c90966031405d8da31ff60734179826d08b619a432e807f052614ca064c5eb03ce116434940c59b223e44062811c80e3144428b80bb0ffe3a4c2f5828900e1031605d83f30b8902ee00984771c1202ec2d6866919f502ee2238d7f043211dc06287ff1b5633ec34b80cd0b620a1406480bb107237840038a5e81930f2427e8fed022502ee22380c50ffe33ec72d80bb0191035e1f98012817702ec062c5eb0be2160a05dc5af016f36447fd8cfb023902ce16380c4801702cc05b800b0176290a068c4ab0815033e23a876c8037006c1ce834b1a0903260338096818f36644e140c5853e192c17440c38a960742060c2b51c9e1c342ee8336817f2b3c52a80e3155d02ee05b833d149d02e65788b151f2a284a05bc0b300160d4c19d8a4480170d5c1aa800a816706845c3835906862e22058c2b5025d02be10a81df04ed025e04b84a1027614c2055c32b06461132054c41706ba379a051c26304ce095444e409d9a92313204dc20d109209da04bc4a1012e0d2c1998a44812f28ec19f8b6a802b11cc163857705ca1c0c2ee86d9002a19ea04ac2c705cd02461ff80ce811b11dc363408984ca1c22043cd490805021623a8d0081030d2c040400380061ada040c00307cd01f600183e080f3000c1f2407380060f7a032c98702ba241a031c0a301ad0186163864880ab131c66f4015802a3d6c754405184c609543ed404f878a3522025c19d00a2012c093834b16ed012e1ab8fd68027000c40a40118c3e224a001c0030fa201f403280110102012c40d846d0906004c21983a5009e100437086d30db61cd43bd848f1bca0f5429a8b310a3a1fbc0e685c8809f100436d877b1bca1eac29d88168097019402584331026004c0278c0f11ad004603c80810566019402a8433074a018c03980cd010a004423d86970bba100406186d50dea076c030884c810b10cc1d280c300c2219a031c013056610bc7c8826d03921c8402588ff095e12b4314813f0cf206144d6806680ab004c03c82b301020194039843300963a1434c8085074a04c429a8063105601544174085886620f2040c32d00cb0194241807d08da0ec4246407d80e61e5203ccfc500e701cc00187d080eb0b7406b813f0eea07941234073809601cc746801280e707ec14e825b009611f4009806509060d9c2b98073071e38a40568963079e3bac1d68bf680e701940fd86e90e0e1bfc38086bd0096004c4098e1b00e6013c048407387aa205c1ee87fb071e38a405686770469015612582f503e1004e3df804b00ca0b342418013071e01541f68075022a3fd403988130f2a100436886d30d7a1cd4352848d0ae63b9c598407380ea0454039801280eb3f1402a804b00ca0b34241801306f601e44098075065a3acc5984079809601541bd8065059a120c009843300eb1fbc18385b280ab01940098055022a1e5420086d10d7a149c40b405580ca120c009881700aa1fba032c81d009f013c00985990095013e03a8e1100f20194027825b08d61eac46e881680cb01e402783a508d6019203cc6411035013e02787ee80eb3f14027cbe7009e1a6c025404f8026013c0e28115102601ce42e8794809f206c508801300ea0e9408a80730f2a100406086db0f5e1dec027407590ba10c408a879880e71e5c060881e80c30acc0f681710e42047c12f8a8f1519015614e849080a310bc0d2404585ae0182020c07b0f4500f668981990ec900be039881080331e743c6879104ba1e62001c04b03da004c746800280170cfc5c7400383da004c5f381ed0026002c00c802f05ba121c001402f83be0b7415b80db191222ea001c26b03be228408e82af05ee322445d807d041e000c043401f8cd2084a00cc399001607b400982dd003e09bc01780fd04fa00f40ec817102ca023473780c7040e07dc65d88cb127624c44f1806d0032130c3278124807b07b4009802f00f2204c005801f0866) (q (ReplayFast.packedGroup 6 0x3160cb818501d2243a04dc1d3004e068c632805680a3009c0e981d9018a05045e381c700a2068c4ac812d120501460a081a303a6076401387450cc6090c5e380c5023210bc04d874f025a01440b1409b83b205040e9802703462ffc00684f70f022f1c3318669018a026c63b898f01c6100c23283950966145c04b8ac881c739dc689805501c620241cd83a114c505060d180c503a604a6564812b159d031600f8ac0813703b46d580cc804f074c03381a30282007e0e9816b0346007c32a8c0d17ea3064103809a803f068c0b581d3003e05e40138128803f04640e98c851a96007c1bb8209018a01744f6416b83b2074c186816b000a36141d6820c82d707640e9830d03860cbc3b784af094e07ac4bc898082871d3c4f7812b13e902fe05f8ac28283074c0b5410d9e96050a04dc19901362a8c0888aa4813706640e480fd1541015e02b8cd502f210640a0809b0619015e60d80710832050402b809b821a07aa02bc071083205043a280571fce07040c28097089a00dc2e385c1023217940bf818b031e1b5c115829905b22fe404d8270838301744944185830a244c095890a830b03f409689a8817702ec0c2813301fa2af20d2c26704c61fca0bcc1c1034a05e40888a5483832e845c6811f149905e608781a4823b038c52b81a3172a04745d540e394ae038c0bc813703462eaa0c0c39d101105e652b80e3025a2e8a078c1c3039e3402071c179030203c407181cf03c2004c01681f10ebe07020f8c1cf00260e3c0e18d490419038e0bc80e301e327344d584cb0d65038e0c0817901c62e0418683b903e230646068ba701e22ab2071cb81061a06040bc8329041e3fb460c8c0d155a038c566420f981a07060e08b9e830305e451e8a5309960c2c2658fd303c105e652b80fd0302084c0bc820f061905e607e80ff062a10440bc81a3137a033a0bccc190616129c0d18178842703fc5d542118822033a107c1a3137a08360f080cf005a0c4425584a712dd060607e85090302068c5b9420b804e35420ccc19913e5082664286691a96084c103c1170045072608f810f13e506965c980fd148d04d613c839104ed00fe163803e821305240094105826a06945d4813316f504060828b7b0212294205fcac102022b2202dc05b0ac203f405f40bb93fa27ec0958a0080a7014c05d412999ae07e2042c1c90251004e0428012840b2f7c009420399f2004a027c04f0025036e06d8012808b011400940cf819e004a100c985002507fe49a801283fb107c00941fb9236004a0fcc921002507de704801283eb1a1c00941f38dba004a0bac175002507c61b8801283d738ac00941e79c3a004a0f2c3f50025078e70f801283c3382c00941dd9b1a004a0edcc5100250766221801283ab110400941d3888e004a0e7c3eb0025073624e80128393126400941c7892e004a0e2c4790025070e23a80128383049c5d341bf89d204ea0dec01319ae00841d18bf082d3004c0b484750b5a01ac69b8e0a836b004c1f585fd036a246a0dbc013088e0eb20b9c3ef002503d676888d501ea05ca0d9c80b03663bd450141b381e203ac54541af9282004a04bc09710110516009849b0cc6111c0a241ad92fe004a0d5cbf10025046e08d80128297052c388414d95ce1dac0a68159141d05261c780748277052409d41a78f56074c4044097812e205a0d2c0ff026e2dfa09ac13514a105ae0c1816a8347126c009413f847204fa077c2e101dd0106020878e80f7203c3cd807b0f61068662c856c833f0e7c473416b82d62dd20ceca5b026e2e12082c105023a04dc5b64105948e041451f410982122e420bdc3bd175905e60bd8178833700fc1d08888815f02bc13c4189831228cc5ae811101fa2d646488b60833327d408789f0832f06640cb812d025628c20cccb53145a04cc5ad4197945603f45aa418994662d5c0968b5c830b2b140968abe803f19bc00f4183830604040888a3e8307291c0968b6c830306045bc80ff16f906060998137174d05e65cd8b8b1fda2b1a0bbcba901fa2e720b8c4591b9905b60b68b7b173a04b4528416d82da2dd40938a3e82db037409b8a4c82d729340848b8c82d3111c1fa416786d60da436b416589a2054a0b1c9f90cde27fa09aca55026228fa08aca5114aa0454523408d826a02320a5c6fb00f901e603c813a822f045c0094079987601e2039c6df179e01ca0a4cc3b00f9046608c80128287050c108413f8cf619e409f85c6828b0cbc0384143819639da0a0c4fd1fcd04fe2e7817680fb0cc403e4079866201e209ec33105fd04ee198831880e70cc40394137869e1fea099c3510ff504c61a687fa825f10fc3fd412d86961fea095c3490ff5049e1aa87fa824b10d43fd411f868a1fea08ec3430ff504561a087fa82230cfc3fd410f867a1fea085c33b0ff5042619c87fa820b0cd43fd410186661fea07fc3590ff503f61ab87fa81f70d4c3fd40f38a161fea000c33d0001020600b808080ab16b402a408d811a004a077c13d002503b610c801281cf048445a40e18996062206ec3470ff5036e1f7873d0db903660838006818f0424003404f892e013a05dc04f065d012e025838b0ff5028621b88e4812f0f643fd407f807a164c689400389a230e2000c07300061c9c0008dfc80eb15542a481211f09002e1c4800b0ff501c61c280970ff5) (ReplayFast.packedGroup 6 0xcc0218ab70976006c532896501022b440c88007020e33240ab8ab480a3280c01b83d5158601c40258ab700a20f442da881680a3012c01c8c9f156a13c403c404b8b3a2adc04b804b15a2016401b80511581016602c8ac119e6132c189805f806206ca02cc59d156e012c568805187362022025c09707aa012c0e6845b019201542b68ce70796062c64f836d15662ad40a78a028097131c04b83d5001a0da41bf872b19a6280c55a856b0316053c5594037806e0d741ba837306de0e645018ac300722b3c271804a806f0dd45018373006e2b3a025c13b159100de398815d156500ce01489650206014402f402f83462b2a016c15d02be055c5598abb156a2adc02c8186804b019c5658a03026e03fc5608acf003b19340d9400f801a1132004c01d0279000e0f1800d0012073c00781fb004a00b46858033000613446a586d70172026c06780410b06164c3a1802e805b078c0068025089a003c0fc8009039e0e3c0e18cd901e200b41c98d371a9602e404d8f311cf5009600781f903c600240e781c3004a00dc66c80f107260dcc0e5403783c6003c01281fb001a0024685803306ea072a019c1f9039e070c625839300e1009600781fb039e070c0da80250066023426c8de31a323362019c1b5006604640eb403383f607e400481c30b6216d46f983930dad00960f1800d03860bd413b827903a2075c0ef855d0b0e37cc03582d902fa0c1434280e6801f078c0068009039e0e3c0e180ab001e00940788c4b011a0644019816719663a3465c403383860e3c0e7800903c60034055800f004a03c46258191011a113469d86f1065201d46594025801a32441ae80a9089a015c6a58d490de20a4417a8134801f078c00680ab00120e3c0e1800f004a33841ae8647011500960f1800d015600240e781c31896023478a400f83c600247a98647019e00dc1b481ca8013073c0e181cd016601640048ce10a0a02740618033016a34b41c781c306ba01946a48082801302cc0e181cf00b2027428280c31896003c1c780090eb635243a2836b006602d4012400f9952012a004c0f10ac6133c25581cf0386312c059809d00b200cc0068087001e0024047811b1fe609e2043c1cf0386312c0598505013a030c01980b500b20e3c6548065010e033a032c06515cd030e0f18d311ba6131c078409d816614140e1809d0186132c64980bb03ed030e04e80b30a0a03c426381e301770034697409d806602d40598059039e070c04e8ce11952312a019c0b30066023204ec09d15ce05640ad8a22816b02cc6968059039e1d240d88ca2813b027457340b383f21d1c0fd409d9ebe286204ac37f06da036a046c0f1032a06aa041c74503f206ec0fd407b816a032c61f80290355014606580ce807f00fc3ca4041801a0ff42264037801a0ffc226402f9a96281a00fc1c7014d00563f788090f561efc40d89150f290046708801502320fc4006804505b2007c10081f5002218a4119802e803f00341f880150232073422e82d90a3a010400f826b03be17b433c813f0c52270404681d0803f046400f8037007d010608c801f006e17d401fc7ef1036207437087d0805f147400683f102260734041851d07e20f240468e3b0186170200fc02f002a003401b81ad08ce07140b888131082007c421402f801a20cc0e281f6803f3c843be8050802b3acc0208117006e204c01780150a3a00341f881e5003e092468885010a0500be00a851d006e003433c8249022e046440987ef003f207440d84850546018400f8094802b005400683f1035d005601b881b005e207400683f1039a119c0f280410f2a1f8437082c7101201dc00683f104a220ec14a8015007e066c2ee87d1017a14d41cf81f5056a39645ba8731136d010608c87ee805f00dc05d8809023201ec0178041013a094405987aa817700340f1409d85e21e42046c58f015a339a028c51d05460fc4345868d0bba14d410085c1049215cc4ab403d81a23ae47324027811a0812006c1a3001a19bc0e981d9013a009c3a2806700a200f407e813302ae2c3a01ec03d1499014604e800d0cde2dfc006866f03a6019c028800d0cde068c5d0409d834600340e9866f00ce05ac0bc409b8136044407e89b48137244c087890c81170274067403d825600f2028c12d01c500f651f80fd16fd009e00681d3034619bc0338178803f1e7430b878e801b068c006801f03a6076401380f100a200f42a681fd0b3500f6013800d003e03c426381d903a6014427981210a5605a40d586630cd22344045812303d2033c73d849f03fa00f2028c38f027207ea013c00d003e074c0ec802700e2065c02b80bb01ca031407481430356033c63b80b518990136026876f037a07aa013c00d004e013402381f8804f074c653801f001a070c625400d838e068c006809b03a607640138745022e043412180670136014408c81d91026035400f81d3032e098c44d410d81360144013801f03a607641228501028a065c0c680e901ca050a071c12b14a9003604d81d303b2009c3a286690cc62f1c3c084f717fe003409c8d13072a038c2598e77131e00aa071c4cd03dd003601381d303b22ffc006809b036e0f0c07184650806043424f8e2918f90436142828d004e074c0ec8bff000a1d143318bc70cd216d408b810d1ec20532071c1d303b2009c04d87810225))) (q (ReplayFast.packedGroup 6 0x7fc3d582bf00921e52008c0010006205c40480098012206a006c7ab0092003a003c00100220b0c0018265102e202408b8795054211c43aa896b0fa21c0438280ef0d7a1ae440e8d97001a1efc05680068023000400188171012018c40d400f822e1e52006c001102e03cc305812f0cb5002e340885e8013392425f400782e6022440981d5001500060008e8d00022fb400080ad0002002400780d7000e015c714400781ae00042c7800f07a2339400485c1079e0e5c08c800d085e07541ae83211026045c0038e2901a600440138f2d09a6004c124827711b600d405e80f70d9a1b4c36c81a6802700042c780d7001e0f4408c8117001a001c1ae80d71012069407c4011800e0034000858d04f205bc06687ab101200640118fa68013003c000858f01ae085c00883d106d20022008c0ad0001003e000858f015a079a000c1190001002e0aa8e90800338440008011001e07540058812801f1fbc08b87950542384414d800100220694174870301ae045c0ba800f1ea637c440e881b007e11cc03080770006202400a819b00d203043988b74801f1fbc08b87951c220a6c06b8117000200440d2800f02ea206415082e90e061b4c009881d103600fc409847300c21e0c03b80bd1d2e000c39880c10029004e716881c801f00040ea881300223844005c117103200163f787950e1e2072000c06701ae0014000800d001e037c13b80a30311002663280088003019c00081a3001300041d680130a1205e40058a4d025628fc00481c7001a113472d80a70b82025a004c5090011002e0068509075a04cc07e8b7500160844226401380ba293452a801309ee000c00b40138002003c02e8a5500262934000801b148e0eb400f800100ba29540098021149a003400d8a470232007401283cf194200ac13c8c6d04ee02bc05880d8804b0eb40274021949a303451f818113cd0076266852280370c5400bcc0d0305004e02e8a55000229341d680130306132c00d40138002003402e8a550a4a0eb400981c309ee005c0298ca2802713dc0e18013071e16b40a48138803700340fd80cf0a4a01042c14017801a14940e185ad1a6e3362005cc1900b50026006844d02f20eb41084001800200160b680050012002c5d0812714a9002e07f80fb149900260b6800502ee2942002c1cd03863032000c005020a035c1d6800103661d040188009024a04bc075881314aa045452d808506b612e452e86710852047405b84e10b9a23d447c80910a6e07b42f34009820a035c5288ba9023e2e4440b835b023a167c0bd4005800a0c5400e8100800b0004005800501d6291a002c00b0012001406b8001077e14941de8c010812073c0d980f501d603846a280290cca19ac4f48a59002e28344f38a5d033a00ec262806d09ce173440b881d0aea15e404f4017981a28fa004c00900170174528400981ae149400481b301ea199421481170195002609288128003000456481cf00022b240b98001159200bc0048acf026203fc5608655140500260008ac900120df4012800103462b22004c0011592068c0008ac902e6280c565813700a100060008ac10012010c00b802100220004560803707aa011400d842700162b0c565800902a6204c01e840715ad00860008ac1002e00dc1ea801b0582002c567800903e6080c0b281c51892008200dc01b159d00865328ad10b4a067a00dc01700022b041b08a03006e06cc018802c802f00240008ac1002e2b3c07e810f01f6280c561820b1595005e004800100862b02004c0011582002400b84cb00362b0c0858111159630e4501401b802e13dc0008ac10996002461b8a03024e02ec5654017801200045608acf01fa043c5018cef158500260008ac1006e078a000c0170012070c00082f907aa037409680bf1596280c27b800d009a042429240178012070c1cc800105f20f544b2801b1406005c0108369158600cc56984f300260e3c06784c719a612cc61a85d115ae2b5427684c11a7e320409e4033807200241cc81be8043078c004401b801200041bf81e2801300041ea805900120dfc1b6801b009607cc47380c91f7a0e6c02a8ad0803701640008009012a011c1bf83d5008a0db42138acb002232a4532839d014223a2004c06700b100065678009156e060453280010b3a169456885a3032200cc569400980360024000401b85f206aa004cacf156e168c56985a515a2167425d83d5025225940c880330732006c067807d00f61c9c5458bdb0011006e56785a515a216742d18ad3156e064401983d502520e6400d8f231566052c7a3401b87aa2b3c2d28ad10b3a168c5698ab7032200cc1d389651b56157c0e180cf023630b40dc819300fd00061ea8129159e006c1cc80011406005c03940018036078c00d8399159e0f54094836b00022b0a00dc01b00b200841ea812905f234241c040598036280c09681f310120e6c568818114ca031c0c88ab68087006c1ea81cd19e6132c02f81da8037006c0218a0301fa04b45678051981a2b02021c06700370f5401b8ac100360dfc1b58acf1586010c000839b073a2b445328021156e06440378093072e0f32021c5a50b462b4455b8ad3044e30a455981511569006e01b8ac1001a01441b480ab06422b3c00d859d0b4a168c5688ab715a620241ce8a65032200ce0d08006803712ec501801b14ca) (q (ReplayFast.packedGroup 2 0x1e00281470001001600288188003000440b80031012206c25f80a50ef5001600080031012205c00480010006205c404800d0002004440e80070fc21a040018265102e0b8c4048117000a1e544098471127a0a5438080231c421bb40058bbb013205840d487be8023004400080070006205c40487e103ba) (ReplayFast.packedGroup 1 0x4643f78003000a000407688090fa2001c40e82c7128a003a003c0030002001407687d104b6202472b87e10586001c3d58e19001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20887 : (runProg 6 (evenMask 217) (s20887,get4 s20887 0) p20887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h42 h64 h72 h76 h79 h80 h84 h103 h106 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4021 u8 8) u42 42) u72 72) u106 106)
  have u81 := (R (R (R (R Z4022 u8 8) u42 42) u72 72) u106 106)
  have u33 := (R (R (R (R Z4023 u8 8) u42 42) u72 72) u106 106)
  have u97 := (R (R (R (R Z4024 u8 8) u42 42) u72 72) u106 106)
  have u20 := (R (R (R (R (R Z4792 u8 8) u42 42) u72 72) u84 84) u106 106)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s20887 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4864 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1345,Z6773,Z1345,Z1345⟩,(R u109 Z2128 109),(R Z2997 u106 106)⟩,⟨⟨Z272,Z5585,Z272,Z272⟩,⟨(R u29 Z1474 29),(R Z7111 u24 24),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2383 45),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z695 u16 16),Z5964,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1736 u33 33) u42 42),(R Z7571 u24 24),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u113 Z2615 113),Z3614⟩,⟨⟨Z1127,(R Z6460 u24 24),Z1127,Z1127⟩,⟨Z1865,(R (R Z7762 u64 64) u128 128),Z1865,Z1865⟩,(R Z2810 u39 39),Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4899 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1380,(R Z6822 u24 24),Z1380,Z1380⟩,Z2231,Z3030⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z5670,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨(R u29 Z1503 29),Z7257,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2492 49),(R Z3233 u64 64)⟩,⟨⟨(R u20 Z895 20),Z6036,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u103 Z1797 103),(R Z7633 u24 24),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R Z2677 u84 84),Z3666⟩,⟨⟨Z1147,Z6528,Z1147,Z1147⟩,⟨Z1943,(R (R Z7807 u64 64) u128 128),Z1943,Z1943⟩,Z2843,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5176 u42 42) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1409,Z6848,Z1409,Z1409⟩,Z2273,Z3050⟩,⟨⟨Z465,(R (R Z5736 u42 42) u106 106),Z465,Z465⟩,⟨Z1553,(R (R Z7361 u64 64) u128 128),Z1553,Z1553⟩,(R u49 Z2530 49),Z3373⟩,⟨⟨Z981,(R Z6188 u24 24),Z981,Z981⟩,⟨Z1826,(R Z7664 u24 24),Z1826,Z1826⟩,Z2754,Z3765⟩,⟨⟨Z1197,Z6632,Z1197,Z1197⟩,(R u103 Z2013 103),(R Z2887 u128 128),(R (R Z4822 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5477,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u12 Z1429 12),Z6906,(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u109 Z2323 109),Z3082⟩,⟨⟨(R Z562 u76 76),Z5785,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z7505 u24 24),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R u49 Z2577 49),Z3493⟩,⟨⟨Z1042,Z6284,Z1042,Z1042⟩,⟨Z1848,(R (R Z7722 u64 64) u128 128),Z1848,Z1848⟩,Z2778,Z3847⟩,⟨⟨(R u93 Z1286 93),Z6704,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R Z2052 u8 8) u39 39),Z2959,(R (R (R (R Z4842 u8 8) u42 42) u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4869 u8 8) u42 42) u72 72) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1350,Z6795,Z1350,Z1350⟩,Z2198,Z3005⟩,⟨⟨Z291,(R (R Z5601 u42 42) u106 106),Z291,Z291⟩,⟨(R u93 Z1486 93),Z7180,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R Z2456 u64 64),(R Z3179 u64 64)⟩,⟨⟨(R u80 Z712 80),Z5988,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1754,Z7580,Z1754,Z1754⟩,Z2628,Z3619⟩,⟨⟨Z1133,(R Z6476 u24 24),Z1133,Z1133⟩,⟨Z1869,Z7770,Z1869,Z1869⟩,Z2820,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4903 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1388,(R (R (R Z6828 u24 24) u64 64) u128 128),Z1388,Z1388⟩,(R Z2238 u111 111),Z3034⟩,⟨⟨(R u79 Z343 79),(R (R Z5689 u42 42) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1508 29),(R (R Z7271 u64 64) u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2507 113),(R Z3259 u128 128)⟩,⟨⟨Z927,Z6068,Z927,Z927⟩,⟨(R u103 Z1808 103),(R Z7638 u24 24),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2682 49),Z3691⟩,⟨⟨(R Z1172 u24 24),Z6548,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1962,(R (R Z7822 u64 64) u128 128),Z1962,Z1962⟩,(R (R Z2865 u24 24) u64 64),(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5436 u42 42) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1413,Z6856,Z1413,Z1413⟩,(R (R Z2290 u76 76) u106 106),Z3055⟩,⟨⟨Z502,(R (R Z5754 u42 42) u106 106),Z502,Z502⟩,⟨(R u29 Z1564 29),(R (R Z7376 u64 64) u128 128),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2550 113),Z3385⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6212,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1830,(R Z7671 u24 24),Z1830,Z1830⟩,Z2763,Z3774⟩,⟨⟨Z1229,Z6648,Z1229,Z1229⟩,(R u103 Z2022 103),(R Z2892 u128 128),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5491 u42 42) u106 106),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1440,(R (R Z6970 u64 64) u128 128),Z1440,Z1440⟩,(R u45 Z2331 45),Z3092⟩,⟨⟨(R u12 Z573 12),(R (R Z5799 u42 42) u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R Z1629 u16 16) u64 64),Z7515,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2587 49),Z3506⟩,⟨⟨(R u93 Z1077 93),(R (R Z6400 u64 64) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,Z7733,Z1852,Z1852⟩,Z2782,Z3860⟩,⟨⟨(R u93 Z1299 93),(R (R Z6747 u64 64) u128 128),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u103 Z2057 103),(R Z2972 u42 42),(R (R Z4848 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4875 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1356,Z6807,Z1356,Z1356⟩,Z2217,Z3012⟩,⟨⟨(R Z295 u72 72),Z5616,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1492 93),(R Z7228 u24 24),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R Z2460 u16 16) u64 64),Z3202⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z6004,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z7596 u64 64) u128 128),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,Z2659,Z3635⟩,⟨⟨Z1137,(R (R (R Z6492 u24 24) u64 64) u128 128),Z1137,Z1137⟩,⟨(R u109 Z1905 109),(R (R Z7781 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u103 Z2827 103),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5137,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1395,Z6833,Z1395,Z1395⟩,Z2248,Z3042⟩,⟨⟨(R u65 Z434 65),Z5711,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1528 93),(R (R Z7291 u64 64) u128 128),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2515 113),Z3318⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z6100 u64 64) u128 128),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1818,(R Z7646 u24 24),Z1818,Z1818⟩,(R u113 Z2720 113),Z3756⟩,⟨⟨Z1180,Z6564,Z1180,Z1180⟩,⟨Z1973,(R (R Z7832 u64 64) u128 128),Z1973,Z1973⟩,Z2870,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5453,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u12 Z1419 12),(R (R Z6868 u64 64) u128 128),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u45 Z2297 45),Z3062⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5770 u42 42) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1581 93),(R (R Z7391 u64 64) u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2554 113),Z3451⟩,⟨⟨(R u20 Z993 20),(R (R Z6232 u64 64) u128 128),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1834,(R (R (R Z7687 u24 24) u64 64) u128 128),Z1834,Z1834⟩,Z2770,Z3813⟩,⟨⟨(R (R Z1248 u72 72) u84 84),Z6668,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R (R u103 Z2028 103) u111 111),(R u113 Z2927 113),(R (R (R (R Z4831 u8 8) u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5525 u42 42) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z6991 u64 64) u128 128),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u45 Z2338 45),(R Z3099 u128 128)⟩,⟨⟨(R u12 Z580 12),Z5816,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u80 Z1638 80),(R (R Z7545 u64 64) u128 128),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u49 Z2591 49),Z3559⟩,⟨⟨Z1095,Z6416,Z1095,Z1095⟩,⟨Z1856,Z7742,Z1856,Z1856⟩,Z2786,Z3873⟩,⟨⟨Z1327,Z6755,Z1327,Z1327⟩,(R u103 Z2062 103),Z2983,(R (R Z4855 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z4886 u8 8) u42 42) u72 72) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1368,(R Z6818 u24 24),Z1368,Z1368⟩,Z2224,Z3020⟩,⟨⟨Z300,Z5654,Z300,Z300⟩,⟨(R u93 (R Z1499 u77 77) 93),Z7238,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u80 Z2476 80),(R Z3208 u128 128)⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z6020,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7617 u64 64) u128 128),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2666,Z3644⟩,⟨⟨Z1143,Z6512,Z1143,Z1143⟩,⟨Z1924,Z7797,Z1924,Z1924⟩,(R u103 Z2833 103),(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5150 u42 42) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1403,Z6841,Z1403,Z1403⟩,Z2259,Z3046⟩,⟨⟨(R u65 Z447 65),(R (R Z5732 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1533 93),Z7345,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2524 49),Z3333⟩,⟨⟨(R u20 Z945 20),Z6160,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1822,(R Z7655 u24 24),Z1822,Z1822⟩,Z2748,Z3761⟩,⟨⟨Z1190,Z6596,Z1190,Z1190⟩,(R u103 Z2004 103),Z2878,(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5462,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1424 20),(R (R Z6880 u64 64) u128 128),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u109 Z2314 109),Z3072⟩,⟨⟨(R u79 Z551 79),Z5775,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z7489 u24 24),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u113 Z2558 113),Z3456⟩,⟨⟨(R u20 Z1003 20),Z6264,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1838,(R (R Z7704 u64 64) u128 128),Z1838,Z1838⟩,Z2774,Z3823⟩,⟨⟨(R (R Z1253 u72 72) u84 84),(R (R Z6688 u64 64) u128 128),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,Z2042,(R u113 Z2939 113),(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨Z255,Z5557,Z255,Z255⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z7015 u64 64) u128 128),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,(R u109 Z2359 109),(R Z3103 u128 128)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z5850 u42 42) u106 106),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1712,(R (R Z7563 u64 64) u128 128),Z1712,Z1712⟩,(R u113 Z2605 113),Z3589⟩,⟨⟨(R Z1121 u24 24),Z6440,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1861,Z7749,Z1861,Z1861⟩,Z2796,Z3878⟩,⟨⟨Z1341,Z6768,Z1341,Z1341⟩,(R Z2082 u72 72),(R Z2993 u106 106),(R (R Z4859 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4865 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1347,(R (R Z6778 u64 64) u128 128),Z1347,Z1347⟩,(R (R Z2133 u97 97) u106 106),(R Z2998 u106 106)⟩,⟨⟨Z281,Z5587,Z281,Z281⟩,⟨(R u29 Z1483 29),(R (R Z7127 u64 64) u128 128),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2385 45),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 Z708 80),Z5968,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1737 u33 33) u42 42),(R Z7572 u24 24),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R u113 Z2616 113),Z3615⟩,⟨⟨Z1128,(R Z6464 u24 24),Z1128,Z1128⟩,⟨Z1866,(R (R Z7765 u64 64) u128 128),Z1866,Z1866⟩,(R u103 Z2816 103),Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4900 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1383,(R Z6823 u24 24),Z1383,Z1383⟩,Z2235,Z3031⟩,⟨⟨(R u79 Z340 79),Z5671,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1504 29),Z7259,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2499 49),(R Z3234 u64 64)⟩,⟨⟨(R u20 Z897 20),Z6052,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u103 Z1798 103),(R Z7635 u24 24),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R Z2678 u84 84),Z3675⟩,⟨⟨Z1148,(R (R Z6532 u64 64) u128 128),Z1148,Z1148⟩,⟨Z1948,(R (R Z7811 u64 64) u128 128),Z1948,Z1948⟩,Z2846,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5177 u42 42) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1410,Z6849,Z1410,Z1410⟩,Z2274,Z3051⟩,⟨⟨(R u12 Z471 12),(R (R Z5737 u42 42) u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1554 29),(R (R Z7369 u64 64) u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2531 49),Z3375⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6192,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1827,(R (R (R Z7666 u24 24) u64 64) u128 128),Z1827,Z1827⟩,Z2757,Z3767⟩,⟨⟨Z1198,Z6636,Z1198,Z1198⟩,(R u103 Z2015 103),Z2889,(R (R Z4823 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5479,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z6924,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,(R u109 Z2325 109),Z3086⟩,⟨⟨(R u12 Z567 12),Z5788,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1606,(R Z7506 u24 24),Z1606,Z1606⟩,(R u49 Z2578 49),Z3495⟩,⟨⟨(R u29 Z1044 29),Z6288,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1849,(R (R Z7726 u64 64) u128 128),Z1849,Z1849⟩,Z2779,Z3848⟩,⟨⟨(R u93 Z1287 93),(R (R Z6708 u64 64) u128 128),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R Z2053 u8 8) u39 39),(R Z2967 u42 42),(R (R Z4845 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4872 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1353,Z6799,Z1353,Z1353⟩,Z2199,Z3006⟩,⟨⟨Z292,Z5605,Z292,Z292⟩,⟨(R u93 Z1488 93),(R (R Z7187 u64 64) u128 128),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R Z2457 u16 16),(R Z3181 u64 64)⟩,⟨⟨(R Z722 u77 77),Z5992,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R Z1759 u97 97) u106 106),Z7581,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,Z2645,Z3620⟩,⟨⟨Z1134,(R Z6480 u24 24),Z1134,Z1134⟩,⟨Z1870,Z7771,Z1870,Z1870⟩,(R u103 Z2821 103),(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5095 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1389,Z6829,Z1389,Z1389⟩,(R Z2240 u111 111),Z3035⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z5690 u42 42) u106 106),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u29 Z1509 29),(R (R Z7277 u64 64) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2508 113),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z928,Z6080,Z928,Z928⟩,⟨(R u103 Z1809 103),(R (R (R Z7642 u24 24) u64 64) u128 128),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2708 113),Z3706⟩,⟨⟨Z1175,Z6552,Z1175,Z1175⟩,⟨Z1969,(R (R Z7826 u64 64) u128 128),Z1969,Z1969⟩,(R (R Z2866 u24 24) u64 64),(R (R (R (R Z4806 u8 8) u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5443,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1415 20),Z6857,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R (R Z2291 u76 76) u106 106),Z3056⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5757,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1566 29),(R (R Z7382 u64 64) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2551 113),Z3390⟩,⟨⟨(R Z988 u81 81),Z6216,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1831,(R (R (R Z7672 u24 24) u64 64) u128 128),Z1831,Z1831⟩,Z2764,Z3793⟩,⟨⟨Z1231,(R (R Z6652 u64 64) u128 128),Z1231,Z1231⟩,(R (R u103 Z2024 103) u111 111),Z2893,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,(R (R Z5493 u42 42) u106 106),Z194,Z194⟩,⟨Z1443,(R Z6972 u24 24),Z1443,Z1443⟩,(R u45 Z2332 45),Z3093⟩,⟨⟨(R u12 Z574 12),(R (R Z5800 u42 42) u106 106),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7521 u64 64) u128 128),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2588 49),Z3531⟩,⟨⟨(R u93 Z1082 93),(R Z6404 u24 24),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,Z7735,Z1853,Z1853⟩,Z2783,Z3861⟩,⟨⟨(R Z1304 u81 81),(R Z6752 u24 24),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u103 Z2058 103),Z2973,(R (R Z4849 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z4883 u8 8) u42 42) u72 72) u106 106),Z35,Z35⟩,⟨Z1357,Z6810,Z1357,Z1357⟩,Z2218,Z3016⟩,⟨⟨(R Z296 u72 72),(R (R Z5618 u42 42) u106 106),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1493 93),(R Z7230 u24 24),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R Z2461 u16 16) u64 64),(R Z3205 u128 128)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z6008,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z7604 u64 64) u128 128),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,Z2660,Z3637⟩,⟨⟨Z1139,Z6496,Z1139,Z1139⟩,⟨(R u109 Z1906 109),(R (R Z7786 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2829 103),(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5141 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1396,(R (R Z6838 u64 64) u128 128),Z1396,Z1396⟩,(R u12 Z2249 12),Z3043⟩,⟨⟨(R u65 Z440 65),(R (R Z5718 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1530 93),(R (R Z7319 u64 64) u128 128),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3326⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6120,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1819,(R Z7647 u24 24),Z1819,Z1819⟩,Z2731,Z3758⟩,⟨⟨Z1181,(R (R Z6568 u64 64) u128 128),Z1181,Z1181⟩,⟨Z1974,(R (R Z7841 u64 64) u128 128),Z1974,Z1974⟩,Z2872,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5454,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1420,Z6869,Z1420,Z1420⟩,(R u45 Z2298 45),Z3066⟩,⟨⟨Z512,(R (R Z5771 u42 42) u106 106),Z512,Z512⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z7394 u64 64) u128 128),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,(R u113 Z2555 113),Z3452⟩,⟨⟨(R u20 Z997 20),Z6244,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1835,Z7689,Z1835,Z1835⟩,Z2771,Z3818⟩,⟨⟨(R (R Z1250 u72 72) u84 84),(R (R Z6672 u64 64) u128 128),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,(R (R u103 Z2029 103) u111 111),(R u113 Z2928 113),(R (R Z4834 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5531,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1462 u76 76),Z6994,(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u45 Z2339 45),(R Z3100 u128 128)⟩,⟨⟨(R u12 Z581 12),(R (R Z5840 u42 42) u106 106),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u80 Z1640 80),(R (R Z7551 u64 64) u128 128),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u113 Z2602 113),Z3561⟩,⟨⟨Z1114,Z6424,Z1114,Z1114⟩,⟨Z1858,Z7743,Z1858,Z1858⟩,Z2787,Z3874⟩,⟨⟨Z1330,Z6756,Z1330,Z1330⟩,(R u103 Z2064 103),Z2985,(R (R Z4856 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4887 u8 8) u42 42) u72 72) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1369,(R Z6819 u24 24),Z1369,Z1369⟩,Z2225,Z3026⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z5656 u42 42) u106 106),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1500,Z7240,Z1500,Z1500⟩,(R u80 Z2479 80),Z3209⟩,⟨⟨(R u80 Z819 80),Z6024,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1789 u33 33),(R (R Z7622 u64 64) u128 128),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2668,Z3645⟩,⟨⟨Z1144,Z6516,Z1144,Z1144⟩,⟨Z1936,Z7798,Z1936,Z1936⟩,Z2835,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5158 u42 42) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1406,Z6842,Z1406,Z1406⟩,(R u12 Z2260 12),Z3047⟩,⟨⟨(R Z455 u77 77),(R (R Z5733 u42 42) u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1534 93),(R (R Z7352 u64 64) u128 128),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2525 49),Z3335⟩,⟨⟨(R Z962 u17 17),(R (R Z6168 u64 64) u128 128),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1823,(R Z7657 u24 24),Z1823,Z1823⟩,Z2749,Z3762⟩,⟨⟨Z1193,(R (R Z6600 u64 64) u128 128),Z1193,Z1193⟩,(R u103 Z2007 103),Z2879,(R (R Z4816 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5463,Z141,Z141⟩,⟨(R u12 Z1425 12),(R (R Z6882 u64 64) u128 128),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u109 Z2315 109),(R Z3077 u64 64)⟩,⟨⟨(R u79 Z555 79),Z5777,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1592 93),Z7490,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2574,Z3458⟩,⟨⟨(R u20 Z1004 20),Z6268,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1845,Z7706,Z1845,Z1845⟩,Z2775,Z3827⟩,⟨⟨(R u29 Z1255 29),Z6692,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2044,Z2942,(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨Z267,Z5558,Z267,Z267⟩,⟨(R u29 Z1468 29),Z7017,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2363 109),(R Z3104 u128 128)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5852 u42 42) u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1733 u33 33) u42 42),(R Z7567 u24 24),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,(R u113 Z2612 113),Z3595⟩,⟨⟨Z1122,(R (R Z6448 u64 64) u128 128),Z1122,Z1122⟩,⟨Z1862,(R (R Z7753 u64 64) u128 128),Z1862,Z1862⟩,Z2802,Z3879⟩,⟨⟨Z1342,Z6769,Z1342,Z1342⟩,(R (R Z2107 u33 33) u42 42),Z2994,(R (R (R (R Z4861 u8 8) u42 42) u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4866 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1348,Z6793,Z1348,Z1348⟩,Z2189,Z2999⟩,⟨⟨Z282,Z5588,Z282,Z282⟩,⟨(R u93 Z1484 93),(R (R Z7136 u64 64) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2394 45),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 Z710 80),Z5980,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1750,(R Z7573 u24 24),Z1750,Z1750⟩,(R u113 Z2617 113),Z3616⟩,⟨⟨Z1131,(R Z6468 u24 24),Z1131,Z1131⟩,⟨Z1867,(R (R Z7767 u64 64) u128 128),Z1867,Z1867⟩,Z2817,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4901 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1384,(R Z6824 u24 24),Z1384,Z1384⟩,(R Z2236 u111 111),Z3032⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z5677,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u29 Z1506 29),Z7266,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z3235 u64 64)⟩,⟨⟨(R Z908 u17 17),(R Z6056 u24 24),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1799,(R Z7636 u24 24),Z1799,Z1799⟩,(R Z2679 u84 84),Z3689⟩,⟨⟨Z1167,Z6536,Z1167,Z1167⟩,⟨Z1951,(R (R Z7816 u64 64) u128 128),Z1951,Z1951⟩,Z2852,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5418,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1411,Z6850,Z1411,Z1411⟩,Z2276,Z3052⟩,⟨⟨Z476,Z5740,Z476,Z476⟩,⟨(R u29 Z1555 29),Z7371,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2532 49),Z3380⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6200,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1828,(R Z7668 u24 24),Z1828,Z1828⟩,Z2759,Z3769⟩,⟨⟨Z1199,Z6640,Z1199,Z1199⟩,(R u103 Z2016 103),(R Z2890 u128 128),(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5480,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u12 Z1432 12),(R (R Z6931 u64 64) u128 128),(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3087⟩,⟨⟨(R u12 Z568 12),(R (R Z5796 u42 42) u106 106),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z7507 u24 24),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2579 49),Z3498⟩,⟨⟨(R u93 Z1070 93),(R (R Z6292 u64 64) u128 128),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,(R (R Z7729 u64 64) u128 128),Z1850,Z1850⟩,Z2780,Z3854⟩,⟨⟨(R u93 Z1292 93),(R (R Z6712 u64 64) u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R Z2055 u8 8) u39 39),(R Z2969 u42 42),(R (R Z4846 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4873 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1354,(R (R Z6805 u64 64) u128 128),Z1354,Z1354⟩,Z2209,Z3009⟩,⟨⟨Z293,(R (R Z5610 u42 42) u106 106),Z293,Z293⟩,⟨(R u93 Z1489 93),(R Z7203 u24 24),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2458 u16 16) u64 64),(R Z3182 u64 64)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z5996,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R Z7587 u64 64) u128 128),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R u20 Z2646 20),Z3632⟩,⟨⟨Z1135,(R Z6484 u24 24),Z1135,Z1135⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z7775 u64 64) u128 128),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,Z2822,(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5127,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1391,Z6831,Z1391,Z1391⟩,(R Z2241 u111 111),Z3037⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z5705,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u29 Z1510 29),Z7278,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2511 113),(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z929,Z6084,Z929,Z929⟩,⟨Z1811,(R Z7643 u24 24),Z1811,Z1811⟩,(R u113 Z2714 113),Z3722⟩,⟨⟨Z1178,Z6556,Z1178,Z1178⟩,⟨Z1971,(R (R Z7829 u64 64) u128 128),Z1971,Z1971⟩,Z2867,(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5447 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u12 Z1416 12),(R (R Z6862 u64 64) u128 128),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R (R Z2292 u76 76) u106 106),Z3060⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5758,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1568 29),Z7383,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2552 113),Z3433⟩,⟨⟨(R u20 Z991 20),Z6220,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1832,(R (R (R Z7677 u24 24) u64 64) u128 128),Z1832,Z1832⟩,Z2768,Z3794⟩,⟨⟨Z1236,Z6656,Z1236,Z1236⟩,(R (R u103 Z2025 103) u111 111),(R u49 Z2895 49),(R (R Z4828 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5495,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1446,(R Z6979 u24 24),Z1446,Z1446⟩,(R u45 Z2333 45),Z3094⟩,⟨⟨(R u12 Z575 12),(R (R Z5801 u42 42) u106 106),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7530 u64 64) u128 128),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2589 49),Z3536⟩,⟨⟨(R u93 Z1083 93),Z6408,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R (R Z7740 u64 64) u128 128),Z1854,Z1854⟩,Z2784,Z3866⟩,⟨⟨Z1307,Z6753,Z1307,Z1307⟩,(R u103 Z2059 103),Z2976,(R (R Z4850 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4884 u8 8) u42 42) u72 72) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1358,Z6812,Z1358,Z1358⟩,Z2219,Z3017⟩,⟨⟨(R Z297 u72 72),(R (R Z5634 u42 42) u106 106),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1495 93),(R Z7232 u24 24),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2472,(R Z3206 u128 128)⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z6012,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨Z1765,Z7606,Z1765,Z1765⟩,Z2662,Z3639⟩,⟨⟨Z1140,Z6500,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7790 u64 64) u128 128),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u103 Z2830 103),(R (R (R (R Z4761 u8 8) u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨Z87,Z5145,Z87,Z87⟩,⟨Z1400,Z6839,Z1400,Z1400⟩,(R u12 Z2251 12),Z3044⟩,⟨⟨(R u65 Z441 65),Z5722,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1531 93),(R (R Z7331 u64 64) u128 128),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2522,Z3327⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6144,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1820,(R (R (R Z7651 u24 24) u64 64) u128 128),Z1820,Z1820⟩,Z2734,Z3759⟩,⟨⟨Z1184,Z6580,Z1184,Z1184⟩,⟨Z1975,(R (R Z7848 u64 64) u128 128),Z1975,Z1975⟩,Z2873,(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5457 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z6873 u64 64) u128 128),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,(R u45 Z2303 45),Z3067⟩,⟨⟨(R u12 Z522 12),(R (R Z5772 u42 42) u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1583 93),(R (R Z7396 u64 64) u128 128),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2556 113),Z3454⟩,⟨⟨(R u20 Z998 20),Z6252,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1836,Z7691,Z1836,Z1836⟩,Z2772,Z3820⟩,⟨⟨(R Z1251 u72 72),Z6676,(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2030,(R u113 Z2933 113),(R (R Z4835 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5532,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z7000 u64 64) u128 128),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,(R u109 Z2357 109),(R Z3101 u128 128)⟩,⟨⟨(R u12 Z585 12),(R (R Z5847 u42 42) u106 106),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u80 Z1649 80),(R (R Z7556 u64 64) u128 128),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u113 Z2603 113),Z3566⟩,⟨⟨(R Z1118 u24 24),Z6428,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1859,(R (R Z7747 u64 64) u128 128),Z1859,Z1859⟩,Z2789,Z3875⟩,⟨⟨Z1335,Z6758,Z1335,Z1335⟩,Z2070,Z2987,(R (R Z4857 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4888 u8 8) u42 42) u72 72) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1374,(R Z6820 u24 24),Z1374,Z1374⟩,Z2229,Z3028⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z5660,(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R u29 Z1501 29),Z7242,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2482 u111 111) u128 128),Z3211⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z6028 u64 64) u128 128),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z7626 u64 64) u128 128),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2671,Z3649⟩,⟨⟨Z1145,Z6520,Z1145,Z1145⟩,⟨Z1937,(R (R Z7802 u64 64) u128 128),Z1937,Z1937⟩,Z2840,(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5172 u42 42) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1407,Z6843,Z1407,Z1407⟩,(R u12 Z2261 12),Z3048⟩,⟨⟨Z459,(R (R Z5734 u42 42) u106 106),Z459,Z459⟩,⟨(R u93 Z1535 93),Z7354,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2527 49),Z3337⟩,⟨⟨Z979,Z6172,Z979,Z979⟩,⟨Z1824,(R (R (R Z7659 u24 24) u64 64) u128 128),Z1824,Z1824⟩,Z2750,Z3763⟩,⟨⟨Z1195,Z6612,Z1195,Z1195⟩,(R u103 Z2009 103),Z2882,(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z5466 u42 42) u106 106),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1426,(R (R Z6883 u64 64) u128 128),Z1426,Z1426⟩,(R u109 Z2316 109),Z3080⟩,⟨⟨(R u79 Z556 79),Z5778,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z7500 u64 64) u128 128),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,Z2575,Z3488⟩,⟨⟨(R u20 Z1005 20),Z6272,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1846,(R (R Z7711 u64 64) u128 128),Z1846,Z1846⟩,Z2776,Z3829⟩,⟨⟨(R Z1278 u17 17),Z6696,(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2047,Z2946,(R (R Z4839 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z5569 u42 42) u106 106),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1470 29),(R (R Z7021 u64 64) u128 128),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2364 109),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z671,Z5956,Z671,Z671⟩,⟨(R (R Z1734 u33 33) u42 42),(R Z7568 u24 24),(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,(R u113 Z2613 113),Z3596⟩,⟨⟨Z1124,(R Z6452 u24 24),Z1124,Z1124⟩,⟨Z1863,Z7754,Z1863,Z1863⟩,Z2805,Z3880⟩,⟨⟨Z1343,Z6771,Z1343,Z1343⟩,(R u109 Z2121 109),(R Z2995 u106 106),(R (R Z4862 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4867 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1349,(R Z6794 u24 24),Z1349,Z1349⟩,Z2197,Z3000⟩,⟨⟨Z290,Z5595,Z290,Z290⟩,⟨(R u93 Z1485 93),(R (R Z7157 u64 64) u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2435,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 Z711 80),(R Z5984 u24 24),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1751,(R (R (R Z7577 u24 24) u64 64) u128 128),Z1751,Z1751⟩,Z2626,Z3618⟩,⟨⟨Z1132,(R Z6472 u24 24),Z1132,Z1132⟩,⟨Z1868,Z7769,Z1868,Z1868⟩,(R u103 Z2819 103),Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4902 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1385,(R Z6826 u24 24),Z1385,Z1385⟩,(R Z2237 u111 111),Z3033⟩,⟨⟨(R u103 Z342 103),Z5678,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1507 29),Z7267,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2506 113),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z926,Z6060,Z926,Z926⟩,⟨Z1800,(R Z7637 u24 24),Z1800,Z1800⟩,(R Z2680 u84 84),Z3690⟩,⟨⟨(R Z1169 u24 24),Z6544,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1960,Z7818,Z1960,Z1960⟩,(R (R Z2864 u24 24) u64 64),(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5422,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1412,(R (R Z6855 u64 64) u128 128),Z1412,Z1412⟩,Z2285,Z3054⟩,⟨⟨Z491,Z5751,Z491,Z491⟩,⟨(R u29 Z1557 29),Z7372,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2549 113),Z3382⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6208,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1829,(R Z7670 u24 24),Z1829,Z1829⟩,Z2762,Z3771⟩,⟨⟨Z1200,Z6644,Z1200,Z1200⟩,(R u103 Z2019 103),(R Z2891 u128 128),(R (R Z4825 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z5488 u42 42) u106 106),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u20 (R u12 Z1433 12) 20),(R (R Z6958 u64 64) u128 128),(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,Z2329,Z3088⟩,⟨⟨(R u12 Z569 12),(R (R Z5798 u42 42) u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z7511 u24 24) u64 64) u128 128),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2586 49),Z3501⟩,⟨⟨(R u93 Z1076 93),(R Z6356 u24 24),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,(R (R Z7731 u64 64) u128 128),Z1851,Z1851⟩,Z2781,Z3857⟩,⟨⟨(R u93 Z1293 93),(R (R Z6730 u64 64) u128 128),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2056 u8 8),(R Z2970 u42 42),(R (R Z4847 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4874 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1355,(R Z6806 u24 24),Z1355,Z1355⟩,Z2212,Z3011⟩,⟨⟨(R Z294 u72 72),Z5611,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1490 93),Z7204,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2459 u16 16) u64 64),Z3201⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z6000,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R Z1761 u97 97),Z7589,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2649,Z3633⟩,⟨⟨Z1136,(R Z6488 u24 24),Z1136,Z1136⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7776,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2823 103),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5131 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1394,Z6832,Z1394,Z1394⟩,Z2242,Z3038⟩,⟨⟨(R u1 Z414 1),(R (R Z5710 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1527 93),(R (R Z7282 u64 64) u128 128),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2512 113),(R Z3263 u111 111)⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z6099 u64 64) u128 128),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),(R Z7644 u24 24),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2719 113),Z3735⟩,⟨⟨Z1179,Z6560,Z1179,Z1179⟩,⟨Z1972,(R (R Z7831 u64 64) u128 128),Z1972,Z1972⟩,Z2869,(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5452,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1418 20),Z6863,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R (R Z2294 u76 76) u106 106),Z3061⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5768 u42 42) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1580 93),(R (R Z7387 u64 64) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2553 113),Z3434⟩,⟨⟨(R u20 Z992 20),Z6224,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1833,(R (R (R Z7681 u24 24) u64 64) u128 128),Z1833,Z1833⟩,Z2769,Z3799⟩,⟨⟨Z1242,Z6664,Z1242,Z1242⟩,(R (R u103 Z2027 103) u111 111),(R u113 Z2921 113),(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5506,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1452,(R (R (R Z6981 u24 24) u64 64) u128 128),Z1452,Z1452⟩,(R u45 Z2337 45),Z3098⟩,⟨⟨(R u12 Z579 12),Z5814,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7538 u64 64) u128 128),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u49 Z2590 49),Z3540⟩,⟨⟨(R Z1091 u81 81),Z6412,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1855,Z7741,Z1855,Z1855⟩,Z2785,Z3868⟩,⟨⟨Z1322,Z6754,Z1322,Z1322⟩,(R u103 Z2061 103),Z2979,(R (R (R (R Z4852 u8 8) u42 42) u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4885 u8 8) u42 42) u72 72) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1359,(R (R Z6817 u64 64) u128 128),Z1359,Z1359⟩,Z2223,Z3018⟩,⟨⟨(R Z299 u72 72),Z5653,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1497 93),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u80 Z2474 80),(R Z3207 u128 128)⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z6016,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z7611 u64 64) u128 128),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z2665,Z3642⟩,⟨⟨Z1142,Z6508,Z1142,Z1142⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7795 u64 64) u128 128),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2832 103),(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5147,Z88,Z88⟩,⟨Z1402,Z6840,Z1402,Z1402⟩,(R u12 Z2252 12),Z3045⟩,⟨⟨(R u65 Z446 65),Z5724,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1532 93),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2523 49),Z3331⟩,⟨⟨(R u20 Z941 20),Z6152,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1821,(R Z7654 u24 24),Z1821,Z1821⟩,Z2736,Z3760⟩,⟨⟨Z1186,Z6592,Z1186,Z1186⟩,Z1976,Z2876,(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5461,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u12 Z1423 12),(R (R Z6877 u64 64) u128 128),(R u12 Z1423 12),(R u12 Z1423 12)⟩,(R u45 Z2312 45),Z3068⟩,⟨⟨(R u79 Z550 79),(R (R Z5773 u42 42) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1590 93),(R (R Z7397 u64 64) u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2557 113),Z3455⟩,⟨⟨(R u20 Z999 20),Z6256,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1837,(R (R Z7696 u64 64) u128 128),Z1837,Z1837⟩,Z2773,Z3821⟩,⟨⟨(R (R Z1252 u72 72) u84 84),Z6680,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,Z2041,(R u113 Z2934 113),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,(R (R Z5552 u42 42) u106 106),Z247,Z247⟩,⟨(R (R Z1464 u76 76) u84 84),Z7009,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,(R u109 Z2358 109),Z3102⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5848 u42 42) u106 106),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R Z1654 u128 128),(R (R Z7560 u64 64) u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u113 Z2604 113),Z3572⟩,⟨⟨(R Z1119 u24 24),Z6432,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1860,Z7748,Z1860,Z1860⟩,Z2792,Z3877⟩,⟨⟨Z1336,(R (R Z6763 u64 64) u128 128),Z1336,Z1336⟩,Z2073,Z2990,(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4898 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1375,(R Z6821 u24 24),Z1375,Z1375⟩,Z2230,Z3029⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5666,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1502 29),(R (R Z7247 u64 64) u128 128),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2490 49),(R Z3232 u64 64)⟩,⟨⟨(R u20 Z894 20),Z6032,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u103 Z1796 103),(R (R Z7631 u64 64) u128 128),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2676 u84 84),Z3651⟩,⟨⟨Z1146,Z6524,Z1146,Z1146⟩,⟨Z1940,Z7803,Z1940,Z1940⟩,Z2841,(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5175 u42 42) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1408,(R (R Z6847 u64 64) u128 128),Z1408,Z1408⟩,(R u12 Z2262 12),Z3049⟩,⟨⟨(R u12 Z460 12),(R (R Z5735 u42 42) u106 106),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1536 93),Z7356,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2528 49),Z3339⟩,⟨⟨Z980,Z6184,Z980,Z980⟩,⟨Z1825,(R Z7661 u24 24),Z1825,Z1825⟩,Z2752,Z3764⟩,⟨⟨Z1196,(R (R Z6628 u64 64) u128 128),Z1196,Z1196⟩,(R u103 Z2010 103),Z2885,(R (R (R (R Z4819 u8 8) u42 42) u72 72) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5471,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z6905 u24 24),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,(R u109 Z2322 109),Z3081⟩,⟨⟨(R u79 Z557 79),Z5783,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1594 93),(R Z7501 u24 24),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2576 49),Z3491⟩,⟨⟨(R u20 Z1009 20),Z6276,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1847,(R (R Z7717 u64 64) u128 128),Z1847,Z1847⟩,Z2777,Z3830⟩,⟨⟨(R u93 Z1281 93),(R (R Z6700 u64 64) u128 128),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2051 u39 39),Z2953,(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5583,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1473 29),(R (R Z7094 u64 64) u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2365 109),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z694 u16 16),Z5960,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1735 u33 33),(R Z7570 u24 24),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2614 113),Z3613⟩,⟨⟨Z1125,(R Z6456 u24 24),Z1125,Z1125⟩,⟨Z1864,(R (R Z7758 u64 64) u128 128),Z1864,Z1864⟩,Z2809,Z3881⟩,⟨⟨Z1344,Z6772,Z1344,Z1344⟩,(R u109 Z2122 109),(R Z2996 u106 106),(R (R Z4863 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20887 ok20887)
