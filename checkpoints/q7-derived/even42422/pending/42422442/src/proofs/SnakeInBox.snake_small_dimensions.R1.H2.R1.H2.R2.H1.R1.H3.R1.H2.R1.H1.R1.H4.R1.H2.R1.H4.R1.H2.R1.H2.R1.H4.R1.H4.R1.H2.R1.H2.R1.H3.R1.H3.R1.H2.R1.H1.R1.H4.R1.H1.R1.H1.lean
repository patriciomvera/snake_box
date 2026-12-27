import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s37914 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424553) (lf 936849883469054008) (lf 286725)) (node (lf 131404458746023) (lf 16643981379) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 8265060178308352278580) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 107761669537806) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911367) (lf 3440987) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859493557) (lf 1080981565829988368) (lf 134702859493557) (lf 134702859493557)) (node (lf 101553901283135817486237712) (lf 8265060184905422045248) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 110620845065368920025317422) (lf 107764488110136) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1548429) (lf 117660831105040) (lf 1548429) (lf 1548429)) (node (lf 105565532897460) (lf 9298167906335885885470) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288983) (lf 123158993305676) (lf 6510288983) (lf 6510288983)) (node (lf 139104933028083) (lf 7305586271203111387150) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1333096279248781348) (lf 1008911876090257472) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 869299194305118384) (lf 98967723868206) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843877) (lf 16845946950) (lf 843877) (lf 843877)) (node (lf 136905641238713) (lf 9076897045045469675542) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 1044943972181147718) (lf 7158066364012550996100)) (node (lf 7583703087) (lf 1008900880973791248) (lf 7583703087) (lf 7583703087)) (node (lf 114912724082885) (lf 9298167918430513791028) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110461640) (lf 134150351650836) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10134659219) (lf 3309929) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 94568603549726) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 9150548936441364922432) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 135253084520516) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 999903581552427150) (lf 89620801503262) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1548459) (lf 8264952087519248678956) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 1117024657037197390) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040563618513108) (lf 891790797451083790) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 59926403915789) (lf 1135017070347386952) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747322053) (lf 7822320302841473335342) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1130504671069667342) (lf 1990891) (lf 1990891)) (node (lf 1139548161054703804) (lf 9076689887159191650340) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 1108013059601662040) (lf 11208351879)) (node (lf 132504104607919) (lf 1116991671687872528) (lf 132504104607919) (lf 132504104607919)) (node (lf 8707854109071898132620) (lf 105565330604086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 96768029491236) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2080563219) (lf 3277175) (lf 2080563219) (lf 2080563219)) (node (lf 135801968418983) (lf 100066161770526) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 112163608428616) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107185) (lf 15972810840) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6778429477) (lf 11544059948) (lf 6778429477) (lf 6778429477)) (node (lf 12953559213) (lf 8265042159511796252716) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 9298276022413756923988) (lf 6241820749) (lf 6241820749)) (node (lf 136905775308983) (lf 6789194534027151147028) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 130303739076749) (lf 117653516173379) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 8265105211006091182126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 107760394633284) (lf 15906709733) (lf 15906709733)) (node (lf 1729448235124916288) (lf 8560226090190170095654) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 42334217707533) (lf 3457359) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929043885775664726162) (lf 109956397858832) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434569) (lf 8855401025763917086774) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091597) (lf 11140792358) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963870385950048390) (lf 95668450738192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543159) (lf 1080950779504345118) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 131954818023496) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 7305586270103599759372) (lf 16443662547) (lf 16443662547))) (node (node (lf 127005875298439) (lf 1135006073083625524) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575607) (lf 9298113870836938735660) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 136354475212896) (lf 6510338079) (lf 6510338079)) (node (lf 8121147449) (lf 7305739397988488773654) (lf 8121147449) (lf 8121147449))) (node (node (lf 91277957880799342247591950) (lf 1117010363385823267) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729796874311) (lf 819754093462863924) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 91268860657676) (lf 7986864231) (lf 7986864231)) (node (lf 3408153) (lf 1044931877553242160) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 1044936275599753272) (lf 1204357)) (node (lf 8781505959783715651750) (lf 16913031292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772246155) (lf 1008905279020580916) (lf 15772246155) (lf 15772246155)) (node (lf 7584161865) (lf 127552879132686) (lf 7584161865) (lf 7584161865))) (node (node (lf 95668115988618) (lf 3375457) (lf 95668115988618) (lf 95668115988618)) (node (lf 103915996881045) (lf 1117015860944044048) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353737) (lf 1008911876090347584) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796782) (lf 127555697705016) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1302559) (lf 131954482479120) (lf 1302559) (lf 1302559)) (node (lf 136352328261814) (lf 131951999451166) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288981) (lf 138552156323916) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576181) (lf 6494001589552452780046) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154485291) (lf 1080971125838446656) (lf 3154485291) (lf 3154485291)) (node (lf 680003) (lf 7896026214343152943150) (lf 680003) (lf 680003)) (node (lf 942187) (lf 16846258284) (lf 942187) (lf 942187)) (node (lf 1121531563521933496) (lf 8560036937906308562980) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 9076870049835984470086) (lf 4630814725)) (node (lf 4362477613) (lf 864786790262095888) (lf 4362477613) (lf 4362477613)) (node (lf 112713566560397) (lf 9298276004821570879540) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 96767089967126) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 3260783) (lf 14161207443) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 8264925058224903012382) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327403610181) (lf 9150593972437638709312) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584194665) (lf 129755660517446) (lf 7584194665) (lf 7584194665))) (node (node (lf 1843393) (lf 963859941058854942) (lf 1843393) (lf 1843393)) (node (lf 2056383) (lf 7084369473998944649260) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 16643981390) (lf 2056413) (lf 2056413)) (node (lf 9298262528114529304756) (lf 1044913185855569934) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 90673421238059478307602444) (lf 112155421147203) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117111478853765) (lf 112161863598126) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 1130504672680280102) (lf 1990819) (lf 1990819)) (node (lf 8389599345) (lf 8781695104366632828964) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 8781713156148537688168) (lf 13356032135)) (node (lf 1080969475564880044) (lf 1008906378532012048) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 44535523106831) (lf 109963377180726) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016382146554406048989228) (lf 114360215797796) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5838921751) (lf 3375485) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 9150449838557864919070) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364884) (lf 13422411848) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057856721) (lf 130857453863016) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 125906229436549) (lf 900815593925050414) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548469) (lf 7822338316140471222316) (lf 1548469) (lf 1548469)) (node (lf 15101305037) (lf 9150593984532266614870) (lf 15101305037) (lf 15101305037)) (node (lf 1117028513516142774) (lf 8707691946493453205524) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 8707709976289488486540) (lf 1597518) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127007083520135) (lf 117659421818926) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443613413) (lf 1130533262130511942) (lf 16443613413) (lf 16443613413)) (node (lf 3449251) (lf 828759094365454384) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11610988677) (lf 3244369) (lf 11610988677) (lf 11610988677)) (node (lf 93089501971846011145191444) (lf 13422362640) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843434513) (lf 9298167919530025418806) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127590573) (lf 134151559610406) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5972877333) (lf 105564055535632) (lf 5972877333) (lf 5972877333)) (node (lf 4362543157) (lf 8265096195010743402526) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 963882476215320652) (lf 135804116066455) (lf 135804116066455)) (node (lf 16309182643) (lf 6789140486433576091660) (lf 16309182643) (lf 16309182643))) (node (node (lf 1035927981061849222) (lf 900819991971561526) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12819292319) (lf 9150548925446248644652) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 138554572243056) (lf 15101321431) (lf 15101321431)) (node (lf 8121131113) (lf 7674728322658879438870) (lf 8121131113) (lf 8121131113))) (node (node (lf 97318524510351) (lf 14362001475) (lf 97318524510351) (lf 97318524510351)) (node (lf 57730333745221) (lf 100067638165556) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 108861046964236) (lf 7986798631) (lf 7986798631)) (node (lf 3522841) (lf 8707908134668730171440) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 1107986671322464312) (lf 1204359)) (node (lf 8781505959233624260750) (lf 864777994168942608) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551710789) (lf 9298113875234985246772) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404873) (lf 82473304375316) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44533509398543) (lf 3490145) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857885867424759956) (lf 1135043453861691408) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430984) (lf 12885540928) (lf 131956429430984) (lf 131956429430984)) (node (lf 131407344877742) (lf 135252279214136) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10551960982613777399822) (lf 1335312) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516139) (lf 7084333445201925619756) (lf 516139) (lf 516139)) (node (lf 6510288969) (lf 1080981565829988430) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028021) (lf 8781442890692871716878) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745452171) (lf 13087801408) (lf 11745452171) (lf 11745452171)) (node (lf 1728707) (lf 864786791201767470) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1130481581190922252) (lf 1925349) (lf 1925349)) (node (lf 2072827) (lf 8560081973902582349860) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 1107999865461997648) (lf 13221666949)) (node (lf 62126769446957) (lf 1080959575597105168) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306960662733) (lf 7527136373262611120182) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 114359276273686) (lf 15906726059) (lf 15906726059))) (node (node (lf 12147925139) (lf 3539313) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669491) (lf 7822230222052832739358) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 9298239982621621616704) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194609) (lf 13959364688) (lf 7584194609) (lf 7584194609))) (node (node (lf 417827) (lf 1134996726899245086) (lf 417827) (lf 417827)) (node (lf 1126004373065187498) (lf 7527136367765052981292) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1728715) (lf 9150548947436481200212) (lf 1728715) (lf 1728715)) (node (lf 13798705064518622167126) (lf 6493929535256949604372) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 95119232770189) (lf 1080976071694614604) (lf 95119232770189) (lf 95119232770189)) (node (lf 8412670172896167502018) (lf 1080959575597367342) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 1130537658029604902) (lf 7852597349) (lf 7852597349)) (node (lf 8389533761) (lf 792724799788285990) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 11476770955) (lf 3293511) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 105558351282192) (lf 3691421747) (lf 3691421747)) (node (lf 100948774286038799349235726) (lf 963870381587415094) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873101) (lf 130852890460196) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782145171) (lf 3473789) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 8265042151815214858270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 9298113886230101524552) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587536) (lf 135255768875116) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1026919682161262724) (lf 1080959579020197934) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 2072765) (lf 1008900880974069804) (lf 2072765) (lf 2072765)) (node (lf 16980353237) (lf 131955757547606) (lf 16980353237) (lf 16980353237)) (node (lf 1112522164304265398) (lf 738672808166719510) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 26941189349415) (lf 1080980469741125716) (lf 26941189349415) (lf 26941189349415)) (node (lf 1035937878814244998) (lf 123156980039726) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 1130534363923857512) (lf 16443547813) (lf 16443547813)) (node (lf 3244303) (lf 8560172052492199690288) (lf 3244303) (lf 3244303)))) (node (node (node (lf 918828891447050372) (lf 3490133) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740197) (lf 131948912164880) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395921) (lf 131953610063926) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167084) (lf 108863462883376) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 153937533648916) (lf 112161125400592) (lf 153937533648916) (lf 153937533648916)) (node (lf 8120639541) (lf 116558836432926) (lf 8120639541) (lf 8120639541)) (node (lf 1108003719927611542) (lf 13690847308) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727597867093) (lf 8707691942095406694412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7046750245) (lf 1135014320695902262) (lf 7046750245) (lf 7046750245)) (node (lf 4362592305) (lf 9298167914032467279916) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 16845537300) (lf 1843297) (lf 1843297)) (node (lf 66528305946681) (lf 8560181045397803286550) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 131403519221927) (lf 15033720928) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107132035271) (lf 8855301945472603127860) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 129751768203276) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 882806687940509752) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335435) (lf 3162419) (lf 7674737355146901635140) (lf 1335435)) (node (lf 26941189365777) (lf 783720896249823248) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928551661581) (lf 9150548929844295155764) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 114359142055956) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10035389090457605750796) (lf 3195235) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1499191) (lf 774706002561171486) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 9298113881832055013440) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 127556503011396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14966579351) (lf 819744752982736926) (lf 14966579351) (lf 14966579351)) (node (lf 1007659) (lf 8855220876281263800364) (lf 1007659) (lf 1007659)) (node (lf 761939) (lf 1080987063388209230) (lf 761939) (lf 761939)) (node (lf 139104664461525) (lf 8560117990604973473806) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1417261) (lf 954873085252239432) (lf 1417261) (lf 1417261)) (node (lf 97926090784102505085681668) (lf 9150449847353957941294) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 1130533258238197772) (lf 1925351) (lf 1925351)) (node (lf 8389566573) (lf 8707691955289546227748) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 8781713142954398154832) (lf 2617434119)) (node (lf 7583703057) (lf 864790088797028368) (lf 7583703057) (lf 7583703057)) (node (lf 130305886822541) (lf 8265006136212335362102) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 130851950936086) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295408773) (lf 3309941) (lf 14295408773) (lf 14295408773)) (node (lf 101717107859607) (lf 98966650126366) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 138551351017536) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129454063665) (lf 134154378182736) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1466531) (lf 783720904101576748) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 8855301941074556616748) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 123159530176596) (lf 1810525) (lf 1810525)) (node (lf 136905775538391) (lf 8559964871516177481748) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 130304007577765) (lf 13691805772) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670172895966150788) (lf 8265096203806836424750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 1130534360165761072) (lf 7315693605) (lf 7315693605)) (node (lf 8120967233) (lf 8560118003799113007142) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 13624500363) (lf 3457357) (lf 13624500363) (lf 13624500363)) (node (lf 16308936883) (lf 1116998268757737488) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412365) (lf 12214452278) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307900154029) (lf 101166210285606) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145159) (lf 3277185) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 112160789856286) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 9150593976835685220424) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367650955440) (lf 7231763265011608305676) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88859811120685952352403462) (lf 13087653934) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 11543363628) (lf 4362592287) (lf 4362592287)) (node (lf 2072797) (lf 9150666047623862812768) (lf 2072797) (lf 2072797)) (node (lf 66528440393817) (lf 7305703369191469744150) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 61026184060943) (lf 1135023667417153620) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120453701) (lf 9298276001523035996206) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 78074720927756) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 936845485422542896) (lf 3457297) (lf 3457297)))) (node (node (node (lf 43433863553039) (lf 3424599) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702322573477) (lf 1008922871206674448) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843385361) (lf 9298059838636526469184) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007367613317292) (lf 129754184122416) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 253979) (lf 116559171977232) (lf 253979) (lf 253979)) (node (lf 106115288719541) (lf 9298122870339612098590) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603593) (lf 9150548943038434689100) (lf 48934106603593) (lf 48934106603593)) (node (lf 112434676557187077582389332) (lf 1107962482066653196) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3825606693) (lf 900825489529700416) (lf 3825606693) (lf 3825606693)) (node (lf 12953575601) (lf 136350985551916) (lf 12953575601) (lf 12953575601)) (node (lf 12986944728738600517712) (lf 16845766704) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66527500640313) (lf 9076734915458884042774) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 96218744414351) (lf 16107044931) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249747652) (lf 8265042163909842763828) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911015) (lf 90169483231246) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 891813887195267128) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 8560226100085774745656) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 16644595832) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302231115) (lf 8855355988668131672116) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 108861181181966) (lf 1908841) (lf 1908841))) (node (node (lf 783713206178758790) (lf 3473755) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 1135024762163740688) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 9298077853035035983936) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192090799) (lf 108863999754296) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1810573) (lf 123156241842192) (lf 1810573) (lf 1810573)) (node (lf 1116998273120780468) (lf 123155906297886) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 5973401673) (lf 9298239989218691383372) (lf 5973401673) (lf 5973401673)) (node (lf 136905641320661) (lf 675618015336906766) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1333122668064800806) (lf 1008913531800387648) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 565315) (lf 7084369475098456277038) (lf 565315) (lf 565315)) (node (lf 876645) (lf 16846028880) (lf 876645) (lf 876645)) (node (lf 136905708437736) (lf 6494001601647080685604) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 1071965570348023878) (lf 2483134469)) (node (lf 35737416622097) (lf 1080958476085461008) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306155323595) (lf 123157382692916) (lf 130306155323595) (lf 130306155323595)) (node (lf 1117020816129425608) (lf 135249863294996) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12013707411) (lf 3244397) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 7084333437505344225310) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309182611) (lf 9298122889031309770816) (lf 16309182611) (lf 16309182611)) (node (lf 7584211025) (lf 114362497499206) (lf 7584211025) (lf 7584211025))) (node (node (lf 1581215) (lf 86866653634590) (lf 1581215) (lf 1581215)) (node (lf 2056381) (lf 8855247897879028072492) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 1135039055815114830) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513076) (lf 936826793724870670) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 90673421238059478307651620) (lf 13422362691) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125907840344261) (lf 109962840309806) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 1130531059349127182) (lf 1925315) (lf 1925315)) (node (lf 1139548161054572732) (lf 1044925280483475492) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 1071986461069115480) (lf 13355835527)) (node (lf 132504104607917) (lf 1135006070465789968) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854107422429315212) (lf 7896107283534492270646) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 101166076067876) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2080563207) (lf 3449251) (lf 2080563207) (lf 2080563207)) (node (lf 135801968418967) (lf 7527136360068471586846) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470204565) (lf 1008916274136858696) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 16375513176) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88255274414894044026257412) (lf 11543273516) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581245) (lf 8855337969871575646252) (lf 1581245) (lf 1581245)) (node (lf 8389369941) (lf 136353669906516) (lf 8389369941) (lf 8389369941)) (node (lf 135805995245751) (lf 792714904183635988) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6936768500368374268044) (lf 131952334995534) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98531217821735768159698950) (lf 8855401021365870575662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 1130531062973005892) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 1044926379995103270) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11610988683) (lf 3539279) (lf 11610988683) (lf 11610988683)) (node (lf 1482805) (lf 1008916274136809488) (lf 1482805) (lf 1482805)) (node (lf 44535523123217) (lf 9150548930943806783542) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091565) (lf 127554489745446) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870386419851398) (lf 107214061027344) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362543159) (lf 1116979577060179998) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164759) (lf 9298276015816687157320) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662515) (lf 675616915825278988) (lf 16443662515) (lf 16443662515))) (node (node (lf 819750800901554310) (lf 1135014320561684532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575599) (lf 116559775957036) (lf 12953575599) (lf 12953575599)) (node (lf 6376054863) (lf 138553498501216) (lf 6376054863) (lf 6376054863)) (node (lf 66528440295513) (lf 7674674279463350894614) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 91277957943850287122169870) (lf 1135024764781297750) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57730333745223) (lf 8264961099116549947444) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 96766418878476) (lf 7449927751) (lf 7449927751)) (node (lf 3424537) (lf 1062946276331159600) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 1062950674377670712) (lf 1335429)) (node (lf 8781442908838841073806) (lf 774706000279355408) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1053954476615417994) (lf 12080234548) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8121032777) (lf 129751902421006) (lf 8121032777) (lf 8121032777))) (node (node (lf 95668115988614) (lf 3408225) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702322458773) (lf 1135030259721961488) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 1080969471202017344) (lf 123159329734856) (lf 123159329734856)) (node (lf 1080995317913796782) (lf 129754720993336) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551816850382935736334) (lf 136350381572112) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 136352328261812) (lf 9298275992726942973982) (lf 136352328261812) (lf 136352328261812)) (node (lf 5973385289) (lf 1008922871206674510) (lf 5973385289) (lf 5973385289)) (node (lf 134706483601589) (lf 6789194530728616263694) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11745468587) (lf 1135012670153392192) (lf 11745468587) (lf 11745468587)) (node (lf 1614019) (lf 8264961095818015064110) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 16846274670) (lf 942147) (lf 942147)) (node (lf 136905708339384) (lf 6789194542823244169252) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 9076897071433748742214) (lf 11074117765)) (node (lf 3288702993) (lf 918829986595848208) (lf 3288702993) (lf 3288702993)) (node (lf 130305886871693) (lf 136351522422836) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 101165136543766) (lf 7449976939) (lf 7449976939))) (node (node (lf 945853788350218387) (lf 3285391) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104730989123407757334) (lf 8855220868584682405918) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972254741) (lf 9298167925027583557696) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129722695761) (lf 130855172161606) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15033958558) (lf 963857187447791646) (lf 15033958558) (lf 15033958558)) (node (lf 1466539) (lf 8264961094718503436332) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 16912449614) (lf 1827027) (lf 1827027)) (node (lf 9298276040562678857908) (lf 1071934784022446094) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 97318390292645) (lf 954875276826345539) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377247941) (lf 954858784151945262) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 1130512369261789222) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8389599329) (lf 6789194543922755797030) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 891803995751956615) (lf 3162439) (lf 9076897090125446414440) (lf 891803995751956615)) (node (lf 131954281685166) (lf 1135007169977434128) (lf 131954281685166) (lf 131954281685166)) (node (lf 61028331806735) (lf 8265060179407863906358) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630434348) (lf 11006574628) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 47832447049751) (lf 3391869) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 9298023791147809767454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098995421161226388) (lf 7896161336625625464904) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507057856689) (lf 134155988795496) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 810742502000967812) (lf 900827139535339566) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16980091061) (lf 8265060173910305767468) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 123159664394326) (lf 16980386013) (lf 16980386013)) (node (lf 1117028513516011702) (lf 882786896731209748) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8707709974640019669132) (lf 963886881576763476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127008023044231) (lf 8855446057362144362542) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676933) (lf 1130534361642156102) (lf 15906676933) (lf 15906676933)) (node (lf 3482023) (lf 8560118009296671146032) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13758472325) (lf 3391829) (lf 13758472325) (lf 13758472325)) (node (lf 93091568025198314593337380) (lf 112155421147152) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395977) (lf 123157516910646) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 135251071254566) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5973155863) (lf 109962102112272) (lf 5973155863) (lf 5973155863)) (node (lf 4362543157) (lf 8855392005370522796062) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951430) (lf 1008918473160114252) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9224480056519836713138) (lf 6789194529629104635916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8486322024707295297670) (lf 100066497511478) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819226783) (lf 117659287601196) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 138555109113976) (lf 15101321375) (lf 15101321375)) (node (lf 8121131097) (lf 882787996242837526) (lf 8121131097) (lf 8121131097))) (node (node (lf 131403519221931) (lf 14362894422) (lf 131403519221931) (lf 131403519221931)) (node (lf 57730333810761) (lf 864790089736650804) (lf 57730333810761) (lf 57730333810761)) (node (lf 6912794663) (lf 114358605185036) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 8781695110963702595632) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 9003056044246666379320) (lf 1335431)) (node (lf 1450033) (lf 954849988058529808) (lf 1450033) (lf 1450033)) (node (lf 59928820162629) (lf 116560312827956) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915977) (lf 96766955749396) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44533509398541) (lf 3514795) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002839869819446395028) (lf 16643981328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898653896) (lf 8265096213702441074752) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1974385) (lf 108864805060676) (lf 1974385) (lf 1974385))) (node (node (lf 86441664369572064459407374) (lf 548880) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1007679) (lf 7822203208151649861676) (lf 1007679) (lf 1007679)) (node (lf 8120967257) (lf 1117010363385823310) (lf 8120967257) (lf 8120967257)) (node (lf 136905641205973) (lf 7305739393590442262542) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15772016811) (lf 918844286085726280) (lf 15772016811) (lf 15772016811)) (node (lf 1613893) (lf 7822284274044454305838) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1130494775330652172) (lf 1990885) (lf 1990885)) (node (lf 2056435) (lf 7231952429390097743908) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 8707908152260916215888) (lf 13221798021)) (node (lf 62125695672337) (lf 1116988373152940048) (lf 62125695672337) (lf 62125695672337)) (node (lf 130306155323533) (lf 864791189248278582) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 10067050518) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408787) (lf 3178869) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091751) (lf 8264952079822667284510) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632852) (lf 131954281152576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722499121) (lf 127557308317776) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1351843) (lf 10940039198) (lf 1351843) (lf 1351843)) (node (lf 4362575925) (lf 864785691690139692) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 117661971955796) (lf 2056403) (lf 2056403)) (node (lf 13798705064518622036022) (lf 6789077440436839301140) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 130303739125925) (lf 1135019269370642508) (lf 130303739125925) (lf 130303739125925)) (node (lf 7822338331541218279556) (lf 1116988373153202222) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 1130512369932877872) (lf 7047258181) (lf 7047258181)) (node (lf 8389402689) (lf 8560081975002093977638) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13624254603) (lf 3375437) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 954868679756480528) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465358) (lf 1008906378532208694) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873069) (lf 134151425392676) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985488007) (lf 3539325) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 109961766567966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 116561655005256) (lf 65426915254343) (lf 65426915254343)) (node (lf 1085498367919587504) (lf 134156391448686) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 8412526040113556504708) (lf 1080971124630487086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 1080958476085739564) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 9298276023513268551766) (lf 1810645) (lf 1810645)) (node (lf 2039929) (lf 9076536757075279380502) (lf 2039929) (lf 2039929))) (node (node (lf 26941189349391) (lf 1080980466318344259) (lf 26941189349391) (lf 26941189349391)) (node (lf 8486466154191170060422) (lf 9150666020136072118318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 1130538761970434152) (lf 15369543845) (lf 15369543845)) (node (lf 3375377) (lf 7674737344151785357360) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1171471) (lf 3539285) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 136347495546896) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418129) (lf 9298276005921082507318) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855504637150434525356) (lf 114361021104176) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1261056277933637652) (lf 112155286855696) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 532537) (lf 8265105202209998159902) (lf 532537) (lf 532537)) (node (lf 1108007568553853078) (lf 9298113888429124780108) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727597867061) (lf 891789697939456012) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3825606695) (lf 12215148598) (lf 3825606695) (lf 3825606695)) (node (lf 4362543153) (lf 123156845821996) (lf 4362543153) (lf 4362543153)) (node (lf 6510338137) (lf 16845553686) (lf 6510338137) (lf 6510338137)) (node (lf 8121032793) (lf 9002902903167637831702) (lf 8121032793) (lf 8121032793))) (node (node (lf 105015240155279) (lf 15033172035) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035269) (lf 9150449850652492824628) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 135249326424076) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 8560172056890246201400) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3375413) (lf 936857580050448454) (lf 1597579)) (node (lf 62125695688749) (lf 864785690750451728) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939109294114947140) (lf 117659824472116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 9932832788) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1225023082331250702) (lf 3228003) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 31339772796967) (lf 7822194193255813709854) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309199059) (lf 116561118134336) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946225) (lf 129755526299716) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12819095695) (lf 864780749256523806) (lf 12819095695) (lf 12819095695)) (node (lf 94905178124558540946620442) (lf 95669054717996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 1117015860944044110) (lf 778323) (lf 778323)) (node (lf 139104664461493) (lf 8781478919489890746382) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 26941055082509) (lf 1080973872671359048) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681079912863791333380) (lf 9298023799943902789678) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1130493675953225742) (lf 1990887) (lf 1990887)) (node (lf 114852565098911132447113276) (lf 9002839860469435924516) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 1062977062656868440) (lf 4764917767)) (node (lf 62126769446929) (lf 954862082686615568) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707854109071898132676) (lf 8855301946572114755638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 134150485868566) (lf 1941613) (lf 1941613))) (node (node (lf 14295670933) (lf 3162487) (lf 14295670933) (lf 14295670933)) (node (lf 135802102669479) (lf 7084369466302363254814) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 918844280381472840) (lf 117112149942421) (lf 117112149942421)) (node (lf 111225344864161882050265136) (lf 135253889826896) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1351717) (lf 864785697394393132) (lf 1351717) (lf 1351717)) (node (lf 8389107765) (lf 9150449846254446313516) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 9150666041026793046100) (lf 6510321749) (lf 6510321749)) (node (lf 136905775538359) (lf 738671708655091732) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 130304812916909) (lf 116559171977294) (lf 130304812916909) (lf 130304812916909)) (node (lf 1630279) (lf 8855392014166615818286) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1130512370469748792) (lf 7852564549) (lf 7852564549)) (node (lf 7584096321) (lf 8560172046994641551398) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 909820592747806859) (lf 3490125) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12282388627) (lf 1135012667535654928) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434573) (lf 8265096208204882935862) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091621) (lf 107763280150566) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 819742003734659206) (lf 89620801110032) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825655861) (lf 954849988058923038) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 123158724870216) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1085497268139327664) (lf 639588118806249484) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 100617059360903) (lf 864790095440904244) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309039) (lf 8265096202707324796972) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 9298240000213807661152) (lf 1826911) (lf 1826911)) (node (lf 66528440393785) (lf 7674638250666331865110) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 61026049810471) (lf 14228414548) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933166964805) (lf 136351119769646) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 81373255860236) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 8560226095687728234544) (lf 3490065) (lf 3490065)))) (node (node (node (lf 43433863667727) (lf 3539287) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573461) (lf 1117009263874179088) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192721) (lf 109964048269376) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 130853695766576) (lf 1957999) (lf 1957999))) (node (node (lf 1220749) (lf 116553870237712) (lf 1220749) (lf 1220749)) (node (lf 136901614297269) (lf 117658348077086) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882133) (lf 117661435084876) (lf 66526426882133) (lf 66526426882133)) (node (lf 112434676557187077582258228) (lf 6789068429939049660430) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 7046832165) (lf 105564055650368) (lf 7046832165) (lf 7046832165)) (node (lf 12953559225) (lf 138550008840236) (lf 12953559225) (lf 12953559225)) (node (lf 15101321425) (lf 12348489755) (lf 15101321425) (lf 15101321425)) (node (lf 136905775554793) (lf 1044917583902081046) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 131403384971431) (lf 16107724912) (lf 131403384971431) (lf 131403384971431)) (node (lf 127556839325892) (lf 8855337974269622157364) (lf 127556839325892) (lf 127556839325892)) (node (lf 16577781959) (lf 91268994875406) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 8781541992974418231352) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1106053) (lf 3375405) (lf 8781587028970692018232) (lf 1106053)) (node (lf 131404458745999) (lf 16912769148) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772262603) (lf 9298077846437966217268) (lf 15772262603) (lf 15772262603)) (node (lf 7047258185) (lf 114358739402766) (lf 7047258185) (lf 7047258185))) (node (node (lf 86871016292486) (lf 3539291) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702591025317) (lf 14362001424) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579145) (lf 112163071557696) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058031) (lf 114361557975096) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14832279693) (lf 123151745310736) (lf 14832279693) (lf 14832279693)) (node (lf 1116998273120780468) (lf 9150666011339979096094) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8120901719) (lf 131955086458956) (lf 8120901719) (lf 8120901719)) (node (lf 136905641320629) (lf 8781325797102559870990) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1333122668064800804) (lf 1080969474624847936) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 581699) (lf 7527091332868290822190) (lf 581699) (lf 581699)) (node (lf 942181) (lf 2056280) (lf 942181) (lf 942181)) (node (lf 1121531563521933496) (lf 6789149506826970382372) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 1098987168514900038) (lf 4630618117)) (node (lf 62126769446959) (lf 1135001672419213328) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082829) (lf 9298239976024551850036) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621465800) (lf 90170020102166) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 14161191059) (lf 3260781) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 7822203200455068467230) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8929188018558074372242) (lf 117660629778496) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584210993) (lf 13288276038) (lf 7584210993) (lf 7584210993))) (node (node (lf 1843359) (lf 107212987547678) (lf 1843359) (lf 1843359)) (node (lf 1564851) (lf 9297969755648862617644) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 16107044942) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618382004) (lf 8781587005880947834894) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 90673421184014633310388236) (lf 13423370312) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 112713432342661) (lf 8855355985369596788782) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 1130533258372415502) (lf 1925283) (lf 1925283)) (node (lf 1139548160517701820) (lf 1062939679261392932) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 1099008059235991640) (lf 11208417415)) (node (lf 105564995961004) (lf 12080021520) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707854109071898083468) (lf 8265042165009354391606) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792233005) (lf 107763145932836) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3691241495) (lf 3187075) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322663) (lf 864777995108745246) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364932) (lf 1080973869248528456) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192074417) (lf 16509747288) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99517413499013) (lf 13087637548) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980123837) (lf 9298059827641410191404) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 138552693194836) (lf 8389369933) (lf 8389369933)) (node (lf 135805189939383) (lf 7305739396888977145876) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8707709976289488486564) (lf 1335374) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 127008023060679) (lf 9150548926545760272430) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 1130537660042870852) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 1107976775717814310) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13758472331) (lf 3178833) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 1080973869248479248) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192783) (lf 117659958689846) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 129753513033766) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7896026205551422750854) (lf 107214463729680) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 466999) (lf 1134993975838097438) (lf 466999) (lf 466999)) (node (lf 135804653068487) (lf 136352864600136) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880275) (lf 9076473701182937939980) (lf 16577880275) (lf 16577880275))) (node (node (lf 1035927981531652258) (lf 12080930868) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575583) (lf 8265105209906579554348) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 9298276037806919712880) (lf 6376054815) (lf 6376054815)) (node (lf 66528440295481) (lf 828744800714293270) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 91277957943850287122137102) (lf 1135024766928781398) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933703852101) (lf 8855256909476329340980) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927719) (lf 101164465455116) (lf 7449927719) (lf 7449927719)) (node (lf 3473689) (lf 1071953475720118320) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597573) (lf 3506477) (lf 1071957873766629432) (lf 1597573)) (node (lf 8781505959783715651726) (lf 783713199668314128) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679437) (lf 8265096207105371308084) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820872) (lf 134149948997646) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 26939175854093) (lf 3440993) (lf 26939175854093) (lf 26939175854093)) (node (lf 6936804533563976614036) (lf 15033171984) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 131955422757064) (lf 1116998268757852224) (lf 131955422757064) (lf 131955422757064)) (node (lf 131957436268718) (lf 130854232637496) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10551960965571011592206) (lf 138549404860432) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499755) (lf 136350046027806) (lf 499755) (lf 499755)) (node (lf 8120901717) (lf 14227767374) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028069) (lf 7674638246268285353998) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11611234443) (lf 12886237248) (lf 11611234443) (lf 11611234443)) (node (lf 1630403) (lf 9297978763947629002798) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 16846323828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905574121656) (lf 7305703376888051138596) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 1044949469739286608) (lf 13221601413)) (node (lf 7583703085) (lf 95662746484752) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323589) (lf 138550545711156) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 107762206408726) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 9150368773764572102686) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610133) (lf 123158187999296) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695729) (lf 134153707094086) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 303139) (lf 1080953531370700830) (lf 303139) (lf 303139)) (node (lf 2056371) (lf 9297978762848117375020) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 8265105231896812109908) (lf 1827019) (lf 1827019)) (node (lf 2023543) (lf 1098956382189322254) (lf 2023543) (lf 2023543))) (node (node (lf 97318390292621) (lf 1008918473160097859) (lf 97318390292621) (lf 97318390292621)) (node (lf 117111747289221) (lf 963865983540903982) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1130531060959739942) (lf 1876069) (lf 1876069)) (node (lf 8389599297) (lf 7305703377987562766374) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1006739467) (lf 3211591) (lf 1006739467) (lf 1006739467)) (node (lf 131954281685164) (lf 12214255632) (lf 131954281685164) (lf 131954281685164)) (node (lf 43435743043599) (lf 112162400469046) (lf 43435743043599) (lf 43435743043599)) (node (lf 110016824881924623227781164) (lf 127554355527716) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 100615985488019) (lf 3416479) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 105563719991326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 8265096218100487585864) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057660081) (lf 135255500439656) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1026919682631049378) (lf 95668451000366) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1548461) (lf 8855355984270085161004) (lf 1548461) (lf 1548461)) (node (lf 1843421) (lf 9150666042126304673878) (lf 1843421) (lf 1843421)) (node (lf 9150697582724241866934) (lf 1044916484390453268) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8707709976289488437388) (lf 1008922871206674499) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1035945575462789314) (lf 9150593962542034059310) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 138004279394392) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 8707691961886615994416) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112711552835717) (lf 3424597) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 1080976068271767568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535388905489) (lf 9150666024534118629430) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 101166881374256) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5973155861) (lf 109955995164688) (lf 5973155861) (lf 5973155861)) (node (lf 466997) (lf 9150539910550412492830) (lf 466997) (lf 466997)) (node (lf 999917328870719638) (lf 1080976068271784012) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007157) (lf 7674638245168773726220) (lf 2007157) (lf 2007157))) (node (node (lf 3288653861) (lf 963870386754863158) (lf 3288653861) (lf 3288653861)) (node (lf 1581121) (lf 8855446056262632734764) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 16845471756) (lf 14967038111) (lf 14967038111)) (node (lf 66528306077785) (lf 7674737329858134196246) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 105015240155303) (lf 1135030259721961539) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455614661) (lf 7822284277342989189172) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 9395961868) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 8781713125362212110384) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 9076843020541638803512) (lf 1597575)) (node (lf 3288719405) (lf 1116979577059786768) (lf 3288719405) (lf 3288719405)) (node (lf 44535388872717) (lf 8265105214304626065460) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 101165002326036) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1225005488064806924) (lf 3539297) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 9002857884217955877012) (lf 16912449552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 8855392024062220468288) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 114362363281476) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546511) (lf 1597456) (lf 10671546511) (lf 10671546511)) (node (lf 417835) (lf 7895990184446622285868) (lf 417835) (lf 417835)) (node (lf 8120901705) (lf 1135024762163740750) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205941) (lf 7674674275065304383502) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15771984011) (lf 918844288233209928) (lf 15771984011) (lf 15771984011)) (node (lf 46734412161093) (lf 8265006131814288850990) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1130500272888872972) (lf 1876163) (lf 1876163)) (node (lf 2056427) (lf 828752497295687716) (lf 2056427) (lf 2056427)))) (node (node (node (lf 882795696851353733) (lf 3408193) (lf 8781695128555888640080) (lf 882795696851353733)) (node (lf 4362477585) (lf 1135002771930857488) (lf 4362477585) (lf 4362477585)) (node (lf 130306960629957) (lf 7822284278442500816950) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 127553416003606) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283283) (lf 3195253) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091735) (lf 9150395795362336374814) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974708232082422267924) (lf 9298276011418640646208) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584161873) (lf 129756331606096) (lf 7584161873) (lf 7584161873))) (node (node (lf 1368227) (lf 10603749406) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 7822284272944942678060) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 9150593983432754987092) (lf 2056395) (lf 2056395)) (node (lf 113038991888536552793096246) (lf 7674521155976508391444) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 130303739125901) (lf 13691543628) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412634141899923931268) (lf 1135002771931119662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 1130531061630828592) (lf 7852630117) (lf 7852630117)) (node (lf 8121098337) (lf 7674674288259443916838) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 11476787339) (lf 3391821) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 1008911876090232848) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 1080963973643878454) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 135250937036836) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118208171532423) (lf 3383707) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 918821190637289502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 117661166649416) (lf 48934106488855) (lf 48934106488855)) (node (lf 8892402629997261095088) (lf 135255903092846) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1368103) (lf 11678277678) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 1116987273641574444) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 136353804124246) (lf 16980353229) (lf 16980353229)) (node (lf 8121147509) (lf 747680007421476886) (lf 8121147509) (lf 8121147509))) (node (node (lf 26941189316623) (lf 1135023665269669972) (lf 26941189316623) (lf 26941189316623)) (node (lf 1035945575395639430) (lf 9298239972726016966702) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041038983332) (lf 1130534364192292972) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408145) (lf 891809489148756016) (lf 3408145) (lf 3408145)))) (node (node (node (lf 25840603766799) (lf 3359063) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025331) (lf 138546787237904) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192777) (lf 136351656640566) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368015970476) (lf 11811881008) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 153937533927446) (lf 112163272884240) (lf 153937533927446) (lf 153937533927446)) (node (lf 8120705081) (lf 8855401012569777553438) (lf 8120705081) (lf 8120705081)) (node (lf 9076798001593970114710) (lf 116561923440716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305913909) (lf 9076689873965052117004) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7046832167) (lf 12214362166) (lf 7046832167) (lf 7046832167)) (node (lf 11806208975238779568176) (lf 9150666019036560490540) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510321745) (lf 16845668388) (lf 6510321745) (lf 6510321745)) (node (lf 8121032761) (lf 936831191771381782) (lf 8121032761) (lf 8121032761))) (node (node (lf 131404458762415) (lf 15033983072) (lf 131404458762415) (lf 131404458762415)) (node (lf 1044949476249747652) (lf 9298023803242437673012) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577847527) (lf 81373390077966) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 9002893914660080746552) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 8560226107782356140102) (lf 1335443)) (node (lf 4362477615) (lf 900814488306286608) (lf 4362477615) (lf 4362477615)) (node (lf 100344237589254090412032012) (lf 8855446060660679245876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 129752305074196) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1225023082331250700) (lf 3211625) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 65424767508519) (lf 8264916051025648255006) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 8265105220901695832128) (lf 14295916691) (lf 14295916691)) (node (lf 7584211049) (lf 130855037943876) (lf 7584211049) (lf 7584211049))) (node (node (lf 14966579343) (lf 900827138461597726) (lf 14966579343) (lf 14966579343)) (node (lf 1564861) (lf 7084360466799689891884) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 1135030259721961550) (lf 778315) (lf 778315)) (node (lf 139104664330421) (lf 9002839848374808018958) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 59926672416805) (lf 1080973874818842696) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115941660810297348) (lf 105564793733166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1130494775464869902) (lf 1892547) (lf 1892547)) (node (lf 139104664527037) (lf 8560172045895129923620) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 1071984262045827160) (lf 4765048839)) (node (lf 106114751783085) (lf 1008905279020367888) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117504253868195217548) (lf 9150449851752004452406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478797) (lf 135249997512726) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 954862087049461892) (lf 3211639) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669463) (lf 8264961087021922041886) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319253) (lf 7822338331533634011208) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192107241) (lf 15570108504) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3557138469) (lf 900827139401121836) (lf 3557138469) (lf 3557138469)) (node (lf 8389107757) (lf 9298023798844391161900) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 9298239993616737894484) (lf 6510321741) (lf 6510321741)) (node (lf 136905775440087) (lf 9002749779680795328532) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 130304007577741) (lf 116553870327875) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834058006599) (lf 9150539919346505515054) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 138001058037816) (lf 7852564517) (lf 7852564517)) (node (lf 1729450434685173856) (lf 891803991590617126) (lf 1729450434685173856) (lf 1729450434685173856)))) (node (node (node (lf 1155085) (lf 3539277) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 12885426192) (lf 16308953267) (lf 16308953267)) (node (lf 44535523155985) (lf 9298113876334496874550) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057823949) (lf 108862791794726) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 963857191810515078) (lf 86865915133968) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655861) (lf 963857187447881758) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 9150666034429723279432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913395) (lf 8559928838321111941132) (lf 7986913395) (lf 7986913395))) (node (node (lf 127005875364007) (lf 900827139937992756) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309023) (lf 8855392013067104190508) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 131956428636256) (lf 6510338135) (lf 6510338135)) (node (lf 8121147497) (lf 792716003695263766) (lf 8121147497) (lf 8121147497))) (node (node (lf 61026049777679) (lf 14227767363) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259987013) (lf 138550143057966) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 82472767504396) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 8707800048277673082928) (lf 3522833) (lf 3522833)))) (node (node (node (lf 81605370723237347941498886) (lf 3359067) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103916265447589) (lf 1135023662652096528) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553901350691461298487368) (lf 918839882334961728) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856700463) (lf 134152230699056) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1548437) (lf 116561319460880) (lf 1548437) (lf 1548437)) (node (lf 136902151184567) (lf 8855446048566051340318) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973401685) (lf 8855446073854818779212) (lf 5973401685) (lf 5973401685)) (node (lf 112434528969722038816768052) (lf 6493929531958414721038) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7046897701) (lf 954868685058244672) (lf 7046897701) (lf 7046897701)) (node (lf 12953559217) (lf 8264952088618760306734) (lf 12953559217) (lf 12953559217)) (node (lf 15101305041) (lf 16845832248) (lf 15101305041) (lf 15101305041)) (node (lf 136905775554745) (lf 1098960780235833366) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 131403384971407) (lf 1135043458626453624) (lf 131403384971407) (lf 131403384971407)) (node (lf 127557309112518) (lf 9298059832039456702516) (lf 127557309112518) (lf 127557309112518)) (node (lf 16577781927) (lf 96766553096206) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 9002902921859335503928) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1138821) (lf 3391789) (lf 9076734934150581715000) (lf 1138821)) (node (lf 7010555477762724118670) (lf 16912449603) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 112162266251316) (lf 13758980235) (lf 13758980235)) (node (lf 8121098345) (lf 9530179598) (lf 8121098345) (lf 8121098345))) (node (node (lf 95667109314694) (lf 3318163) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025301) (lf 1080987063388209168) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353741) (lf 954868679756595264) (lf 132506252353741) (lf 132506252353741)) (node (lf 131957436268774) (lf 12348751928) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 120958896734348) (lf 131952334995472) (lf 120958896734348) (lf 120958896734348)) (node (lf 136351858475188) (lf 9298239963929923944478) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332287332425) (lf 136353133035596) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576213) (lf 6789140487533087719438) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1400875) (lf 1080969471201927232) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 819750794927980590) (lf 614467) (lf 614467)) (node (lf 942183) (lf 16846225512) (lf 942183) (lf 942183)) (node (lf 136905708437688) (lf 747687704002871332) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 9076843028238220197958) (lf 4630683653)) (node (lf 62125695688721) (lf 11543085072) (lf 62125695688721) (lf 62125695688721)) (node (lf 130305886871749) (lf 131953475846196) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117024664621449416) (lf 91269531746326) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 12013723795) (lf 3309933) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 7895990176750040891422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 8855446067257749012544) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 127556637229126) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 15101075615) (lf 954852741804097566) (lf 15101075615) (lf 15101075615)) (node (lf 1564843) (lf 98967589650476) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 1135043453861691470) (lf 1810635) (lf 1810635)) (node (lf 9150688575524852891828) (lf 9076734911060837531662) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 90673421238059478307651596) (lf 112161125417036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125908377215173) (lf 9150503890549486485550) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 1130504671606538262) (lf 1990851) (lf 1990851)) (node (lf 9335178535360133824700) (lf 1107975676206186532) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 1108019656671527000) (lf 13355901063)) (node (lf 131953275027628) (lf 864791188308672528) (lf 131953275027628) (lf 131953275027628)) (node (lf 61028331806791) (lf 9298059833138968330294) (lf 61028331806791) (lf 61028331806791)) (node (lf 110016824881924623630630988) (lf 108862657576996) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5838725143) (lf 3219847) (lf 5838725143) (lf 5838725143)) (node (lf 135802505322647) (lf 8855301933377975222302) (lf 135802505322647) (lf 135802505322647)) (node (lf 990909030104334484) (lf 1135017065582280776) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507191877809) (lf 129757942218856) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 125906229502117) (lf 864786796906020910) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 109962706092076) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 8855446079352376918102) (lf 15101305045) (lf 15101305045)) (node (lf 1117028513516142806) (lf 7674674278363839266836) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 8707655931444491223180) (lf 639043) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 118210990497927) (lf 9298122879135705120814) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 138001997561926) (lf 15638241445) (lf 15638241445)) (node (lf 3318163) (lf 7305739412282139934768) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112711552835723) (lf 3211601) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987297813) (lf 1135017065582231568) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412305) (lf 9150593966940080570422) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590605) (lf 130853024677926) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3825393685) (lf 107214597963792) (lf 3825393685) (lf 3825393685)) (node (lf 8120639543) (lf 10603839518) (lf 8120639543) (lf 8120639543)) (node (lf 122609976533143) (lf 138551887888456) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880243) (lf 6493992581253686394892) (lf 16577880243) (lf 16577880243))) (node (node (lf 1035923583015338118) (lf 864791194952532022) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12819292335) (lf 8855401020266358947884) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 136355548954736) (lf 6375989279) (lf 6375989279)) (node (lf 66528440164409) (lf 9076626829067826954262) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 97318524510375) (lf 14362632278) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729796874309) (lf 9150404814656219037748) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 107761535320076) (lf 7986798663) (lf 7986798663)) (node (lf 3490073) (lf 1107982273275953200) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3522861) (lf 1098979471933505592) (lf 1138823)) (node (lf 8781505959783715618958) (lf 819741997224149008) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388921869) (lf 8855392017465150701620) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803303) (lf 135249460641806) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 44531361898509) (lf 3473761) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 16107044880) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131956429430988) (lf 1135012667535769664) (lf 131956429430988) (lf 131956429430988)) (node (lf 131957436235950) (lf 134152767569976) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10551960982613777399830) (lf 138551552344080) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516147) (lf 138549069316126) (lf 516147) (lf 516147)) (node (lf 66526963769417) (lf 1008923970718318670) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104933028053) (lf 792711605648752654) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15772000427) (lf 12885450816) (lf 15772000427) (lf 15772000427)) (node (lf 1663171) (lf 100067235512366) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 16846340214) (lf 1892581) (lf 1892581)) (node (lf 1024123) (lf 792723700276658212) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 1071971067906162768) (lf 11074183301)) (node (lf 35737416605713) (lf 1008901980485435408) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724033677) (lf 7379562420672666271798) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 108861718052886) (lf 15906726091) (lf 15906726091))) (node (node (lf 5704687637) (lf 3482023) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957911) (lf 95668115193886) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 9150666030031676768320) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194641) (lf 135253218738246) (lf 7584194641) (lf 7584194641))) (node (node (lf 319523) (lf 1080971123556745246) (lf 319523) (lf 319523)) (node (lf 2056363) (lf 100067101294636) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 8855401042256591503444) (lf 2056415) (lf 2056415)) (node (lf 66528440148023) (lf 9003056021156922195982) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 130304007577771) (lf 1008918479804039244) (lf 130304007577771) (lf 130304007577771)) (node (lf 125908377182341) (lf 1008901980485697582) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315726437) (lf 1130533259983028262) (lf 7315726437) (lf 7315726437)) (node (lf 8389533793) (lf 7674638259462424887334) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 9597722763) (lf 3227975) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 918839882200645648) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 954863182198456374) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091627) (lf 129753378816036) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118208171532435) (lf 3441021) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 7822320294045380313118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653250196) (lf 9150539933640156676168) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 132506789224625) (lf 134156257230956) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1026915284114751620) (lf 107214061289518) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16980091053) (lf 112161729380396) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 9298239994716249522262) (lf 14832804045) (lf 14832804045)) (node (lf 1117028512710705334) (lf 7305649325995941199894) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1433647) (lf 1008922877850550356) (lf 1433647) (lf 1433647)) (node (lf 963880284776317062) (lf 9298167915131978907694) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547845) (lf 1130533264412213352) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 9002839867066505691184) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13758734477) (lf 3473749) (lf 13758734477) (lf 13758734477)) (node (lf 93091568025198314593222676) (lf 13690830864) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192781) (lf 9298239977124063477814) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 107763951239216) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 153935386165268) (lf 109964249595920) (lf 153935386165268) (lf 153935386165268)) (node (lf 8120639541) (lf 9298113863140357341214) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568553951382) (lf 1135019264605536332) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727597867123) (lf 792710506137124876) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3825524773) (lf 1116992774085738550) (lf 3825524773) (lf 3825524773)) (node (lf 4362592313) (lf 9150593961442522431532) (lf 4362592313) (lf 4362592313)) (node (lf 123160269340830) (lf 16845488142) (lf 123160269340830) (lf 123160269340830)) (node (lf 66528306077753) (lf 891795195497594902) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 97318524477583) (lf 15033172003) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147973) (lf 8265006135112823734324) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 127552744914956) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 7674728341350577111096) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3506479) (lf 9076897063737167347768) (lf 1204363)) (node (lf 35737416622125) (lf 10603446288) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162573) (lf 8855401024664405458996) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388489) (lf 107762072190996) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1225023080250851340) (lf 3162467) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002857885867424645268) (lf 7084324430306089467934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 9150539929242110165056) (lf 5839167571) (lf 5839167571)) (node (lf 7584211053) (lf 13154058308) (lf 7584211053) (lf 7584211053))) (node (node (lf 12819095703) (lf 783715955963707422) (lf 12819095703) (lf 12819095703)) (node (lf 1007667) (lf 8264925065921484406828) (lf 1007667) (lf 1007667)) (node (lf 778333) (lf 14362001486) (lf 778333) (lf 778333)) (node (lf 136905641074869) (lf 828740402667782158) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8633859947400709554314) (lf 109956397858883) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943860034904130) (lf 8855301942174068244526) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 1130531059214909452) (lf 1876131) (lf 1876131)) (node (lf 2072701) (lf 8560118002699601379364) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 9076843033735778336848) (lf 4764852231)) (node (lf 7583834161) (lf 11677319184) (lf 7583834161) (lf 7583834161)) (node (lf 121509793800333) (lf 7896071254737473241142) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 129752439291926) (lf 15772246187) (lf 15772246187))) (node (node (lf 12147925125) (lf 3277173) (lf 12147925125) (lf 12147925125)) (node (lf 135802505339063) (lf 9297969747952281223198) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400518164) (lf 136352327729216) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584161841) (lf 130855843250256) (lf 7584161841) (lf 7584161841))) (node (node (lf 1400995) (lf 13087522846) (lf 1400995) (lf 1400995)) (node (lf 8389140541) (lf 8265006130714777223212) (lf 8389140541) (lf 8389140541)) (node (lf 1126021967398977738) (lf 9298167936022699835476) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 13798705064517816729654) (lf 675621313871790100) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 97318390243469) (lf 13690830915) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412670170696942895236) (lf 11677581358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 1130533260654116912) (lf 7315693637) (lf 7315693637)) (node (lf 8121098305) (lf 828753596807315494) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 13624270987) (lf 3440973) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 1080969471201902608) (lf 12148170899) (lf 12148170899)) (node (lf 44535523156041) (lf 1135007169977630774) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639725) (lf 96768163708966) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782210711) (lf 3178881) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 8265060166213724373022) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 8855446071655795523656) (lf 65426915254295) (lf 65426915254295)) (node (lf 1085498367919390896) (lf 6051171644292049518604) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3691372583) (lf 11677491246) (lf 3691372583) (lf 3691372583)) (node (lf 4362592303) (lf 1135001672419491884) (lf 4362592303) (lf 4362592303)) (node (lf 1810637) (lf 138552827412566) (lf 1810637) (lf 1810637)) (node (lf 66528440393833) (lf 6789194535126662774806) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 61026184060967) (lf 1135023662652096579) (lf 61026184060967) (lf 61026184060967)) (node (lf 1646665) (lf 131953073193006) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1130537662727225452) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 9076689893756261417008) (lf 3440913) (lf 3440913)))) (node (node (node (lf 43432789811215) (lf 3408215) (lf 43432789811215) (lf 43432789811215)) (node (lf 99517816152213) (lf 638992) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750363153) (lf 138550679928886) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298226494919463764140) (lf 127555160834096) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 153937533927444) (lf 10939383824) (lf 153937533927444) (lf 153937533927444)) (node (lf 991289) (lf 9150548917749667250206) (lf 991289) (lf 991289)) (node (lf 53332287348821) (lf 8265105227498765598796) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329169461) (lf 8707800028486463782924) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7046897703) (lf 13087719478) (lf 7046897703) (lf 7046897703)) (node (lf 12953575609) (lf 131952938975276) (lf 12953575609) (lf 12953575609)) (node (lf 6510288977) (lf 16845684774) (lf 6510288977) (lf 6510288977)) (node (lf 8120901689) (lf 8560226081394077073430) (lf 8120901689) (lf 8120901689))) (node (node (lf 131403519221903) (lf 16107462768) (lf 131403519221903) (lf 131403519221903)) (node (lf 114362699792580) (lf 105565196386356) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040911047) (lf 82472901722126) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 7674737348549831868472) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597587) (lf 3424565) (lf 9076734941847163109446) (lf 1597587)) (node (lf 3288719377) (lf 954857684640038928) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114947084) (lf 9150593965840568942644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664621465828) (lf 130851816718356) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3422740499) (lf 3228009) (lf 3422740499) (lf 3422740499)) (node (lf 30239992635415) (lf 8855211861385427648542) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309215443) (lf 8855401031261475225664) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 134153572876356) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14966841503) (lf 918821190502998046) (lf 14966841503) (lf 14966841503)) (node (lf 1548467) (lf 7527082324569524437036) (lf 1548467) (lf 1548467)) (node (lf 1007711) (lf 15033172046) (lf 1007711) (lf 1007711)) (node (lf 134705544077493) (lf 7674737325460087685134) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 59926672416781) (lf 1117002671837872200) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115943859833552900) (lf 900815588220796974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 1130500273023090702) (lf 1892515) (lf 1892515)) (node (lf 1139548161054703836) (lf 891802892078989348) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 1099005860212703320) (lf 10134610055)) (node (lf 132503030849709) (lf 1080962874132037648) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707800064226900869260) (lf 9298023804341949300790) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930637) (lf 91270471270436) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 9150404802561591132190) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 8855355999663247949896) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107217) (lf 15838576728) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3020201989) (lf 1135014320024813612) (lf 3020201989) (lf 3020201989)) (node (lf 12953559221) (lf 105564659515436) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 131955623329876) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440055) (lf 747678907909849108) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 130304812884133) (lf 117658683621454) (lf 130304812884133) (lf 130304812884133)) (node (lf 98531217785703672605851654) (lf 116559910174766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 1130538758749208632) (lf 6778560549) (lf 6778560549)) (node (lf 1729450434685042752) (lf 936839987864404006) (lf 1729450434685042752) (lf 1729450434685042752)))) (node (node (node (lf 42332338626571) (lf 3359055) (lf 42332338626571) (lf 42332338626571)) (node (lf 16308920467) (lf 918844280247222288) (lf 16308920467) (lf 16308920467)) (node (lf 53331750412361) (lf 8265105215404137693238) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 114360350015526) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 963870386419851410) (lf 94568939094032) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 66524279136309) (lf 1008893184392675358) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 9298239987019668127816) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896691) (lf 6789077436038792790028) (lf 16577896691) (lf 16577896691))) (node (node (lf 127005338427527) (lf 1080962877555081268) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228243487) (lf 9150539918246993887276) (lf 4228243487) (lf 4228243487)) (node (lf 6510338127) (lf 9298276029010826690656) (lf 6510338127) (lf 6510338127)) (node (lf 8121147481) (lf 9076590800270807924758) (lf 8121147481) (lf 8121147481))) (node (node (lf 91276186993368266130636814) (lf 1008923977362178134) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933703852103) (lf 7084369478396991160372) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274535) (lf 90169349013516) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 8781587024572645507120) (lf 3375385) (lf 3375385)))) (node (node (node (lf 96217938911371) (lf 3391835) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447573) (lf 14227767312) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553310987325458780586000) (lf 7822338327135587500096) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13503521126143666995246) (lf 135251742343216) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1810581) (lf 117653516083216) (lf 1810581) (lf 1810581)) (node (lf 136902151184565) (lf 9150593953745941037086) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287348809) (lf 9298167931624653324364) (lf 53332287348809) (lf 53332287348809)) (node (lf 112434676557187076642734132) (lf 6789077437138304417806) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 7046897713) (lf 963875884313002048) (lf 7046897713) (lf 7046897713)) (node (lf 12953526449) (lf 9297969756748374245422) (lf 12953526449) (lf 12953526449)) (node (lf 123709958095056) (lf 16845930564) (lf 123709958095056) (lf 123709958095056)) (node (lf 136905775456441) (lf 9076843001849941131286) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 105015105872015) (lf 16644333688) (lf 105015105872015) (lf 105015105872015)) (node (lf 127557309112516) (lf 109963242962996) (lf 127557309112516) (lf 127557309112516)) (node (lf 15503777959) (lf 101164599672846) (lf 15503777959) (lf 15503777959)) (node (lf 3375401) (lf 9076689898154307928120) (lf 3375401) (lf 3375401)))))))
set_option maxRecDepth 524288 in
private def p37914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5920b4c13502d121ae466886aa25706f412644c1898244aa1cec383073944063189100a3270d2c1985191826a464243ac135057621d28c8c2b910e9463e0219084a29b453443541698bfa05a28c6c62f0a6d462e0da8330a107012484151898ada13d28abc4e522ad461e1c6804709d20f4a8c2c63d0df1460e2a784c8a303067c2db841922c145fe08a80dc905b2354416831aa2fb0dfc12651538be2454a8bdc349066145e636f8746a2ef170431686bd0ce545d62f1844f077d45ce09a8874899f1d0416844cb8996149426747d18e8213c21dbc38b076d01f603e87d1109d45c62f7861ea2df14c429684eaa2db0cac103516b8b86188a8b4c321040d456e1c5802d22b5459e15e80dea2cb0af4184516384fe09cc19851618c5619228afc75f1aa9457608a8084a28f451c428515b88720ed28acc437085214da8a9c5c522a5455e26f8536a20307a40d78055032d0b16371833085830b041628330918f1b2c30f489987de1882424c8c7113216323cec66f0ce61e7488047c78f8e212245dc8c5117522b62f883ef0b8a188a340c8510d02221c45651558b82187a8a9c3ef0c3905a615d8168a2a31af42f6868a8e6f1b7c3a4473383260cc22c3c7370b0e1cca8a7c5f321ad4536466888b0af1452e09a8168a2930e142f384d30781451e44387fca28b14b421d51438bea1d44279c5a10d2113c6278852b09e5425e0249096a2831264277468d8dbe173c2d542d387161a32168c2d1064a0b4a89fc5c30f02188a89ec72104b219e23e8c8bf0fa144ee004800501b51d3600280dc87a31b7c3be874c879b0e341e6429780860f42149c297063e0a4a43ac04910e944e62c687311132231c45e513787e6171430e513581c62fd419e8b1c81c70cdc19983351649037e071801101bd1cae099802b02951c9617b82f317e519e639585930e4919d633c85910ce944ce2418549088944c60d388d1101722bc4054c998de61bd464c480f907e203a897c18903c544b62e98152a25712ec29b51298dbe173c3914f2f856e0ac41984f2986ce0b2a78ecf291e393cb605080dc9e3b3c5c78c876d1e393ca679487790ede3cb2794cf290ee23cba893c7751e514496234847b08e633aa891c0a10179448605d8290a23f013c041474f809e01c23a5c74b0b361d3a7eecfdd1fbe1a547ed50ef86c643ba88ec38b0a8e15241dc482b918620aa88dc49b0dd522d646388b4a233013c0425117826e06340105115802616aa889c5eb077f0e141df5017a02e1dbc3b69010a02f405c3bc9046a2230e1401e83c0916f22ac45b510f84aa0cc23adc75b0eb24022521c1350bf216aa51dd10f14861bc451d510f8de61bd453e510d90962192868c01121a1442e0c58206a213233c436c8c310d9441e2d587930dca14da882c5ed0c3d2a066a38a8108ce34421cdc3830735212e462884aa1ff1e4c87f5103870616cc1f3839aa20306bc19850ff8dc214da87ec71d0f4543ee2388098a1f3153c1d0843ca1ef03e41ae80c5021d43d607c835f00f60442879c61b090a1b6a878c7190e0e16aa877c18b047a0832876c56501f2031c08684dd89ba43ae3e487eea1d335743d48d60a1cf32b46ae87b11ac51e962aa87a4a1cb00c41d950e3802e00442b68084a1c318cc20543d5808e0f5286fc0f721bb22343f1c8c30fc50f561c684e90bf60f5286dc5c5076143662e38620a1af04d415c8168897f12e425f8536a1ab04d42f98166a1a701540fc8082a1a3005c04250cf8a9a04aa866c25d0661432e2a78440a1931c5c3c450c7871a0fc42f883d2a06f0954166502d806202f2803d02d2002400c3b19006a05b431c8168767206d431e3bc87652061431624c853691730fbc85a47c78f8e22e2861c4e10a6d43061f690a8a17f174c01983b4a17b221c42450bb822a036c00b8082a173045404450b787e242d62f890a8a167028c198509d822a4272858c1ed03ce0cc2857c057010942b629b8323020d0f3e1c683cea15742141fd50a9871a0f42853c5f70bfe082284bc38d212d42965bc87ab16f5423e1b183808fd7423c3f550a3820e14a419850a188a2427e3e587f0a13b021484dc01701b542663168686a12f17fc1e850958bfa05a20b5c13502d5424e05380daa123028406d508f91aa2222846c0b901660082845c18b041942262a784c6a10f17ec842c38d07a9420e1c685ff07a9420609a85ff02d541fe2a484830879217e46a885e914722fc45148258a9210f23e7c7cf104921e63c887a49087231c42148758bfe05a2430c8d510e91f2e3e58860900f233440347c98f9221e283ec34120cd41ee42188c7113941e62fa8686a0ef062c10450758bde1872313c58f0e911896312858f0c4d41ce2cd85a10d0d41c62c785910d0d41be2fa8748a0db0b54835c32b042141a609b81390661419e0c581c88d1f1a3c532822f168541961908210a0c7101c29b50618f220d3c33687a6a0bf00fc04247db8f961f6404c47cd8f9a1f6a82ec26d106a2076466881ca0b70e3c1c88536a0b301b40a281caa0af09c444b4a1d84aa225e0c5834706611a3e118823b14391a362e783b681171a342cc868e81130224007808a907b1f3c41e47c58f8a225c2c64815915e2052408c8d51021415624c84c89197233446550539066414646a87ea8fe7224c3f9504f868e0712826c4050875) (ReplayFast.packedGroup 6 0x149427752af8082058a956c53506610bbe19c813d05de09ba955c5cd029d4aa637284a4a54f1b9c91d4817902e078a952c5cd02993d260578f48a5471e3c67348298f8620a415148178fe6205a950c15703bd4a7e0a685d10b9a1e9a94ec6450a8a1e6a94dc35110f14a56403881d25294a66187826ca52f100c20f5295834e0c5413652938e221e8a28dc51b09654a460ad8f28a51f197c32985aaa4ff0d3c93f528d84aa0a42945c52d08814a262e583b6a50f14c42205285869e4a0e2a587a282270d742b280cb0e5e044c153928190561fba93fc54b24d149f62e783b4a4f717e40b2527984b612740555277839249d60e192738b9a0542938c49909d949be2018452a4db02b4149526b80820082934c66310f1499e0239090a4cb427c22952638bea1d1a930c5fb0799497e19581c4a4bb1264262525b864e071292cc51d083d495e40f826ca4ab41c4929c5ed0c4149462e8814ca49f102c29b524d91a2216420f524ba17e491c0e3524989921314923c03111a94916017814aa4870bf431252418b8e053291fc047079d43ee03080750432044487d923d8fb21fc201cc039007a00ec71340399cba00e471748998b8a22628c9c7270e4209548c9523b8146098291cc043235946fe25791be918701044614437805a10dc1da52378056053a90ec5d3243944de3619136a42f00bc90b52358dc60982919c5d3006647ba918c167143a452a917c02d076548b62e98033077148ae02990e0a45309842c98150a44f065c1985225814a1292911c5a10b221c9a910c02f051647f290fc28502a1487601983b6a4370fb4448515d807e457290cc5c507e6224285dc0312175224601688909063107c42c8830a407171490152178b8e485614181509173012445c5213808e42d2903c5f1240d48462028638a41f17c4310520d84aa0b3a905c115007e4462904c0432169481e1f88296a40b01148f8520387de0ed2900c5ff02cd47fe259886d10f947f62e88150a3f709541b382cea3f3148c27751f78b1e42a28fac34720cd47ce2e3814e878313541ef83c0a3e317cc2e391efa296059c0a88a1d029d47b62e98150a3d70c9c0e451e98ba6053a7a9c1b7029d111600b80bc887f10fc29384449187080c4614f519ea213547a951e78e0216aa8bac1b510cf18c47d0486586c20e022c0c025082a120443388651086212c2c0407d806e45d40ec807ca3cb095414651e384ba446a8f0c1930b55477e19f828e8e6b135c39a51dd8e2e1c541dc51db89860ee28ecc5990cdd3e8602881969e9f3e847a751d58a2647528ebc717098947562808d4ca3a717b42e086bd0c3d47468678106950315c423d8a80a39f06f436851cd8a9215fa8e5c54b0f3d47262bb8e48a38f16bc355860ca38b17dc84251c38a9210ea8e0c0b501553e0e0128f82a37f16ec1ce51bd863a0b528dbc5c50769460612a828e9f4f17bc3bf86229ea713647d34f519ea2134c7a9510384ae02aa87ec52b0afd3e5e2f7877b22f13e1612d80aa918f231c7cb8f8502ea3e2a7d0c4d509ae3e8285dc4c305a54276203805aa0db0d9c8364581873616041df4f918bba0efa7c4c5c10c393e0e20a910291b31e3436f878a91ab172c1da48cd86ce0b32463c8c71f2205cc7c448c782ee05fc7c148c583e2230e2fc8166918317fc1e948bf8be20f4a3cec5c90f3922be2fa9198915700fc85d489b807e4272449c7950a6d22461c591b6910f1a6c8c048858b82231a346c38b0d191d6e3ab875a907f1e4487e410b81f2042a088c0f902211e6e3c7879a828704b40a1439787060e5a1ccc38307310e7e1c1839e822703e4089410f81f2043a086c0f902190566097815887830e141e043c3870a0f0a3fac83f0fe91fa641f87e88fbb20fc3ee488391262242438c89310e1216e449885a8fcf224c3f34851910e214242cc8af10b1200e45788028fb322bc3ec481f9186207a400c8c31001206646688188f8723343e14855919a2152417c8d5105d209e46a8826910322ac46c487f91562302434c8bf10d1094e462825280072314001458d91361632290c8850a4121f644085209063220c290482f90fa148240cc87f0a410c6e418831a8f8720bc18d42539032094a001c7c3000546ee2f5803d08920efa8dcc5f7079945d601b9174852f0e3414b512d826644b288dc7932235444e01e9112a1c30e3c87047a58f221e9287ac56721e943961c590e4a1b70e2c86d50d7808a435a86cc5f321b1434e02090d28dd71e4c3754197826e065a0b3c13502cd059609a816488170e3c20541538266054a0a8c13302a10536099814c829f04cc0a74163826a058a1d9c38b07650ee61c583b88c731e5431c47a38f221e8a3d0c7910f411e7e3c8879e87a70e341e9426182720982252c3910949052e099814a8f4f1e443d343b587160ed21d8c38b076142560229094a30f17ec8c3514f808a453a880c137220142060249080a17f0e2c85f50618aaa41828dbc42f076946d619583270599073624c84ea838f071c19081cca3671d043c451b18d2a18328d7c5fb215146b62fb90a8a35718b433751a9821204aa8d3c2c7022e036a8adc5cb22b546961258897049928761b38a1ca3471a8430651a186d604aa8cfc407088146761b48308a3370ab419851998dbe1d428cbc72d0f09425609a82c92129465609a82bb0bfa)) (q (ReplayFast.packedGroup 6 0x1f8c96180f5015a03240838c6b036e4792409c61b0f1518ce0c485430cf618cc68f807903c6204c43588cb0962405c1c98d01090a10ea9bcc9f513e24d7c9bd51318c3632b419b89f513e20b5c17d8c6b046a0d549a88835107220dc46587d90fc603d40648d4b226218ec9bf87830e721cf49bc537f8dda1c5c3cd85431a714d9e31d89f513e2194c32f86651a0215143cd86ed0f061ce439e85aaa26332b419b82fb18d60d549a888390fb220cc4138811046a0b5c30d91310f061cb439c873d054944c6656833705f631ac1aa935110721f649b342a98c3632b419b89f513e20aa4188835706e20d545e88c6b05f61e343c586ed0e2e1c54382873f1a724d7c2d5854326f6194c328863b16e634043cd806122614dbe22a848526dd4df64f889f526be08fc329818b0b5617f468f820b0412158c039836b02222c0a9bdc6d30da208fc22a848516e64dbe6808d1f00c21914201924c8553186c656833713ea27c49b7878d0f060b5c17d93510e5a31ac4198839106e08d48288811104e1f643f182a91a961ce439e82a526f34bdc68093790cbe4dda9bcc9f513e24bdc68085ab0ca64dde5b98061013a4db622e8d1e854b4db45e88157054a0c549b9d36303bd4db630d89f513e24db42d5937316e64dc61a39370a6e7186c9b993770da2115424292d500c234029bbcd1f0d8e4dd4680845d26d54dd61d183fea6e7186c87986db1a0211549b55371847e051c1d4c18b03890aa69a480c909fa2c0c15382a901de34e41278157015a13245e884cb0a660dac1d483a7112e053c1a48294a6df186c656833713ea27c437687170e2a1c1469c84fd0a86352c9aa8833106a20e440888cb0fb21e6c31d93670f161cf43a085ab18d64da49b68bd126de1b4422a8d1f00f2026a9b7c67b1a3e01e40ab81e4a6db1a0c0c986d30da2484411f84551a022dcc9b5c06125a94da64fa89f10426088c369935f17a14d9e1a487050e2a186c4fa89f1195a0a1c083823500ba025404e84550da24d7c9b2cbd126c701e468f535f8d061a142d5535593ea27c49a8878b0e7a1d042d58c6b05c60dd49ab821304462dcc5e886530d061b4a9a8c2d7261708d41ba52d38aae4b4a87dc35f21f516061ec8580a5f7154c9af52e38e2e4c2a94ec5cf26a949ae2a99350a36317648d85109867644228bfc45925c50f062b292fa807700ec1e04253807e45fa098c13104a546fe1a5926a913317c444c4027804e46fa80bc33d253922162e381508ecb17cc4424763a02e1d5c3b28763201d054e2e68152a67f09ec99f51db8b9e476a8f4c03323d14ae61a292b8a58b156496248c180922302896c03322594d8685f915b03854d7e99085cd02a24d7605c8106a617095405d930aa6b71cec39f92f6a6b31524243857ea6af0cd41178374a6ab0ec4967c557259d4d4e2fd84df07a54d4605d934f8e2e13229a6c529020d137626e810ea697044491e809aa6931594063810ea68f100c2a08520a4d71c443d0404f84120834027926aa4bf0d1c92f828ea68b134c781525981321f4c3ea905110aa496408853438cda1e9221ac57102550a6e14d81de82a700ac0e081528557109c21a853685530aac18782a88cff18ac33f53418ace4284086533f814648d28edc03123b546c62d791b0a67b37ec6fe81751c114cee6fd816d1bf12afe06380c9157d4c263169308a6730014854533787420ffa99ac42d0cdd4cce1f8920ea66317042f892fc93130dcc4c4532f8082446288ac01522294c0e1f99302a65b0fb4981532b87da4ca621690bea64f0bec06f532180564c828afc4d322bd4c96019931ca6471a8c69253218b9a07040a751718efe45c298fc6cb0b8219ca907c6cb0b82483a98ec1b92555487e2e8921ea63707dc04453198086021283dc60d20f63e0a98bca8d262b29743dc8a92a4030124900531386ea202c41c53118b821882929c6c324a52b76553807915b94c3e0bd8e48a21302bc88451518c5a4542986c62d0bda1af43434a318e021e8a112ca31044a286c10d8a56844b085c1128a2294632864518823114514c2e17d8290841f00bc10749018bda1a1a47ec90109ee23f2984c5f70d0d01f62d08676809b0134046844f00f94c1e3168a42a60b0e2c1c683faa607172c21683b4a6031c3c3d152ff8b3219da97ec6c90c4142f6361848c914f229c85e839aa5f7031c086483f8aa20d2c41f52338bfe012491952f981760c0297bc6510cba16aa97ac5cb0b921312979c56d0e82035c27752f186a2156496288790e024b82977c7950c6614da976c137026a081a975c0cf01aa0082974c4850cc2155424c83a125a2131482690f0a5cf1264263420f8516083a972c19104194b8e29e9296a5c3196c32785aaa5bf1c2438d85aaa5bb157465252db8b36163c39352d987fe0fdc2f89084a5af1f7444a52d584560272969c107217610fa968c611078a0fd2967c5cf21760edc186c06b020d06a6298852d09dd06960d4830d03494b362b08acca597124421f52c98aa61c3c96251098a861bdc3cd910925854b1e317840aa58b0d443d152c3892e13f4259522ba45614da926c545249a4a7294dc55925354b0619a82172581083e2e881528417083c193820aa58306240d352bf8cc210ea95ec5c702a54aee42c87f0a573152c43c52b78bfa059295ac4a101554ace1a28878a563) (q (ReplayFast.packedGroup 6 0x162432453f5846a0cdc17993f506ea1eb41ab8bcca7eb4fd441c87d904c603fc11a87ad19b250d468d5439800a058a95bd2b72102058c02284f0a753098c07f93a9046a0cdc179837510721f645e88cdb286f347ca1ac0792867118c04d542d84aa500c50e8793285950c60ef83150545507e03b8567269535666ac941e98d32f3c58088d318d150be12b80a105195066a0c8c68a7034e04198464d8696506a325c663237d160e32685830c9550b612a8a1d06ce1e54898542b8bea1d421b7c34706de0a32a14c7112589509e02e8061020e155c67f54258cca071a9cac46928454496892939508ba3462a11d39300ee1f6a92cc4730a82496262dc6632535147e87a8d1e853f414403a829f0a3e04425dccbb902ae316aa10c7b71ab9507e6af87b71ab5507619381caa83719843d2541982ae2f3aa0bc3592725505684b84f0a82720cc82893931a3d504621986d2a81f14942988442a803118ca00540d82724f2aa05c52325155026192828ca79f4f3c090540788aa026aa02c795031e0cc2a01c347028e1c54147429f81f24144408829f1059500617093ff86ea4ef404d53fd80de4f0a9fdc6bf03891f6e3ed87f0a7f302649fbc7cd10194fd63d68bcca7c74f8c1ba53f386be04429f8c257112d4f6604093d8994f329c3d48ca8861b02dc18653ef85ca055c78592af1f554d9e03a835f26cd4fb624286650da1447e88f80050e9d3f3e1a3828f046a06ac0d98fcd0f323f3a9c0c34703624e02915c10300de48aa9f5c04502cd4fa63908290a7cf02c405b8020a7cb159c87b53e3a0a6042a890c34922414e1e2a28645270d4f860c593baa6df19ac9b753df86560c848f053dd88d2026a9edc32b06420a3a9ecc07f00414f5e1fe842d07f5317e62f80c715794f5612c86eaa7a70a3c14893d1805e053a9e7c07301354f361ff93bf07714f2e12b8020a7931c543c253c7868e225c83482590b55205e87a835f102d0a7e0ef829f02154f1642a87d4a787155c08353c1a6420a529dfc005210a0ff29dec7cd10754eee10493ad04194ee62028407032d4ede0c88210a76b00b41ff51e1a0d2478419853b3844608bc58b53b1805647ca9d4c35727514ebe3ec809aa75b01048a553ab8c361b629d4c35517154e9e88a85ab0036021a9d2c25906614e8e065810aa7430cc4834818f0b554e461a39390a73f4e7c5d7807715514e7e03a807915bd4e7682d9116a737414c1ba5399805a0ee29cbc01701c11b9637285aaa0af062c1a3905703854e560378cfca72701dc2b38110a6f7153c9bd5391838a4e3e13883309ab31eb43d88d58a71b02ec083538b81f60a529c4c07908ba026a9c3c061270b117494b537f89361312467c645119d4de60308098a6ef063c90853678aca04429a8c34d00de0722469c075018a042a152c83306e903fe61182a51ac632b43d690e71ac2186c9a880ff11a61e329aac36906614aae148828f016e4aaa469cd630a524d9c5b9822f0c760cdc9bf88d111a6202c41e85571a0201840d3831126a94d9e30d93670f1a18ec19b937f11a620f4401c2350c670bcc1ba40ff9ac60a948738cad0f5a35849a88d610aae0d24680863316e61914030880326ee0b8c635825501fe0a429bbc1031de1200e30d83370dda1c54382937f26f223445e8880b258118ce11a8d610c3614a419b936705e60dd441c880326e61bb438a870526f22f4431980ff18d60d240ab818102764e1414653738c361e32319c529143a2f442a98d390a4e35843c5871513ea27c4396874110da352c0c784fd0c6618e29b4c18f0c714d1e3fa9346a6cf0d5c1aa8bd1143a31aa9a8ccad066e0b5c17d8c6b046a0d549a88835107220dc46587d90fc64da419b85530aae34e468093770c364dcc07a80c926cd4dce27e9367a6ce352a9b4ccad066e0bec635835526a220e440187d9106a232c4198811046a0b5c9b98cad046a155c680937706924da45e88157030204ec9c280ff05294e16195810303954dce17d8c6b0c361bb438a8705050a0a049bf937917a2055c2ab8d010c8a2dcc08181cb030e4dca152cd63195a0a949c1c7ad1ac13d4e0158f52a6fb032c2b2810ea6f70d1c05d806f020d4db605d936ca09f062c827536f874617529b6c3a109954da611f91f500ba01bc04e936d1a0144c62d5886d02ba0b321b7c32b03950aa60e381cb0316092a152cd63195a439c154913106de0a928bdc7e301e921b639d873f0b550dc6171930a86df18ec30d833713ea27c43c6878b26fe2344405886d06220d5c1b8836f06aa2f447e48c6b047e4d6c5b98d01119f01840d3486d866e18ec30d878d26fe234c41e88d10fb2233c43688c920a21c5c69c85430e0a1c54376878b22f62dcc9aac2f326ad45ee30d89f513e20d1c32985ab0bf61cf46a5849726fa12cc2588bd1015a0e4c111810707ea017422a809c854b0aa4898861b054a1e3242dc85b101918ce3ca8255092e18d468f807921da2c0c1b4917a854b32b489888130c360cdc4fa89f10dda1c5c38a87051a724da49bc854317a20d5c1528b7303124dbc368867b0bea16ac31984971a3e352c03c935503c6204441942a5995a2f441ab872d26f61d0439e8c6b0c364da49aa82e3106620e440888270fb20a929bdccad06ae186c9b4937b1a954e0607d828ca6f70d1c65682f306ea3f2441a883710d6) (ReplayFast.packedGroup 6 0x9541b0851f0fe220540ef8155059a517c36f87210e821cfc68085570ca2041c88a8f2c91a301d40c482192922234c32487ed0fe20cf446588150f36077c2a18bb8900b01d40c482192922358c19e81a7100a202c82888d10222145c3cd52cf890a4b3a634d3b906610a7e0918b03053e52940308bd1031252bc1a4812329220174098807525a631a412a83610a3e1fc43ec881503be078c0aa867b059a1b7c3909407291d31a603a949111a61fc43f78815105631a463552d380ea0d24091949125a609541b0851f0fe21f6440a81df03c6055433d82cd0ef650c6a0386d0a5a701d446987f10fde1f6440a882b03c619eca0c92d30c361214368541998d2312a469c8d318d54b4ea0392d298d303140ab82e528610a7e14f821317a2048c58180752962147a324cb0118d25064324429f97a20d24091838106c2358c04f8b73067a2c0c04f949116e6062410c8075053e1f4c04a54b598962b5c03a93eea967219c19854b1a47a0252a57c09f051552b61118219166d496603a9258a95700fc06d54a98ada0482a53c2e501dd529604f8b72a9471b143c654a1a84232b2a4fc54f0875527631a8330a937091c1c054998ada035c09048178cfa205a14fc29f18d5525e2fe8748a92b089c10c8b6c85371fb43f887c3102a0a6a7d9c17d1f65524e12a945f289a0b3aa48c35f1605523e2e485c30da1523672c8e3f02fa398aa45c5330a52131a145c21f04562c5a04fc09f05164b12a37c50d01ed0a2e04f828b0e2251bca10d4211ac10a2e1458caca913117403c8098a90f17f43c254858e5e520e24b84dd8aca1372a38d4711ced4e7608c80d3019a4e72a40c35d2695227e451889ea8ff057c1084161a5be00840b080d328bd51f617982f7195151ee1b4812aa8f308d410f8b94a8eb070408354738cc651ae92d8380a3171e441a3929b0ab24b1414382752316041a145c28b28d60d1c04f947328ea06d42ac92c528ef0a1c0835475813e1e441a3833104ea4b12a2dc34704e2516aa39d29b013d51c672081711cad51be62d809ea8d70ddc145c3470516515e1b1823d07011fde1a381450fed51562ce85a30d0d09ee1a393430f2209eaa27cdff1bca023c742428b8516090c04f8791068e4d0c1bc827b8ab24b1494d8657037a1e7413d810685170d1c1458365070151262fc8688a75315b406a812085170d1c1c08361013e4a6c3318c6b17a20a2c0ab82e527523eaaa22c5f30c3d510e2f78786a7bb003c0b153a9813e059493d92af0be64ea41459444a753198c3694bcb8bde51243a4428b843e08e45e5409f8516027c1b191a09e1345ec3f7409f813e3c2465650a38112016a784c28b06ee0a2c1b08f0921464abc0b1804506c20d949d48b8b157a01d49c653a9a7524e7c9c653a9a89e2aa29c6c21f1bf9449624f87390e0a4f52784c28b06c20d9463590a3224a2c0c5e8815700ea087c784512585160d9404450a386f20a2a82bc49709b90a2e14594429f9f01dc9ee428b8516062c1a3823d28ae51540918fcf224a17e40af90ef2232070c8519056a24b0be417f8135047a062c1a3914b277600549d4848f28d64e340a381c50386474c892946d9c923acc0bd8e72a8d71e543169390a8d3340422e82e51d094e369c68a42a8cf0f747515457851608f483b8d6328aa0bfca2b90e8a8bf09541655455851608f4a2a545793ea27c49d4428b813e0a2ca2b945f195a518e17c8163008a518c5e88c6b1606087ca32c0c51c51518e0b18045255e04842b68bd118d6352c10f9461819238a2a2fc09f195a515c17c8c6b05162f44a2ec21f02ae395aa2dc1b30661516673e87991cf1515e04f8cad051651561a38380a8a735e46be817f1b0d513e17280c51c5551169cf8dfca88337f46f1808f1ce550fe06282e71e1622ac7ab5365849e1f0a9a6c32b03850a2e04f828b06fe32b2851c28326990a2e6b194430486511409a936504aa0a2c16785fd02ce005485153819bf237fc0be8e08a14709541a3940521d20954a20428ba886358c12190e926ca0954a279445008a0b2486a8167287e167409a83470f0a0224145942f2702445ca29428b868e06dc0d5828b21451f963ec87e4a8a70084a28c3310a6a016aa27c123288551362fe804102cd4d96a2292af26ca31ac1728dfea897129429b5445a886090c6b1944521d209541668347280a500c4f889f510d951262c9861ea88b51145e854478f323a3aa22d43d18d509de13b83309c1b38343cc8e0aa887027c6565441a80621b2a1fc347028a02dc146543d82ae0b9472c538180d24e02a1dc14724bd50d643587e0a7eb057410453a99af61a0c342935f271b1e4c9e35381868e03ec03193cb05193f8e7f28fe10d2a3f8a04fc36d013e439a9b8c50b01ed3f3e1a393fd00de0a0c0e1489786d6225a6bdc65f26e1027e11a82f3013e08fc0c5826301fe336c7368d7902560dac9c88d1f0cca118c3fcc48b1ce51fde03481c28c931fc403a881503bd162603c8d1c86df1d0406b82ce835f0314153409f813e358a0a1c5150a1634d2098c5532719027e9d4823504c603fc9fa8bd105e60d1c1ab825505f64b8c14c83370f1e1a4c0cc826306ea20d441b87e31afa39b46bd812b06d20cc49c081871f9e06ac0d7836f1bca1f0c94e8e431d1602b40118e810b7203bc0a18419013e1fdc3fc81311146)))) (q (q (ReplayFast.packedGroup 6 0x27c64e8b73067a347c4f8812b06f6084c13182e524da01cc08a87f906aa03fca008cda8ff34bb43fc526d993a0b9468f809f16e60dec1a4812b0426098ca3080bf24da340465680ff0aae0d5466d935708c620e441b87d90fc60274a53943f80ba50fa936c06108ba49b496a546183c60dac090856d1a964bb60648e2aa4db1f543eb880711961f8c4029017294e04ec376926c993b048c64e4cfd8fb24b5264ec37b18d62c0c109833f03c609044d78afda97a347a4d7cafd1a320d740628d590ace01dc3f7948129761f8c22e805d294e521c67e4983a1d2358a1bdd2ed06f60be417d85888863172433b437b86f610c42c448d1815a4dc2218cd63086231aa3fcc8d1191110c6976837b0256027ca4d834905ae078c1318b731a3e1fe405f89f5195a03fc66d843106aa118c9ab94591ce620dc24584330fc604c407a850b1a7110c6873836b069209d438a87050e6652b421847f9813e526ca308d1f013e27c4a4d81e304c627d407f8cdb1a96118c4d787f891a3027ca4d81e306d6260c64e856d024201cc4d78c81270e4f1446849af86d615b4090808100fe0c344d7802101624ad2a5fc799034d52f62b3807708d2520262fcc5f0192031457954878aae50fe056810686f7358c976837b05fe048ca43943f1ac252f402e81311a721bc473e543fa5da0dec0919487013e2dcc143943f297b31ac581835d018a52ec03b8d1ea9770254a5cd23d021552ce3f187eea94b1264844c3a12111521e11594a4a5db4d8ca4381e3013e04aca5992ed04aa034c1b38349052202dc05880fb296e16549e954b780424f640c89450a9674bb44fa825506920d9c39994310b114bb61b3813525da0454a2f40d381a64a42a4dc23504562cda66bc46319ad521ea43936321cd525605f94a8935f095c1968139081a0c344d793d8a90f526c9b194b7290e16240f182592966078c12c8139295e4d7a0a4c0b702920a4aa43d4b726c6526c19594950b12078c1049487277552de9b1858903c6526c12c8715295a526c1959363025652544fa81e3013e10c42cc93baa90f183ca4354b5808a082aa4dd36329361622a59c5952959526e04f949b06924f4ca57c6150f19526e0f187150e0a526ca56c9f113ea4d7aa4dd3630256078c1a494950e66027c4fa8431a9261c1438a83490b56183c36986d90cee10cc218830d020e02c49ec92e50416057c0105495a6c646840f15493826e04d4104548f841206440424eeb9f9a3e2c0d08eeaa8ef0d2409880bb26a94a0694082a2a65f08349978208a8df02149765463851a4b040a7543f80ba018408385571a0150de2e68670a863095438a870522611cce3ca8732a84f12642a783a1098950662cc8670a80f034c0668020a74b32ac0228206a6c7078c862c33f211d35661ae93929a5b1e4c9d24b6d845608e45b64cab841a081c2fc914a994f0d2c9494b719ab2329c65548678a9e43122c4d1971ac5078e5b8812b0b12027c1a5879103c64d8c12a836910ce0cc25e7c50d1a59219e2ac834b25364b14433947696e316241a5879103c6027c1bb855925364b1414382752966041a2c4c1e305ae027ca038123172a4d8c17d941916e22f3c6558d5f06ae0cd41ba8839106e1f643f18588a833501c09181e326c60bec8cb4589a832162404a5419813e2dc41a4805d284e04c4056946f1a6d0c362ab834906194d8e635809f280e048c5e88245172a517495793631bf9501e0f1812b06fe0ddc17c8bd128c651746354eef80c23bba9f7c4a10a6d4ee638e9120a76702b4078539f8fde1f8c079436f86d20dba4d7d05b0aae26ba9c1c71722414de638b829f8aa60a7a9aad2c1246e0a32969d2bb27094b0614685d10521078e04f81e306924b4c94d92c50c761c446568bd116e635841ab82f526ae20d440392c100c23404a0d9420a5a7027c0f18b9504c62f446b18cad01fe336c1ab833705e60dd441c87d9286d465e9c18caca0af09549aa4bb98dda465a5cad3b3295a2e5240bc189102d2ba622e937883c7048c581809f17a22ba4a4a81e3258a1c441a4949b00ea0d846b08c6b06f250fa574c34902462f44a4881e3258a1c243888559253620fc3c8809f28362dcc10c81891772415c5748aff15ae143403082f7273e02543e987d710221f8c0ef80f502aa055c05f945f1579415e1c086cb02462dcca4885c900ea415c8c988672202041c1079380a0af01d410c88d30fe21fbc3ec881510562344a0c4bb996060d84a4888d30fe21f641bc8075043252d4468c061012919262b284fd20ad0a7e05d90548517151431f879a83c7048c581809f0692078c145824707020d845e8807527de31aa0f1c12316060d24091829f294a078ca5780f9013e4aac127825517a20624a4888d30c921fb43c7833d0f85078e0918b0317a201d41a48123292252940c4829f013e0a2c4688bb90fda1fc43f787d9102a20ac0f1867b25a6095414793d30b8e50c2969c80700ea062407c8349013e19243c7833d119e1f0ca0c824f051e0a448f480fb280e10fa5dcc0750216234c6b180bf29263832468cbd100ea0d240919491294a062414f809f05160c941b0828f27a6234c2e387f1102a078c33d83790da5201603086450349147e3f787e301dd0a7e0918b030692048c3768bd1053e18eca52880500ba04c4030807503120864a4885c911a2) (q (ReplayFast.packedGroup 6 0x18fc7a48d388307308c17680ad244200bc0c18151018e171c8d98d4a83c3027c61182ed06862c0c11c81e1031608f41b19531038631ac02e806f04a2031468094c708e653620f0cb0317a2524414582fd03c10a2e04f8c2305da31ac4698251018a055c94041e197a201d404f8c231ac60cec1a1823903c23404239809b26961f542b288cb1a960a2c376950083c3308c17693fd015a060c05f80c71a96133c90087d0830703bca59810a812b01d404f8c2305da08e404a94bb0fa61f5c05f80c7018a20444008d4b18d60bf4267815503061a740f05421813e308c5b98d5d0f9a027c61182ed1aba2dcc09e8343047201740308d010aae041c9228e4322fa3902136cd5d047254f40918cad069a54fc3c89343258a3404376847304da34e4980942084db150404f8c23195a0ba419980af29962f440c5836b0662093c136882110461f6443887e701364b0c0778073292a352aa65c09f184632b419994cb06ea20e43ec93891a3d54fe09190e6aa7b357411c809f18462dcc09e8123049a439c1a8880d1c811f3609e823905da1f329aec553069a01a49ae5093808a424aa9dc1072442070aa9cce5f1c9205c475955378ada450266bd251254a1cac896924519ad4ee63788c0c901b494495287a08a3f147c08747cda7720694404880d10021f340c286b525a94ee635486af030a4ee496a55358e56379235dc67b0d7554ce1a2953186c2536aa97c345260154b60de8106aa570ccc1365529805e070aa93c333066a2c82a92c1bd0491548e1978536aa2f1ce4a8b5521893e14daa8fc739093e13aaa8ece751cee0f8c738551b8dda1e0aa8cc7390e7a4a3aa8bc73d25ed07460e882a2aa2b1284055832d0a6d441e2fd9106aa2711b404e5511815e4b0aa70c58f29c1543e3f7882b035d54361ae8c6aaa17062419c87c2a6a319949a841af84a20b740d7550986761e6aa83c59b09e554169fb81a6888b001c222456f894a15bc29b550380d2041aa80c7410f0d28c61a78a30a8df0064009946ea9ff0d3c19854fd8b9e1c9a9b1c71326c553ee0e1862d29f3173433754f78032004c04154f580ae102aa79c0170022021a153c2dd054d34de37a8d368dd31ba42508260a9e30d3c336858520c153be33185850f4153b60568268a9d7097416654e984a209aaa73c36720ed46663c591990f19097e3c9825f066153962cf85a50d0d4d0e1a79342a9c7217ca6b54e18b221a42a6fd0d50f1553761838380a9b70bf41c053018aa24c02a6cc7d30139535e201845d08a5532682894c8a9a71554a6954d5868a1e8aa69c6670e1a1e7a8f3c5550f4a1e8c32a866723cd53462f885aaa99f1c3c3cf54cd800a021aa4cc3692931532e1ab8caca99320cc9ab54c786ba209c82882a302160554a62c073040d530e03b83c0a9830d549ab54b781ee52b63f38822a94f0d641ba549b857e081aa3ec18b20ce51a60e2945f80562212a00c25d0e06446a8dac1e723694ee640087d683cb1e1c2e1878a83c3079418881e0a6fb171c0e3536387561752847c81d04d53366389878c99870d749be4c398b1e1c8a5b6c03323d92bf6120908e935f207c3f7471b8b861c8a37fc6ff17c60ba461c46ff85b60b845f746fb8e2616aa2c2c1c9038a078e01591fc82c331ac6b0872f1a9503fe37f85850df502de19a81a2813f03fc9628711135e528407f8791258a1c6c41f81e3135e04ac1b587090e222db48c98187013e526c94d863b06961564a0d80b7050e041c02e8afd16e6347c680833508ba069c9fb92d4816f078c07f8791258a1c6c41f89af02560dac384871116da464c0c8834b04aa1ccc04f90690ab24d5408380b7016227d40b04b6d935e03fc9628711294203fc1a589af258a4a6c04f87110612506ca3e949b18d6347c73686cd28d12bf607f834b283626bc04f929b0c7620fc59b8c93190201842a08c8908ba50049c249af99b22bf417c812301fe0d2c04f8b6d135d2bf657e825501fe027c0f18cd92772048c2ac834b0f224d5408380b701624d8c858929b13ea0d2c1b182550e66529c38d8673059a517c38487110f220cc40c8906900424b7c06c80470bde12942b782ab07f6050c66154a786964aac3d34cc38f224acc29b86730846330c758535581f64d5257ec1e306c603fc1a583810426336409189af98d62bf44d75465801e00140384afd95fa2c0a68cc34b0e3a15443d34cd983c60d8c07f834b04820e0417c812301fe0d2c3c8941b03c6027c2ac92c5050e09d40838331032201c489d8cd9160651946354cd984562dca66bc54f088614c42664cc399ae346423c8cc299af11a466b4143828633342868cd8a8c3166c30f53b785e60b9461c40ff81fe358a8cbc6a91b113276295812086f716742fa93b7004103fe1bd8c9d01fe465c4f889f50692078c12a82fb01a60d9c04f873328624f4c0a48291016203eca5b50e99b1a1e646c44c9d86f604aa468d051017e04321bdc1e306f6090407f809f21d209541b3833f0e660be446893d3051e171c3c648d186ce27c44fa943081ff03fc6b147f9878a0ff207fcc6b013e32741bd8b7304261fe416b8d1f28c20d241318cad06aa03fc6808cdb26ae155c2318839106e1f643f1809d00ba04c408388d11a71521e0c8806521395186030938708ba500642e87dd25a94bb61aa8374a4db01c408347f998d6) (ReplayFast.packedGroup 6 0x38ea5a1c25523bd2a1e298852709891a2e1af80750ac24d2a283c6190c2a17042e2868b0a0e04a45438b4300de4b2a5a1c4931685141e0948506944715a4938471f8a8e43f4262450794461dec30a86190b8217143458a870a0e1c7c248949f168728fc75a45078a0e34fa51fca3f14ca11ac5364a3f88ee11c465f450799c2141cadb4a238ef618642e386150b821a2c51f8a2302522a1c5a1813d09223e92511c1290b8a1dec30a85c10b8e186454395b90926288a543c003150d288e511813d1f49288e5a68a2308e23ad251fc6150c321704345812917f628fc60e847709223ad25a1cb4316ba141c37b90449f4b47247d25575867e55d41c055bd9c9e3a2c0b78e648d1717042e3877f2b7a56fc2e086150b8e16443bf877b0bde1a2aae0c54f09891a2e34586b128b23b4e3cc86971d1e394c769816f03e239a2345c7990d2e1a2c7694a5f88ea11ec52f55bf9c9e3a2c0b78e65212a03ac71b55bd8b821decadb55bb8f32403aa35c34128d556e62a784c50a621244a4f55b79d7e1e64761525d8a8e4972adac549228a15faad9c3450f41453629d855d229a4b0aad8c54d020d4bd62a39054a31b4bd43378795231956be1a2941aa9e317c41e65475831608fca78526580f64992a2dd45b0a5251d29b6c71726d907861a781e0a7470d749d152e386924b8a027d493009d4a5619c9294ab5b0d249f3940d052956ae0bd816d1f8156a6aa78e74ab4f0d745c7543b8b8650eaad2c74109d5568e7588e9707ce3af2ad0c17f02f23932acfc31d059d272e27f8507139556762b0855d15f5566e2e783b8ab33158450b5597808a1802acac3592691564e0228f2ca7e701d49f94deba88202340488deaab23024c6ec558f8bfe16aaac6c511168d562e01683b4ab1339d4abfd57f1c0d4e6621c9398ab0f42542754195832a18e2a63d4c71c0d5596ab28e74ab0b1c540a385d4a8eb0d1c1419474aa933a5caa48ebcab073af40ba8e60ab0339dc73783dd1ce155fe0468decaafb0d2c3d34ef78c8a3bdaabdc219167d55e6111822f163555de1148235144d55d6192831d051d4936030924caae7005c0048070aae305b472f556d826655b2ab7c32b04aa4eeaaa9c00904ae02d4a314131869204c28e0c49d2381039624e80e48e17096438548f591ea11ac477550faaa6543aab6c137038955261ee8ea498ff14f429d8c7ea01b403411a9548aad714fc29d89d8aad329bc2358a68aacf42fc1d890e50b9e0a4aab2ce8702fe3af2ab1c5c30b8e0a3aab0c0931bd9557e2e283b6aabb142464d555b9bca39b40498e84aab30d7c5c755579bd63ad420c8e94aaab0d2c96f87a6aaa7554c0ba817f1cb1554e73181731d1101f62c9807caaa30d24a068291051e04cc9f3554f9cc205b4725554d8aae10ea46fc93911c2085c46f4939845e088c49c51c184ae470297fc58f25fd552e8f484ccaa030a0ca805549941608a4806470b8e16446aaa3d2f50ced1c7e29385310e3e17142625545800e001404153a1868e4e82aa1c5cb07614e662e59398aa830c9418e8294a71f1fac087427d84fa4e3aa9fc11501555236a9f95411c8605c4a465541aa7e05dca46553f9c9a3a240b7948caa7b3af472581711cc154b62e78720aa1f395c73b81771cd9542e28985090a22333aa66c5c71f4d2c46a668b10aa0342fc14284ca990714fc29e8c82a9b70d249e5d06927960cc2a63c0911d612c46a638b11045628a2a66c235299953662cd858f0e412836506823529b12836506821d1421536610f8aa2a01b2a5c1158a109f6f3f247db81d7201933ce29f853d0a7633ca9f4d2c127d1533e28085130a1234c2a66c21d04522862a65c335066e2892650c5010a2632829cbc00f272d4936322833d2499531e10f821514351bee38186faa98b1544a6754bb86be4d224c1c983024152562e48672a923201c0d15421a3d24a94395843ea827154487887a2a7fb0944a8553b9827a2fba8d9c331055a081a893c0c71e113d261ae950e9e3317443914d379e3234dc6104f198de64ee23bbc7771e321dcc78b47778eee449a303d4f70c0e16aa4f7c017001249b24c1c1810661234e1a685592a5a4a6a458c2dd1dfd20062a984c683030b0c0c047ffa3fa05442e687a08faf001ca6647bf800e001404246e582a200442c982608d77416c37285368c0f445400d808285174344130426d84c20cc20f0c6690e1a1e820c2d251254a1e7a0c1c3592695060605381418dce0982061c551098903062e487288007027c6118d5d047209b45818003195a0ccc1ac82e928260dd204ac34d27f9000e1368d5d284202549a18d0108e64a6c31d92c50ab21e443cb8343160608e44f889f5013e308c1768003031608f41b183312a76093c02e8069013a1f4c3ee88b100be31aca6d825b1ac2013c30386ba80bf0314a634003813e308c176847306860db4581823913de27cc5e8949100ea4d2c04d851d0a2e1f4c3ea87d720a221543f188010216106c20f80c30182009402e805f0006041c42088d7015a03dc3df82ed0c0e143428a818502820e7204ac09f18460bb46b19421068609b45818d5d0472260c0f0813b012a2f440c5823d06c654c46358251018a531c3e987ff030a060435a8155298a026a04ac09f18460bb41a18b03292201d404a828b00ba54c417e81b903064ff40838d010aa6))) (q (ReplayFast.packedGroup 6 0x35f46bc83232a621a944c448a59b0a0eec29785330c2617bc6c784eb22bd211e6bc85c70b160cbc194925321b2362c6bb820903ae2e8a302cd890b8e0eec29785290a6635fc2db8605114a3634423861f0bde13146c284eb1b1e12a43ac84d31a61211e6c68d7f0b8e1e543c985290f2214cc09988471b1e17bc2d584c51b0a43a425489d8908f36346bf858b0dba211c6b892170e5a1e1a423c7531b1a009c2578847116e43a437c48a58b8e1e4c3c892211ae2522c6c287210f0203b46be46059afe16dc2e3858b0f2a1e4c294879102661b3c3618d791b16141c6b6945f0c0a363c2f785ab114a48847cb877b25ce1c82452c7911b1a43a44d0861b13fa1dac6c246059afe162c29487910a66181490b8285099a35c46c690e9095e3512302cd7906460ca46be83810ec20dcc63d861b196d162e1eb858b0c0a42fc769460587ae162c302921d1da5182e29a8529087a4c8421d46058c1618140178885065a485c91091208c1718141eb88a50c4a182c9d8937b28bd182e29a85290c1647a421e86c9088522962c588a516da3b4a452c5290a664d3a305c32f0a6a0c8c294866508821b3c0e446059b0e162c30583d70c0a42fa305cd8107ba35fa302c58b07ae36041ee8d7f23d22db49bd921c8b1b14d429493250f8e11022c5d2cb1b0e18149658d870b16511c6c1458b8b1a162c99a8d7f0266174c92f8d7707ae48742538b6d04c64b2c6c39161114a22dc30581770dfa35f41428d8c8b1b04cc99a8d7f0ba6497c6bb812f1b8a17dc6c5852f071a14a43ca8535220e363c2eb83d700664b2c6c394471b064cac8b08d89114618ac2c686dd1b1a488490f8d7d1ae203b46c2544787d636128b0cdc50bee362c85f840d23d206642e992cb1b0e0cbc191932b112207246c48f9322c14cd699a83e91b0950de6bb81751af14cd66c392cb8266171c82251818f2a17dc8c092938d8e1a1a92fc7950f260e34ac740018c7a000442451df8d721a7c6dc4f198f261e4478c51c98f2a1e4434986b90d5a360c99a8d889e330a1478c51818f2a0cbc19485f72472081c3485111a1a2094a822c7950f260e34a68500b805606dc3a74f8b8d9a3e2a7d2c41907353e2e3ca87911f153e4e3ca87910d261a546c48f8b837250da769cd851afe0f6c6c04dbf8eea1d746df4dc58f2a1e4c099838b0ba616aa2dac5b50952104c1cb45b18b6616c46e24e8fa43a120c9164d5b82ea378263cc5cf25e92ff617f8afc96bb0a0c3954b458656526a59ec6650dad205e03d881695070d2c2a592929183031487b82dd273d078e14281e289cb139493048a7880a1102443c74101b51f1e0db91e88b5b17ac8884507883200944538886827f31e454185c50b82171c30c877f0ef604fc28395b72b7e23045ae874102f205bca2c87991da64adc73445078ef61dfc2e385c1027e2d14a2395be827f2a0c2e086150efe1f1c09f82130b5a333463c8a830a0e170430a85c70bde2cf42c88bfc967b0b942818ca30e8230fa09fc5ad199a2a0c283877f027e2cf4736413f8b5a33345418507027e2cf611c8a5a827f16b466685070b82171c3bf877b027e2cf492f82ed17e904fe73a85c50b8e1dec7208f93027d16b666685ad16f63a3c54182370efe39b43bf8ccd1ab53a3e3bf86150b82141c5418ccd049a1f1c6adc2e905c230b46ad8c768f8f41c47c545ad950608dc28386150b8e06647478fa5049a04fe54185c50b8216b43bd87531cf204fc09e86431cde39f41cf87c701fd3e9611b824d1c813e6e1268f8e9d1f1dec30a85c50a0e2a0c11b81991d1e093473a4e8f9d1e3e4e73784a91cf93a3e0cc824c999b170494d4c798a0e170430c8e8f199a4a6c63c4ccd8ef61dfc30c85c70b8217145418e8f1f4a1eec1748ce7298a07843cf854b199a2d0409e8f9b1f2612a47ca4fa599ce46fc5ff4e8f9506141c30c87b118f5356e12a94029a9f31243a08cd49507185430c8ce10ef618542e0850725362a0c6a782f305ca30ec3a08c9f0a0656da6a7cd4f0efe170494d8a830f323a2a6a7c77b0efe3a3a5a2d5bb20152a0e28385c50c2a18643bf877b150632c25a1ce8109523a3a541ccdf05e63a1c28885030a16356c6a7925d1a79141e2e285c10c2a171c30c877f0ef656cc2838a8319be2d0c7438e470a22140c2858d5b1a9e2d1469e4b4385da0b946128b4318dd2a0e3bf8a831f4a3a1a5a2c4df0a8e1312541d0450bde1dec3bf85ad0b2218642e386150b8217142838b452b66460428182e515061d0452551818b8e392c2f785910b8e18542e0817917f941162f7877f0b22171c30a85c104723e945fe8e869f4b17bc3bf85910c32171c30a85c50ef6170428385ad168a41c47c58fa501d61a5cade90951c6d3e9674e8e5107b605bc75590971ccd3e2e74586971d19397673783db1ce1391e74083db1d05307672e83db1cb52ff67258ebf1cea05bc34b8e611d8207c43444b45ab66299c11c8e4728d655d45a28c1d17f9391e3a9837d2b66391c17682e517fa46046234e47ab663a1c7458e431d023a3c01484a90d2e0e747468847116e03fc09e8b45047a1a2260ec13d05da3e2a5a6ce4507b6391a283c5070b82171c3bf877b169a56da5fdce5f02de3a12460c8c116ba05bca234b5d8f32394a460c7991d3e39a41ed88c11d592d363cc8e531d1e05bc0758e69212a) (q (ReplayFast.packedGroup 6 0x9c01281d9025e36020eccd791b0e497c1cc412f804e00946c38d79073200946c386ab000218ec01384550ba60e2c3ca879314861b546c584471a49009600080271b8a175c2c58603259617b42f980251b0235e46c58d770c56111c0eb86812225009e0008b6d0f8e11542c681312459009635986991b6a17b46dc4001804a078c0128d81004e11543058133000204bc6c485cd108e497ca1b412f80020e3401384550c161e541978793065204cc6e78dc3264217344238d9724be16ac6da84151b5a17dc0498dd10412075c515400180020e34013858b0f2a1e4c0998d871b1635fc2fb85ab0ba2363409781d9238e227442185b51b0907666c385df0bb635dc6c78049118a05a4a29412f8eda3612000c0270b1618ac34c8d871afe16bc2ec8413000235e40ec8d6d1f0621044228843114621a444e8647238e0e6c6b7812f1aee07bc900412f9afe0e0c09781770f8a35f437785dd1b190e6e34c848083b3009c6bf858b1ea617446c6839b1b0900060138d7f08260e0c6c385d90b5e1a6433d863b071a1154305858b065e0ca43c8832d0a66084c2d885070daa2e946b68d0303b208240159453008646440b4804f0bba02ac6c78d8d0506000437b8c0283b3084c33d832f065208349008ba503b21a7a240c44b09010e6e2db85b4804f00940138d8703c74b2c6c04027804e360c3018025073612ac6e58dbb02fe05dc0f144ab9b1603fca29439b8b5a362c07f8d790b660e620f1cdb30df236aa07fc7950bee4a4a013cd830c06078c01394531b060e6c0f180270d2a17641cd85af0b1635f407f889d0c1a1de46c240ff9afe0e6c2d7863b0b16210c45a84ab1ada06dc7a9872b0ba236141318d8d0ef212a487480fe804f17641cd86950b5e162c2dd889d108635e42ee8d7f1b1a12ac0138d6d1ae206dc5ae45dd8f261e4445045bb873616bc2c5860d0ea63c643b48d8c8b6f210c3b6889d2361078e0f18d7e8b6714bc29985ff22e601248c882bb09de42120f1cd830b5a0e6c34a85af0c76162c28385b31ada078c6c683830bb2162c6c284a90002363c0ba88751aed16ce109860328a516c60e781d7240235da2d6c0251b010e6e0128d8125960e6c6c34581a12e46021cdc1330736497c2e68d88873724041ccc1751aed013631e87c4804b00940268d82804b35fc026860b0f2a1e4c09980250732171c2f685ab0736362420989b887371e543c886bd0cdd0e666bf8399082610541cd8dcf2642365a1cdc39b004a35fc1cc84150f2a1e4c2ee8581264217342dd8d91148611244e445819afe0e642098d88873700946bf8399082610541cd8693009a182c2c588471b9e36647a9900b0ba236946eb85b10ead0e6e026860b0736373c6cc85ad20e23d4a1ccc0251afe013430583bb0b1616041cd85b31b9e16dc6da86b3073116de1cd8dcf0b6e07dc04545b7931236b42db858b1b4641c48dd8f53109a365c42184aa8b671604026860b0776162c35a83988b5b17743ca832f06521a1c04585f9040d1606012804d0c1616042d99321108e365c2d68d910bbb230ca1b45bb9b2a05d46c945b38b02013430586db0b5a35bc8058d6c8b5b112467845818d2600946bf804d0b161e542c085bb0db616cc2d68dcf1b4636b42db84ab03ee00f4420884b0d2217d46e991491b9916b63ca80250b6635fc2c58f8313422104421884b113a16b22d9c1f10bf21a422d6c7530b161e4c4cc85ad09a216cc9318dbe8b671d4c6bf85b30bba162c78c83971b1916ee6bf86930b1616ec6c389a18bba16cc83d45bb809a182c42385cd004a16ec4cc8d7902ea361a4ccc7531b5a1da43ba8db11e3236a22c0c0370892023c2c0469f9b46367c0ba8d9c8b771e4c4dc9306804b00946c5439987f232fa012c04d0c1635fc1dd8025088e0e642c58cbd0736373c34f83f919890e6e3ca879129f10e66026860b1afe00941cc8d7f26420e6c20a8d6c8737111c026860b0776162c1fc8cba873301343058d7f0da2009622387950f2604cc2e389990b8e111c2c587950f261e442f989a10cde32f46d79113109a27f44218f531b32009420a839919760e6c30984a70b761c846eb49fd865e0ca410489fc997b104c34c8cec93fb36bc6db86a703ae2ec24d0c58b0c2233224ccc9c90b55120620b808f0901211e3ca87910b9a06e433b4757806e11247c844ab804a3e92026c04d1b0e361425587530eda36342e88846895735fc25587930f2235f43ab88a18ba24884142948b0e511d5e0268d8507760fec2ee84ab1afa16cc2c587930a5214cc26287570c76173445b8d8d120235c42548175004e26646bb8843260e22748d18d8a8eaf36142998529098a01341dd83fb0b161e446c684a921d23342255c04d1b0a0eec1fd858b0a6a14a416b817702fe1de4a298d7f1aee24047c587570ba248847a9948b1ae2110c6b684ab083232f23abcd7f05ae0eec1fd85290a6613146c684a901d6333c6b990950f111be636389888b6316c42ee885111420e5e3b4860c800316cc36e87570c1a227442188b5073a0e5c37c80011b1126263ca81f1289124066c48f8b1af122de0179214914b4ebc44748478f261e44910948b0e411816664867d19c1013630286c91f164c843ca8d6d108e24046bc85c70b161e541978793065204cc6c5804d1ade22942d5861f274e00349dd888505f6) (ReplayFast.packedGroup 6 0x16742ca801f002a169c339812304f6234c0839175038223bc4a5952f2a6209840b5833106ee16d400a859d0b461a240b5801f01b6006c041838d0ef613c42d988e511fa238c47382db1f6d16ce4fd82390b6637f24a5c59d002a252c1c0836102d61dbe2ce85950edd252e2ce8595003e169c1bb833104c20ab4484c61f0b6b005400d8083267a51c42da88e3044224222dac2390b6923be94d83510ab2041c0e088ef06ee462a477d4090701234e34c80fb11a60e341c5848f07ed234e34c929b0b461654339827b002a006c09180830926030c477894b133a089ca20427ba5360d442ce8595003e005400688d303720dfc1bc816704f602f4980876f8c3e523234cc38d071656bc94d866302461dbc12086cd0d960fe434c476fa536198c1a881232b5e27d43b78afd13321a6248ec93702224e4c03a894e8d331a642ad89f5018623bc49e8995123a43ec4a5476fa58a4a6c33183510ab21dbc083820f0b3a007c0068287018602f49808999133e44fc28981d693330e341c583f70d924c124c4c00123dd25c6330929a92c71b3c2484953a52a20d2497c34f0cc61e82480c34f24d123161ab837491633d1c7a284491df5177e2aa85de9147186c98248a1ab2a031c9cf458b871e0e2c332858a913f0bac9ab489d88861b3421e4875906a4d5a432ce43109b0dfc720484b818a22c2423c0751bf9211622d929690830884a3847c78aa21f1633192b28753198c1d447798ace03e424b93472b291dbe006801b2b5e316c038439187160e44400476d86a2041a3abc2f910c91be62aa8ca68ddf01d49c046ab89b23df234fc551098d1a663c8855920b51a0630d86da8c8f01cc086463d8fb2025a2c5c55700de110a1cdc5db0736162a2efc38f07164afa2c5c5df0c161e442c5460b8186182c4d2460d847a41f22efc0c3134a030c2ef860b871a0e2c1fb45df8b4616542ef860b0cdd177e2c585df0c17120c4d245df9392168c2ce868713f60e3400a801b141226e431f8dc91baa113c3d88da51322049c04245dd8ad213aa2edc0c3134916de394878c8b6b24bc03a89528b6724dc03a89588b6305ec0b68fc285670acc7ea45af8ad213b22d6c363221514a626c8ee283b327ec3dd89908187030c0ec85151405076606183d70b3a165431185da818707642d985290186176c364929a818707641c6838b0b6614a42ca800d0b5a1b2436780c3237e05443c08b4d1c8e16bc1ed81791cdd16be0bc8e708b5b0e341c5858d8b62143e1ed83e31d31030e2d781d9018616d42d985290b3a16541c68015001a0e2c1c886c9237e1e7c0a88523169a13ac2c6877f2296391c0b78c1c81871c3c06141d98b5e27d41eb859d0b2a076431185db0a1e280a0ecc38d03b216b44f584ff1d4a0ef44e445ad871a16cc294801b0a223a942ed86c90d8656dc760877b09e245744e4844f1c0d07662d9852907ae168c2ce85950b4e14442ed86cf1cea16b40ec890f045624fa2d6c5db07163a5c1c885b70b5a1e042a984c48b5b3a1c17282ed12e24b8c4b145298a5216b22edc38d071655222ecc9f50b7727ec3d78a0881870e2c1c880c28b6716bc1eb85b3092216b22dbc9d9072a26ca2d9c3d70b6516d64e589df09f2273a1e1d147078516ce29485af092116c674983e91d4d16be2d7852907160e34769858a8b5f0e2c1c68ed30b5a162e1c783910b1516b61c6838b1d2e3a941ec8eb08b1b0e341c895a48b1715f42c1c57b0a6d14a61c6838b0a0e3a4c1ef8e948a0f0f941ed8ea2895708fc8fa4481867e2ff21cdc38d071612241fb439990b2106a0ecc623001a44543328d851cea0e6472581d9110a3984325839b02e63a1a1cdc38b1d2e0a1490b8ec30996386cadb84af13b10e661c68ea51b0a199409d81792a9e3a1c0b3923122960aec86b913f28ea3b1471984f12b6e13644f243978f021c8a159cfe709b23d7214ec2b32335078e2c785990ce5076609a85ab222a00348f741d79d7a392c0bd8e7482ef4e648ed8106809b131c93e84c8804f152ca6a4025a466000600080251b0500060008d85004e4884026400180022db401382851af901360768d70804f00048f480270ba622dc29485330992025491640278002009c90e83f31b0e00048f48027245a10bc1978323085a072490e848507da0fcc6e285d307161e543c9852f0a6636346be8d851b021dbc0bb8d77148617f46c5878909d6363c7c984d31a99009e6be8001004e0fcc6e2804d0bfa361c0bb8d76809b000401383f31b0e0134a29412f9b1e36142698d80809b084c0008b6d004e0fcc86483a107da129c6df852f0a6613ac0008dc50bae2db41318791120236346c78d851b0216bc36e838509a61bf467c89e11aa601344594027825e361c00091e926520cbc19185d31122072410990bf081a009a097c0011b8a162c9658d7d065a0ca42f785f3059a14bc29984eb1aee363c6c08d85053a134c6214027800237142eb91e90332162c4808d8d232e1e642d78397113e160a012c001004e00942e981331b12360499292cb03b1009e0128001004e4c946c4402788aa1e54000838b0f26174c0138a431b8a17cc6c38d8b23be111c36c8d24804f00046e285d3004e35e48e486a71b0e17b46c54027800237142c59437065e0ca46bc8d771b0e17b41048d8b088e075c5cf86111761009600085d30266))))) (q (q (q (ReplayFast.packedGroup 6 0x156494d92c51b2652526d2d39f021d368e1ca850b1e95367e1a587a29b33434491a4649a4ca43d20dfc0c70c9106ce0d981bf0661365e2f786e70b55240e00189029b2b166417d82550b36163c4f54d93869e28c40f088790cae16aa6c8c18b20ee0c740e24d8d80860f3a6bbc62d0bee16aa6b9d0ff097e1ca26b8c61b0f0535be2af8ae69a63125c2ae84da9a0701dc201845d268107362b481cc99a315849c78578999f170497e4cbf805a4e641dc85cf0f4d32f6317805308150036006955098870034ad64c25801a4e8260ec00d2aa93016006940c980700349e54bfd801a536a5d2c00d28252e7e00693e68df7003437d4b5d801a501a5a6c00d2a2d2c960069518963f00348f34a5f801a50c2521c00d27b128fe00693c6945700348f04a09801a4f7a501c00d2859013e006804e93fb00349ad49fb801a4c1a4fac00d251d27ae006913093cb00349af486d801a21b24f0c00d25d5277e00692f093b3003497049cf801a4ba24e4c00d25ed26e600692de9367003484649a5801a445a4d0c00d1485267e00690f08b5700342d54021801a00824cac1bd0e9d25168548599081524de365912a923b42dc0029202922b2454795844920452456223844b1e41243e17d90368c83243c3208b1f0c7e2c8a320c6450c82300a487cc05164a190c61248f58062557a473c0011afa05e46ba48a38f2a1e442e0866e8e9b000419783230386456c4a7469982da35da344cd17179219f46a846058c0a2e8a305c7930bde1d1a2efc52f0a66453c27645db8b1e1d1a2ecc107098e132401685cf08520ed22ddc791066116d619583210519168e01991e923ea47b22cec6250bde04fc31041a5827a06922cad39929fa1e9a2c5c00d0b9a4c1a1cdc0090e990e4664287b91a0d076636f94ea803714245b1400d873627d400689c9121e006c0ec438f8c76059e030853d2709007e828959480370d44a0d8936802b18ec94d400d873627d4006801f0b76048c2ef8015003602148778166871b08e404d40c386c2030a1c5c2f9206d05ae1b1823d20ed0036006859507160e3417f8151002a167400f8341048654c41c7816b0bb6186c4739470871b005400f8243071616741a09531071e05ac1cd89f50702162c62d812306a60e3448a85b52a1e186c47a89a50a2215e4444905113ea16d448e438f803e0d04a9885df0b3a0d8c9f0438b873627d41c589a0871b007c1cd89f50b161a221c5c39b0d3109ee96b857881870be4906401f818615641cd869907220d0c30589f50b46165400f800d10f219cc2198107017a50a44ca40c38722182c22a80c3073627d41c6838b2ad61764451855704f6121448a855b134a14442bc888f128a1f641c786c90d9a08acac0438f871e0e2c221805d25a90e461c8899f11470e6c4fa860b091e2684305839b1146122a4cfc3910c160e6c34c848e8723182c1cd899f09220e44a97899f0b3a16541c6838b0c3e0fea1c8c99f0aa6168c2ca838f071619c422180fb0721267e30584850bb524f6115934a918f231c49e817902f605b47dc493d927a05bc7d9499594061ed44fd499182f23922061c0c3134a4c143c8839b13ea176c4c8861b134126463c885d9873617624bbc1711aed253e197894e92bb3924ab88e728bbf177c1cd89f492b305b40bd8e628ef31e3c3bc493f8002070a49ecfab02e23f2a49bc01f001a006c1a885592852316c98080bd24d923d647a847108ee2652477d39b2b29177ea2a85df137223bc48a8471127a1b0435e893f06da15c41c6801f002a0e2c49b86990686048c4cf8a032a6225dc06d80c51eda3da47bb83dd07ea269249fc9b9122a11c4006801b13922644331894500e208bc0308eec927b24f4a2a85df11de26e448a84710ae2003400d8699141224fc121894500e2018477b493f8ae21a644cf8a0306860db400f8015024624dca98897701b603147184757867e1d5a49bc991024624da477d4550d7e23bc49ed29b1391243e4c887b9140523be47794550ae21a62477d45511de267c4518a0291df177c2b8848a91cf245410f89588bbf51542d1859d0b2a0e34006838b0bbe1b0c24286bf0d8e1a44477929b1392267c4d2890f1406560411588e7127d23be3cb87ab1392269450189150b2a0e34006838b2b0208ac4a288e78682062c5fe81510389177ea2a85df133e280c4e489b30b4616741c7838b0b16239c2ab954d087a1a441a1838d07162ff49908e4911de0fe44ae813d1279272e03a82191df9272650487b3132126ce48a846713912686501899f8f5628224cec55f0af126662b08578929f00040e2494b80020cbc191823d0389249603b94d68b5b08f42d641c1867e0702484c25528c523f651f846f14bd23be1c588ef1d660f7474a48ef871a0e2c80c94672039239e1c7838b0d861af4aa648e58af2216444748e38a02169caca48d390aa45fa3b7c34f10f11a2629f853d136516d62af8561124916ce05788c08b4f1fac2bc427b8aae416a0e0c2ff0701059e34c81c10036168c9a181970b3a165400a800d029e091c0b3812304f616cc2d39533121116ce96283510f2209d42d945a786a21e4400f85a704c216ce1bb833084f7005494d800d0ab24d0c123859d02ce16540a78351071a007c1c5876f2a5e50a405e81070866543c1fb931083831a6494d92c50ab20d443c889f50b46) (ReplayFast.packedGroup 6 0xbc2654fa3a2e6561a7cfc345163d3e6636c862d0db53e4e0a28c049f230fbc85d4153850a054a7c5c25b25693e1e2e988b69f070fb414b4f778bda44da7b4c73b04ba0b3a7a8c5510e1e531432d864f0f461e0c18f860f223616aa66cc13f19b13d3e2a284030a413d2e029842521c13d1e11f90669e8b0d443d04f3d801200140704f3985720ab40554d3196da10fa504c2fb141113de27b8d30836700040d944fb86ba13ea1cbc5c3072d2d161f39466902f0c945a2421b8436205a799c00124093c6600091f09def151c4d34d978272365a6d8c56d1b613bc61a094569b5f00246d7438b86c20e2a4cdc327133532f62158cbc929f0c8c4a74edf826a497a731c65926ed35d60008d749b3700046cd429b86b60a6a6e9c36723650dee2fe837a93d70d9c4f54dab869a54ea52fc34926a928261b38a5e94070c94ab748cf867a233a4ffc2fb140526c62e0943a84fb000413e41af86ba06ba4cdc32f1411257e12e86ea92a30d44830866d00de025491082a8929b1274263494983164d423edc2190fb5251e3c894fe9273248409a8133125b05cc0bc8e3e91bf237c4c64921826a04cc48bce4302da3962475c94912b522c616c82512a550ea61a783a89097212c03c8077122d212e4a680751241020e3c88951069e41a44a8834f127204cc04188eb06ee0de41b1836128e6374c4a38019000626c402e80fb1b56266c42582270fb624ca425c01d0026036c638892d1162212c4af499b86c62552041c9511272316c4cd80028033004c00c811b010522c6458892c92a31e444a889ff1cc5266e4cd898c9cc725441228939234237422ddc3790b7527fe1a2896e936b158487d496f86f241a24a8c95b127604d4099895128e2395c720816f1de239b43c092c4927708d4115893a92a3256c49c947b1ba124e66e883511dee27fc93f8e63253604944b78367127253dc4da8db90d9225424dac36d048925be1a889ff283649fc0928e631dee388400e801301b625bc1b68973126625044da80c500c20c2476f49ff93fe3bda77dc1bd25353bde094898c9de30c247364eed894a493a4ffce2113fd3b8e1b382d49da71afc366820a9c432a0c0054dd3826e04cc1a281c312b523ae3c888ea93ff27dc3db89fe936311c423d89b08fb736b403a87da9b9b45ec4464dab827204cc1a3828c92df0bd4171896e9b4704d409c87410599279e958857e93b71a4436849d1940a1eb44ff49cb8ac243da4e1c21706e913ee06584fa920f1edc48349bb86b20d5448c49a78ad215fa4cec5051141266e3dd89f693271ecc502498b89e212924c2c3492b6125f6233899c8edb15643b6495b930a256c1b1836106ca004c00e894112fa24ca4c2c95b06c225ca4bec0db018a255400980190106272c488496b8dda4b124adc95b128224441158d7892d305d47264965827a3cf24b0cf8702ea3e8a0cdcf991f9a066c778495b868641a24a8c135026651c24a4c13702720d0419849478cda0d3cab648eb86ca0d1483448df91d62812466c13502722332458c90700ea2542443c9490afd002e094800a8d1f12249d5400b824a002c4ed88b10ad2433c347898d110e15fc24c85690b4a167c2cb8135026e004c0998019128e252426380fb01fa021485484830cde102c0e585370652539410888df049235e24a4c59f0026122485448878ad2004c00e9271110e07324a3c59f0026430247cd08901f643e2458c965131a2444092868f11f22434175833b126622c44f3490d86b224ca47cc9611b9a262c498890d13c60ccc1ac88b1ab2a4144419930a801722c4005801d094e02f42cb85a90d1e1ca44b28a050dee3882475c7b113ed22c6057896490af151c2bf468f9ba20d4c964929b258a0d444b2854b0016004c00e80bd024a04a4083805d2732398c47c868f123623a44c280af10ae089c4a3836701b6259c062895b1e661e0435b8f3890af23a402e939512f51a3e499805d0c761bb42a587910026006442b857f0ad202144e280130b3e421417580af0dda0d4c458878107fe2524283934311d6266c347939490af0bac057833300ba18ec1a985a5003211542bd8433081614dc24a885712d654ac4b489b1134e08ec9ca496b90362074828883527260dd411d89c292d315041a9831704a223c44b589c306ce08ec92c894c91e303e42b38dd290af03e447888f70a82100c2b3841f1062215c18b9256929302bc4a488f11b4623aa4a4c2eb015e0ccc1a9894906ea08ec6d5899a92930bac0578353106a20dc40e87e32a5609449b889691336264c1b3823b24b2252247cc92711f225f44e8823b272a26ea731c00b003249fca0d80709c8f120c2bf4deba9924e4a6ebc54b26b2121c330928a9bab3d447a78f9e9ba7100c418495b85ba0b8c4ad43a9847e0ea26e8c79106a241a26e7c5610ace347a6e6c96105d6262a6e5c31d059537261b1946e854f09441534dc586ce062c106834d0662096c12e858b00c601a40104dc388b649ba532c5f1231d29866df8a6508ca29826dfc47708ea117c5384db9a88237acac88e0496a711ec2338b529b6f38c470c80e71d09298e10689fb040d143e04f8a628a0f568c283850f1d2536d61069493148513ee27d94849b671e3c2a188189b63128406784ee9b5f005c008800c9b5b15849f9458b8316081c833858b038536ae2858e1a9b53)) (q (ReplayFast.packedGroup 6 0x2ec61da925c974b011c8544b9fa1ca48bcad84b5d8a0628225a6c913024a18fc4d1846d138f24d44e3811186b20442592c5fb052d2c7e00291f6822301dc0884a8b888a1db2504c565140a43acaca49e98a9615fa4c3c83d0f9e4a641ba436f84aa0dba31fc63f024a24d243bc9c910ee136a31fc63f141104461c283870ace4284088463f938e0d6448985670c7e0e141c3807727261fc43e5898708a226dc234897113f1261e1c2838708ba114231fca07130e11542418489151626dc4fc87b10c7d261e503896f130e151c2bf852b0a5a27a42a288f9136d27a64b78a07130e151c2bf89e9138e156c3c780f907120e1c29087f5078201dc489482f8aca03e41c4838709fa36cc41749878f1e1534094857f0ab627744f4898f0a86031c1ac898692df15a44b7498781f20e241c385210fea043a429c10f06b2263a417c877140918fe3c780f907060e241c38545105e214c20d863f0252261a555c5491c8d2a2e2b389c69487032c26d887b0fea330a504c129131d25ae4b584b0940b0e241c280c709b527fe2b6927093fb0bb407b44b7867e443a25ac4b50a3212da4fbc9f700f201d457049f7976201dc555496181f654a405e45898b1225844efc7b30f7235aa4b0c58913be32e22d8c5b112c127c6a4c8746836306c413e49eb90da04824f1c9e30246049497189eb13e2277c04f49f5826202ec1a4947703620a324f8c9eb13c6048c09292e314aa1eac52c49eb93c61eb44f1812525c627ac3d98a8893d71ecc04f49e3826202ec12a834913c24b8c6b581250692095405d813113c227ac3dc89e293d7027c54549e581ea1f963f2809c93c7048c1a48255017604c465c89e19a321c749e049df8f5632da4ecc255246e0a52015c18b063e096c0e28f47005600724eac18b047e16124e8c21f2711273e1ad8157043e077a4e4c387071220624e2c61b090a0ffa4dfc1110c7b18f43f849bb85ba0b8c5f948bf808622fa3d3c54b0f4d26e669b8c1f1a6a1bdc6af49b3885a550a4cfc56115e1233e030818904324fe44674993843206249c3885b119d263626b84d31ec1143e2878bf892ff336c3d78ce692f32db438b921c92e7064402d496d9d0e05bc7254967805e22124adc18b04212556192906a8eb33d847b384d31ec91cd636e87590e6924ee2e4862f0041002e0058f9e9273002c7a84931801635da494c00b1b25249e0058da89243002c6e2491b8016365248cc00b208924460058c429217002c60e46bb80161aea47bc00b174923ae0058b9e8df7002c37d48e980162d7246fc00b169923360058b24918f002c58f437b80160dea443c00b141121b60058a429097002c4ff468d801627f2303c00b13e916ae00589ea8b53002c4f245a5801621b22cfc00b13c1165e00589de858b002c4ec41398016273a09bc00b139104d600589b88267002c4d940f380161a32041c00b133d008600585aa803b002c0104019858a1e8a009d2c90179002e00580831221002e09b800b0b4a167c2cb85a90026048c6e486068027004c09981352676002c09b895b0b5a048c4254013802604dc005892112b60d041c0836105ca25ca009c137001635e41bb88ea8017006449c899301e6255448580190026007400582fb12ce04e448d80db018a221a09cc135027223a449d88970d3235d2443c1350266389c0b68e2481e7006411a89108033242c46f8137026a04cca38801901e62634009801d0efe264c005856905f6036c278854d110d0066079898d026e242c49088c71b461d04466801913e1231e17982e512cd03ce48588c705ae26344c9800b05f603cc49489e3137e25b44bf83370ace0d741ba905321ed03ce463898d1326002c47b82fb05ae02b44bc89bb017624c419b8375106620dc82887e32b2a246449380c909fa03ca498c93113aa25ee27e88a092f325ec48d89670ace0d74065851e918f167c0099085026e04d409988c7138a274448588df0c360bcc4bc897b077a25fa4f8c84b1bf9274609b8920938b04dc09a81331f1a3eb40b78fc6931b04944c948f79326242c47b8013003a002c4c682fb024a036a4c6c90b001604e40998349051923de09b8e75026e23dc709496f8a9a15fa4a0c0e901da3d5a47bc13711c303a471448db8ad24212425c84b11ee236c03d88e09267393c76381711cc92436365929a92070d2c3934137826e24421bec56926b104de4b7837d120608fc1208137132604944998941138a243403b856702220bcca64496f86fa240c120898c920725bc48181370252237a1bec37d13a227c4094890293e30df44b7c13712dd0df61be824313a304dc4aac911132616942cf8597026a16a44c6895513a204940058607126601d41798dfb1bfe055c17d89729327264c4f8437d8b4a167c2cb81350b522444122837f06f20df409190690c0e212c6ce8d9b02de36824b7ca050f5e27da485c9d11319241e12887c28b7741446d6413786a204dc2a5890b026a04cc2dd88790d9652322ddc3510b7604dc7108906826f0d442dd8791026e04ac125836b20d116ee3c8896e826f0d4409b81390b760d443c8906902560dac62d824492170dfc6e8890b120e3ecc93f830906ce09127d9c90b1ba20dfc8ce812a92173744710837f02560da4a148300920f020c485890711d1264e4c9898c924324847364fab8e824de41804fa5a3d2) (q (ReplayFast.packedGroup 6 0x1fc48288c1b0fb220cca19837519aa0b5c171861b26e631949ac878b110e14b43468683032618e268ac41b178e2a1418d8cfb16d604945538d171a2a34da20dc981178e34d420d4d3795f64e4c68b4d35940e32fa521c793219926fe0178150883726045e3831b14861eb43d88cfb1aaa35442a2823f15f633ec5538a85069a345c03b8567080611749c987ed0fe21fbc42a87d90f961f8c22884530cf61a3c4df8cd500ba50cc83395b106e618ec056841b07b603da4dfcd1700ee159c22e89be954f0d6457d4981978e0c6c5e48125154e2a1419b82231a2e2bec87a9051106618ca424c981076d043e08788489a33043c89c4d15a5764e1a674c56713812a9e1ac8357154d32fe3d88d50917f22fc36c4c638b820d04778818b21de05ac32985f3275a00843c9829c92470d044914b89a7e643dc5c44c51831208640d34c4389121a0260ec36b0cca0d1c0c5823f1af612ac696894f00da16a49f88db4978f0c6c0948ca4975b01d403b8bac96bb02bc09e826e969b1994037940a95f3159c22e89c09487049418d4a098742271218dc31b1a95281e11f89488fef096c436431b9aae0c6c4ee4257847e062c1a6836b1af634b43fb85a9041a36d405893f104ae14cca9f40d3861a0d2412a82fb251a034c6d788eb10da521a502c06f2849280602e813092af08f44ab49f988ce11c467449f39a5a1d1a18dc123063527b612181c086370c6c09549dd8f66329218dcd4b063624f649e8d5693af1ebc3d58d4c927b1ebc6a8431b927a355c18d8afa93a7031466849cd96d230644e4c22b0fe704f4720431b8ac203e43c7836304822724632835d018a43dc17287ef0fe61f8c41580f50a2614242888d551a663354240861b18360cec12881af06360a8c396818702aa1e0c10487130e0616a24e4c241068654c44e3c7ab1aa924f64e48afb1792271c1218a8506be01d42b08b6b127a345a4e3cbc90f56158454289cd138e344a4e6c3432a62037ca988a8500ea02244e680c5043e3bf24e6c561138e314249ec467127927265428af9178e158468a89c788ce270603a835f137b087c9a549b7818a318a4d6c6cd253526aea43801c9353030cac9838a9347181c01549998ab21f120e8c7ed0fde1f0c41581d0932f159c33e807b21ea427c6e1498f9e9243da4c0c009094925ae053896a92eb0c2c168496b808a03824abc2ff2189250e409861b0db6236436c85f50c0d24d60a592511f4924ae05990889247090ca98491f874a4b62489c5cf0761241638b942691f70d1447b487d8c2e1b6a43dd4c51272196c327882f8e7a1ce4010410f821e20ba43bc8cb202d216602e80ad0ed9214e29580aa90630bac1ac8dea88d715b42cf8120883b186c3c588df21e50e1e2f78111999a187a087c111083a043a1c1c351070e4a741c1876c8223044423592c9140d1f26543843c88d7043c2898a00883b14244ee4111920a15843c7853f01f227243f687af0f56244c2b08109022236b4095834308d628021c4c55320a90e1e01890bb25123d121c2ccbd25350e0e9cc8f44821f04444f9810f1402043c1c287b90f6a1f242a98a07131e27e494d92c5024656bc3e2863b126a26dc4a180f90ac2244c29e838307120e1c2388061083a20c48ed8dc08f931ed43dc810f070a0e0c1c48387140e263c4ee89f925364b1429d95af0c761bb44db84b110de216443e841a89b7156424c871d017613221c2c82f0f562802087c10f070a281c489811113e6136c3d9898e89b70d0c429811113e614fc3c78389070e03e42b085210fea1ebc6d6846ba1ee27e44ab897505fa2bf21ccc4a1019e02c48814385870a0d44088838307124a6c96293010dda27cc4db89dd0a76198425889f910d6222c1cc898f122611ec091899912690e6608887bb13e50e161a8846b25364b14980863b0dda10341c2811107060e241c389f313ba27e4258846f073221ba235c40d02220e0c1c4838725364b2496285970c7623941c286ed13ba12c44378859083627cc22a846b08b2270496889a2883b14f41c18387083a1db21c2c111070a27342a089ac870b14ec29e89aa821f1f24417810f09b6263c43d88fb0f7221dc1a8838491f726ac3dd87b313a625c44eb487b8a7a15741c18387122611c42bc888b10aa106c31d929b131e21de3d98a0689b7031c429410f905e1f2408784db10a7048c49a44db8f9220bc4c787b30f72281c1a889dd070b4c04500410f870a0e242ae84db10f61fd407c810f062621dc29e853f021a214c47d80771379214e42989b7140e56bca9789f90f6a2802472c3510ab232fc3b6803123b60ee42e58f44883b0174472841c8f931f24088891f140e27cc482c9350f66241248fc383071220bc2ae853b126a25ac435888b0af221f44db897113f21eec482c123131d21f62388912905f04444f947c982220e241c380f9141215940638a05105e21ec3e487f5021e0c4c43e853b0a8226044f689ad0686506c0018904822304a4088898e91ff1014010487787120e1443b48f38ad24502476c71d20c123762b28a428c7f1c042d44111824a265c5a6863f022223b447988dd26b215a45ae88fe822318fc4d18b4d1246118c088891f090e4d6475885690a0624aa491cb4d1352248c9ac856916ba27024cbc91313f2049431f89c708f211a44cb4bf9879a0f3c2c780050769) (ReplayFast.packedGroup 6 0x19ac32c802098c3318400e4a7d8a7e14ec53e4ccb8ada155c24c8cf7199632ea5d6d2731759372650380889b8b1a443694dc3910a2db41fd4dc1846a087c5ce4db5852a1df41464da3992201e45ce4ced88f6119c2388cec9b3323346afc783050e1e2a6a8d4050cdd09de00082768c0b022c3028eb6968b3acc5a28e949a9b11dc2338cc89a9740b41fd4d498c2618640104d2f8a2214246694d1588ce11c467849eb86d627aa687c49f09dd33669ae834d03963eac66c8150819f0d3406780d5022e04542cf8181134a018ca284cf789324bcc9ae856d069a45046d880d5022e04542cf89a519ee018c02d9235255933f65b691fd098933e6332849099ef0c043c34ccba5de398a65dc4990df620bc1d595c098c3269484e4c1988ee119c2388cba982f425c91c9076978715b403f8bc310d93056010849f0dd52f3e00b8bc38942493a4a8ca0712a12f060318da28e4f19a43934b898a2614246a14b158a762c525b5c25b128d2da620585a10b321d225b3c18b047e070a5b2c46708e231f258ac53d19e92c1e5878c5b16112c1614e815d0c0e252a55ac6f70de22ad257dcafb16161ed45834afb8f5e1eac5824af596121ebc5874af395261eac54a4add961a1eac58749f9952a1ebc54749cd94ba1f163d98a948adf010c00e415382a6106c2b782a50ab21f14542822b16d51bbe14e8a430b5208220a9c41b0ade0a942ac92b3258a1f140948345150a2734377824115fa2b740a989f916cd211e96285970f021a1436c46ef939a106c2b782a50ab24acc3e295af0252343c5428add223e4c8437789f915e6211c5e046efab5e193c1bf931f13f22bcc3778bc093f356bc4fc4add939a106c152856f258a15643e295af02522a143b6820f15ea2b744fc8b1495eb083cad7837f15ba27e460a8b6519ee0bb409e80611dd12b764fc809e939b106c152856f258a156495987c502520d145428af515ba090457e815315f627345b3c09f182a1fcc5b249cda5660d1457e815304821f145b38757139a144c73a4b67860e20fc5e78e7495f74b142ac92b3068a2bf40a982412a5e54cc3c0939928e245ccac083fb19a92b7668782a5083615bcad785590f8a2bd4ab9946501ba03ec9598a85223e2bec56e8dfc95f70dfc3668db695eb106c2b782a50ab24b143e295af02520d14542876d041e2bd41208afd050e2bec5b38b69162b30545b28b1519ed2da61208b6b19f6144c7774b6798322da467c8b15827a01847734afb88360a942b792c50eda0d1457a8afd04820d8c2ac87c5041e56bc8ed81291a1e1e44a9795330f024cfc1988d4b150a51c48b990d32b020fecac4850919952bd615281291a1e2a146a5959d15f627045e44a818022001405e456f854a04a45428a810add1a266d68075296115be20d82a50ab24acc96285c9150a04a400186890ade1db41a2879115ea2d9c68a81b51de20d8c00c83312316298c69b8d0f08360a94a998d9895eb0a945428129000634dc20d82a5150a04a4001856f0eda0174687952f2b3a34bc44787d901391a261528129150a000c69b8d0f150a0a9409480032b3a106c2ac92b30ade1db40de805d2a5e1a245b58d2f19fa223a344ca81150915be1528129150a15bc69b80028adf0a9434480fb0252343c20d8559150a54bca148003258a23045b3856f178639d22b7c701256617241a29221000654bc1b1879106fe15bc32a800b15ea4cfc8588bc312d92bd62d285ab02ba028c168839b017915be2e481e3127628ac051856e918308f40c58daa8d1302b415281291a1e106c542868906c2000c69b959d2a5e50a45c4847b15ea305c6308b1511812e26ace8afb171241444448d2f9a6614ec2848578978714246994b158a1234ba344c6891a92343c0448a8515ba0a94094841b2686000c58a8bc3048e3c3c3da91d497872f0c6a64d498836156415283450f2254bca1492b326864b1432a8d47017a001c0cb8331246a091ca9946899a1e02245428add054a04a4540848f0d12022c7924d379a6e35526a3c0170146489a69bc7b51aa1344e86e89fc92db25b47304d0f82460a925e7d4cf179e3522540ca811a1e351a553c5a90dad0a9620d82a512e2106c6af82a524fe2a146528125154e08bc5b54aa7954e344a68bc15d1dc5344e67d8d1715f62dac030845d2845344612286d8978b120c1d083f69787344c57b8b6904362f12152cd51054a32943db8d54854b329420d8d5f150a0a946888a83182e0ccc0928af506b24e4c828883305d62f0c1ba42a5994a106c6af8125150a2a0c11d82a4983741b40ae8a2a854b2a9c69b8c1b20a20ccc17582a49b5f0d3c9804da98fb24daa6afcd5f1a9527561a7866313aa24ba6afcd5f083625c46af841b0ab24a6c480863b194a1ee420d8a8519f62dac6aa822f00c250a460d8d1722fe217440781a49b4701a400e4da184c23676ab9876c9a1f11a46874d9b86a250a498080bc9b2b018432181a69b270bb407a4d778cd2195c0104d5f9a9634d665287bb1aa1327e8398260978708d411c8c9e96cf08e41158b66962b34d45e18233162934d6113821916cd345610f8239178531963c3859d0f1909b6839826c978f163c0a84bad96da110a56ecbad15b926063d780028837355c5e3833706362a144c0841b1a2a1eb40928cbf154e2dac57d8d55045e345c69b80771062)))) (q (q (ReplayFast.packedGroup 6 0x248c0918571160e25242458c191a5e3ac2583c0cf04862c1c332809526a2281445b818f242e163c6e24b078112033c12185710916306466583b312562eec4cf908102ca17cc5a244b595e22ae458384b515b12eee6798c1917432b4c5d185a78ac2169c6d645b791b216da4b4d47112b225a471f4acf9ab637ba4cfcccb1b722574a2f92730db524ae2848511133e2e844e08ace83b3033c0ec8957224a0bfc091892b0116398c7b089570ae2124453d8fab21812e363d78c769257033c0ec82ff02464de44ab857119da123c0458089171a1d5c850892b0a12435410f8bba971b033c4ab808905fe084c1bc906912574adc495808b20023efc8178f2305ca07744fb87af171924ae284892b0fe21f6486c809a9cbf3d0c7e480e71eb933e60b98e5e925715cc28490c918e243dc57541d9819e4334091806f0aae025464f808b0112398c7c881d919f212649ae9427125632ec38186fb20f6318267cc0cf193e02241a095311b724adc5408cf921225624284906b0efe4cf486cc9f721931ebc6a2506b89e20fc43c1933d244227dc86a94708ba3174441741d9819e43340378095193e3e440458e63024602242ab834106f20dfc0ec8cf9284e32ec381906a99f3033c64f92b70116398c2b88a81212233e439c8d490f1a4884a464f918ae2124453d90c8993f0d047c849a186c60d0487785ad193e41cc8388733134143563d7822717b943360678ced0ae2123c86441d98e8207643c3878b26ba1c0c6a4940504b6016c06c83c70fa1016e0c7801d0812016a864c12306823eaca9890c103160d8c6c18331193e4344130859b20e64eea64fc363031632ac8778011193d43060458089213f39cc702909f1d6d42867ec8f23205e427e35289f69f5708f40448e0513ee1ebc7d58bdc82eb39cc72f81751d6541ee1e58d492b2e13c27b0cf6120f541f6417878aa0f720bc835cd490f1541a63a080c3206e1e2c06c90d49f23062c11e8ef11ed3070c2e688b699f333e40d487870f1613c41f88f91087907663a081d88b9b07242e681c283b31e1c3c585c30e52166c0ec93eb1ed140660ad80d9099d1ba629986e906613eae03c807515cd016e00e8bc100b533de03b8bb699b350140104141905e0504a024ccb80d255146dc40cf98fe033c62d89cc996b20f41ba40cf98fe316c0674ae380f201d457140cf819e2e6e2b8858885c32e6c3d58b98819f31fc62d80cf19964dec17080cf18fe326c648855f08ce32e429f8a071b4632d2665c0cf0ae233640958cf70e7a332a66cc2e11922119c65c853f20b5033e21a82e118fe033c9bc825719e62d9464d8c911b46157c65ac5090af227fe44787d90fd3370404d40cf869a15b463f8cb50932154c9ae87e919ee2334067882f13fe063c977889319b203ec2ec84c70c360fb43684cb585c22d9467982e120b51fa630a87130f063eac3c644b58dee14240578395096a21cc3f489fc93070fa474a42e198fe316c3d98d2b0abe119c4c18571012a02b480c8c2d02560dbc9bc8c771a8a0b8429d8cb4a0331ecc4c18c7f140e2f746958467066601e41ab822305d64ffa4c1c98308692f0e1ac901893071ecc6848c7f1a56260c2af853d08e21ecc9bc82571a8a2f7411185090af241ac44749838f6630b41998d2b1a12260c1a9836906d631dc5ee82d920f5260e1a687b3185a34ac2b68d0918fe41a43a088cd20fa062c11f9067038a253c081806913062f0c2c88150a11b1424057857904d21f3c44a507d98ee0b641aa833317ba41ee1118375107241ae3ec9388a0d31ecc695855f19ee1ecc616853d08e2344c6a250198446406263fcc7f14ba35963dd8a8e98ff31fc9a19044996332c43dc87bb0f663592822d04520b31eec3d98d6898ff416480e905918fe36bc82250598f721eec6b387b30f7631fc6d78d6898ff416480e9059208a50a482c8c7f19da416e6488c9b17ee157c689c0af0a12344c2bc50598f721eec6b387b30f7635a4a1487bb184e349469f8b1519da157c17580af196b142486f8578996332c43da87af196932c665787ab1961411665987af1971407665987b5196d40669cd8daca01712648eb4fe78a2632da5c8cc3518620e546174aa395462e445624aa380ee01e45514fcd8db21b5c30786069f970d1c82c4fc7843a28da7e1c715295d3ee65378fb788b229da7d9c5fb0bde0ff27d6c49909d6011c8a04fa58a26341a7cfc35515813e361118bb6850b0a141544f61828e1c5430c936e921715544854f518abe100c22c84509e9312649794b9180ea2e42792d53719771cf465d4dbfa43a071a662c34f0a4a127c3d1872710f129ee2338dbf08f63312520c7290f0528ee51d8a4114f53c3e18e81c29dfb14245754c6198c2019c00e4a6da43a4a240e54a6b94d6119422c8a6c94d729c42378a6a99330ff41fb85c507712fce0e481c7005e26925f3c03f21212eae03a807717552bb632b92231e8926ee5f389bb17e630f255acab515d92f9e4dd8be697eb0364068801c97cf0bd41758be697e70bc45ef4bed97da2fcc65a86f7192d2fb664c8bf50de22fb2777c5590e7a24a2773c2610b36452a1b7c2fb06dd3b8e2848a7e9ccb0d34198940503161a42723c55f14ed388629291f894832a4437b8a409bd70ee41fd49bb85ce26ea6e8c25505a933e60d48787217610f467c84428cd7) (q (ReplayFast.packedGroup 6 0xfc430284f101b23e2c0688bf30ec1332e9009195057213c25eac455133241a41838ae317122ecc95b935d00ee2f5499e41b5819e0224081804b014e0d0436c86d7199636e43089273036a181c835830702ca34545fd499f811215c42478ced213d177e2b881630206033c02580a70682122c60c80891b72336436c86d7036a3eac4cf83072402177c14e4cd99832427a5eac6c9110a51aa5d9c5131a512b8e2b090a0955b169cad38cd08ecb181c4a74761820e56242a98b888e872f5481946058e861d1466c4379a48605d20d5cae3176601dc55641638246033a081c0cf124a033c1bf824319da15c424780a70c0a040c817929b03721d945fd41038c0a033c1bc857106fe090c676848f014e0d042b68f5d2932048406a816317f600040d585c706623a1430f859b0bde098475d81450ec2040a302c0cf06f215c41bf824319da123c0538605205e4a6c0dc8cf7270118161218ced068215b4a4c812101aa058ca46860507fa523427483ff200e00cc081c1032071181685f86051d62260e4c18eb299bb2c243da8b0c8fff331427a41038f2206e40d581030ffd2e1e00c8d768097033c0258925824602223d0c55f24dd13cead58fae84f334243d58d06839333743d78ce2820709e43d0404ba06a033c1a0804b22a217b408187570d22063c7a14103809617b48a890350cf6029c067834101161b0c27995070d22063c0e281c928be0ab40678365064a029c1a08377133203ec0818add27d24b9c5da88ad1fb6531a156c94f06824e441c0404b924a022c0678571068240d41b083812a0e52645c3848b0d7e253c8608f611f160f1c02585f9055a3992860c94f03920cac73285f919ee4cf25c3c6db1b72197c4fd89311ec23e2c0254925aa0e029c27980cf206a022c33d8341024626648608063170e1b6c32f893115ba41a47ed83fd183224925c3c57108aa122c56e9069124a2e247ed855307da0f1c09992e6970b17dc58349258ac215e42d3888920a2217c87b8b85124a2e1a279d06f0bea13ca860c67b1b72115435f8add20d2253c0e4856106560c9c73285f70bea3f6c850c5a70af2222482890f7171d3f6e2b084f1017e144c6948077021a1fc43e594d71f4906c61bb81b09f5f3ebc0b88fdaa0f714442898ce4a0d70d845214b858ac22e12834c53f0a7a34225c2cdad21ee2e12817d02f15f52f563d587b517a940e681c87af18e650f45ec503997a650f46365035819e090c0454d3b9a761eac3da8d3ca05f158481789c120672f643d78bd2a05f15843da87ab13822f5269dcd410f5e34ea4d1c15b13460cc22c5c363047a0d0487785ad0b16056c7b04921847a16b40ad89209fbb03b470c49a384ba05744d146f58dea2bba66cc2b119b11a7e24c869e9f9317049be4fc18a4645127dfc66d20c248840e34fb587fa0fdc2e291048c4f164c3134fb1a93250e42354fab9d0a33e47c88eb30be6188c2e38e4902f239ca7c8c17f1ce53e2e06c8f61978203ec0688f8a9a9710bc0e341418682062c4ab83630dd215b411e8d4b113613bc276873d277641c49848141038a00240a845b18b623e3c7d881711fc115ce03a857299ef3d8403a8cf69ec32b9c03c8aae9ebb005c00494f308d53d0ea3481c899f33a1467c8e7292ff15c44bf8ce09ddf119c23d8d249bd744ec6f545d18f1617443c64bfb97f6392271fce491c7e05f40b78fc09c7f400c0b88fb484f309e41984dc5a19234fa6add21309d5182611c86091fb5352e11e9499134133ce11e818b068249d43064bb59cea39b40768e129743148c2968442968b163c8ec492b8b26166c31048fda81e13aa460cfdd0f3a40cc35090388f3b1a6c35690348ae701dc5da44b58a6e18bc33741d98dd214da053c0cf03b254bc9a192c50ab2239494d87011252195c05381e19a920f141fd40a7819e07641a084b52a624b143808eef253607849a1942918b6048c2b9818b06c6298c4a386e904c2438c05384ee8ae723f42b88493256e332c939895c896b0764067929b0cae156449492c50e024d0ca14952f18b61e441bc879d037a1db405184b51a920f146a544b5819e0764a97934318b6048c11e8571092623f44958eb083b3033c0ec81230486248c25a861b0ae612045a2889b174223343c184f11c4223041e391189743062c1a0860d038a01a488c80431b852d161b1818b04860d0465590ef000a0f1c1fe8dc327f515ce06781d9096a186c1218923024602245a29379256e15ca5a2c0cf03b2048c04484b50c36090c49192b7168a4d745d08cf31b8625a2679d35d0aa612641e383c507da131426386fb0166016a5d0c61b07fa0f145834b45a56e022430d8572960f1b647cc86908ae72c1c22a933d0ae6560c73a45738a1215cc5df89c115b701e456d4b078db636e49cc83fe896b033c0ec8243024615c425a848126f227b4044832726a2122c60c892b1293531c73a44b5819e07641218123068215c44a48afd070202241939351096a4d7458344b5819e0764121834112920e04193935119e630642b8848b06a6048c57e80890d2636e407d892b1b6e2e8405f8cd10969252606781d90486248c091857112924d745a2848b160e02241b1889b182e13c44668bbb8efe1b6a5a2d35d0aa601bc04a8a05175a48847c38a86960f154c24c848b1b7203ec263927d20a9252606781d90486) (ReplayFast.packedGroup 6 0x414487a8c90832b1ee43dd8bd282cf107c5cc40cf82ce12cc3d98bdd02ce1ecc25983571a1234ac0678b7b066a085c3728c2d05d60dd441c87d9032a2732372c7b306ae15c42c482630b5a27341718195277a4d5a2d6cc2d06de31da259c1670f721eec259838f97522edc5ed8bd70a7a157c43d8bbf0a1215e44458855019e4a6c58d838f146d12ce0b387bb06ae12cc1c88cf11a0a157c43d8cf5162a14242bc8895107a033ca148b4f14de227c60344b382ce0d5c3dc855906a2033c94d863b0966329c980851d16b229dc60583350312085c03082eb2626069a28ec53d06ae157c2d683350312085c28e80612a0a065228eca451dc60bac28e85788b5b0d5c513801b164e088c2bc82eb0666147665a8894896734a41308a93032a018446987d4844b15e496b819482cf324464280cf02ce273465c8b9d13262cfa0cac061043252220b3cc850ab21e442b6819502ce21ec2cb942925364b142cc863b0dda2f3c648955d0abe14f42ac87910af2222c42a886b22fe01743b680ad017a001c2058537092a12cc64d41679922157c29e81671fce15e20b3c88b10aa033c52e929b0c76059c59f4195819e15c4045848f19222e74124851d1fbe0654112451d8cfa32ca20fc7b5172d0ea629e87d50fb22154447841f0a3a15e2130c7b916f1089e0578952832b089c10c8b3882c755ec5ce4141949e116452840c3a24a1c54010404f88120652025c0cf0186012c11e834106c60e040c584928097033c061823d0682062c025804f0282248c3ab94ef15e50506061804f019e08f41a083630702062c025814104c209f40b14261819e030c11e834106c60e040a0830682c70ea457941418186013c06784810282226c09190d10f7e33cc88c804302c62334278416386c608f40c583411296071491483308283030c02780cf0902012c1a0823d06c60e040c590ef0b5a32ac342800f002200143728cf308d6148c29780fb066248d482a899e809f033c061823d0682012c02795310c09013e06780c30096181411e834106c60e040c582ff1342050486887bf02c633cc027907120e618b413089470cdd1b961b182ff0dd2435c8b984ec86cb062c4d1426d8dca32aa0b1c363047a062c1a0860d129609b499740c3819e030c1b287c70096058c519d37915e5058e06780c306ca1f1c0258af3019e2c140618a330c36058c044824300964cf4571ca37142e01ec53b4a3386ca033c06184990486012c2a9935d160a274c67e95a893a7144453449438a262a4a1b2c0cf0186012c4e9836513322bca1b2c0cf0186090c3ab804b13da192c17f832706a60d9453e93511dc6033c121804b142e29340628cd108aa250cab449d3819e030c025816313322bcc02580c3019e090c1a09531133f56647718925942e29fc52285b314991ffe4cf8a368e871d8c81f461d946601ec53945f98a12274a061c0cf06821d0c900861d2686030c24c855110f21e8c32b80830bfa17e45718089217246222fcd2b70e85030e025861d26861d0c90080cf124a4adc57185f9217251342b680c30ffd2496025861d26861d0c90080cf0bf20d9449281150fa24aba582d201256e1f443a082fd008a537a571c04b293217e2279c4f31c911d0e02580cf15c61874091874295c7033c025857106fe18749a18ae3091e29ac5fd4ae383724a6a4cfca7721ea285a492d49927ba3ec23a1c5f9012a01bc7df458b878a184c2c5451b8fc21f8c435888d0a3615e230ec04b13f1181654787b5152517e651b8a8f14ee285c4cb8a6e8b171cf43004379a17e4d840e240a7999a1872025c163019e012c1a083631de20de40c580a70bf218141838b05014e033c0258ef106f20d0411e836302c6062c2fc8605060e162c0b586850b52181c2e6894b22323cbc021803f09e118167788363047a062c1a08d7b055a516c2d4932f16cd162e77890ef0d0a0d8c11e818b068217e42c58607060e252c9c845f9948634b41834379819e012c778823d03160d041bc8493812a01bc7b44379819e012c1b1823d0316029c2b8848f0bf2058c3df8379092633cc997911920e2010c88283fc8927012c0c580cf047a0d8c2b8848f06823bc40b18379014e0ab4a2d81c30c0a4cba1bcc0cf009608f42b8848f19da0d8c77885f902c6029c3df818b09260c1c679932f11860de2249c0cf009608f41b18ef1014e462c2494605a3a64c241fe45f9819e012c1b18ef10b5a43bc2fc90d7295233b42b8848f047a029c1a0818b0c122bec7028d831ce638c403b8dd30472031462a449399da15c424986048c131e4494d8559170d1816312897f036a18246b3404b80962494067404b809618144cf9343014e1d0c24281028e871d0c10f8dfd00f206d4694468b843e1a2a302c0cf0096267c3028665129e0d049a88095140a0cac1938381242e22dc369858f1cc918164cf804b2686029c06785710e86087c30284911e1a3eac6dc807506ee01b4033846b15f505960b2927b0be61b4a4cfc0a700964d0c06782430c0a058c81747618cfa359a302c46708f6348c3d58d208bbf31bc3d58c6c836b1ed43d58d68820701bc6dc40d9874a0fe2025c103019e012c053816301b21d5c4cf8d1513322b74834856115c6144c4e08bda81b3029c067804b02c6040c4cf899915ba33dc04485df068206d45ea83610702332c99e86c90c2e))) (q (ReplayFast.packedGroup 6 0x158429e82f926d61f6444785790a2635ac61582898c8a1a2a127c5710256158417782890096181400d89f9068a1e441b1853d049e4a6c962942903c61c343808a2b24763682127c04b144e181400d89f9068a54bc3c883630e820bf4a9991b5096e0cc41278a4514fe0ce409e82ed21190bbe00d8fb7048214f41778f4f06c607046f58561149a43dc062835d0fda1fbc668881d1056274c30d834315fa0b5c52282a786720a9c128813d0e5a546c1354f4f868654c26f5c04b144d0bbe12083630ac2012c5798791068a2bf494d92c50cb6193c3768a271526144c2bc88891116414440e90f7149a1d5c3778a4506560bbc32380af14fd23ee1b3910e8c8f09041b188fb1ba61a143a282d5041602fc3234dd3907e23ec0ae830697371a145cd4d9582be082a6b9d4ed0ed9348e00083649a2b0cd45bd4cdf959a1ecc5874c6d85f647ea5f9d01d0f721eec6b34bd39a521ee4648472585da1c922d9c5610b651e76039879c960b222482890f718e128b63da8cde936b062c5b385cd00021bba067d3ef0039006e00d8ba9136a006c0678b052a5e28b45eb8bbf08de14240258a37163601843218233075202640918cf6945b033c4da8b0500362f4c5c0804b145a28dc58d929b0c761a2a516c45908e228b2582c01b160a2e8e5ee87af17ad2c1600d80cf160a033c00d8bdd068628dc0258b1b00c226d4259856117462e3c87b87ed10aa4e1c5db4ba38a7a54c4109827b18aa2e8a582c123155d26d600d8ba90036076c0258a3717e62c6c2388061253618ec4a1c3a926d51a2e030822b26d64fdc0d2451797b61ed45eb41db97b61eac5ee401b803614f406781db024615d428b89c115b1076e29e8a6e8037006c53781db019e250ca9784b319ea14243454943803629bc0678fa51a2a1a2e2d38c6c844b2ddc3da8b788037076c067801b0d1626d44a1952f02462bc428482249287033c0ed801b0d1626d40918c19044b2b9c238855f04491a2e25980cf03b6048cacc89432a5e3b8c3454943819e048cacc89430d1715e444490510ffd006e0258a2708e22c145bc952f00361a2a582c04b144e11c4289868b8b4e2c120edc0cf03b612cc3458c6d82462b62345c68b14dd076e02580cf03b627e46368ced82462bd24c0cb7b13022dda636c9b516f61ebc5bb41db819e076c6768c6d1a46048c5874d23819e264c0918ae698db31b40674ced80962c160918aa083b7012c67684b3019e15841af8b051a4643dc06287ed0fe21fbc66887cb105614240ed937914fe26d400d41db818a0d7c2b080f9009635cc513807503b535ce1af80f9136a2a54522878f27f9076e5138b7b164e2d643c7833b05ba09440ed94d69a4729344da8b2e960b0bf43a0836100962c146918c551a5d348e1af856101f2169c6688579144e2a5405f888b03120cf43c79365059d2c161a1953105fa1d04025849925c6154c582878b18de1b3c5fd4ced95e626d48524ce3818a0b9c6d24c7598e21ed463a4cd9984e1ed46154ccb9a0a1ebc68441b5836a359c3d78d6a998b11646954cb598ee1eac63a4cb198561eac61645b38a1216ca655c1550715320e1e28deb09e131be8f49245098d09ee288827b2a252f4e3889125237e0bfc5e982c50d961cf43c24c558e823152636c123142d315617e88129833144c5864bf38a262f6a5eac7ab1a5518de31b840a97a70d1438891bf0c96070417f832525552f0e2848d3e9737184436c4a6b88e229aa31bc63706612b8e67b8ae289270d342494b87983255a25b8c49919892d961198d9493c30d2c4f04a7b8f1e3d3a2ecc5310bb1298699d8dfc8f43332c95b479d88b21e82359c6b30f39293e53d8a60851333b45354277851209da4fac32b13e912de1b084b693ab32c45b849a3a08a439a15fc2bf212526861ac8f9e933f192c4ea49818d2626024a9c04b02a5249e11e90c492370d9c48d48e38b9e35ca2ecc5270bb1234e280914c913f0cbc9ce47c7929e4e423e1c597124d1b962b288e28a3b0d5c1ac8aae819f033c259cd151f71107e3d98d2a82832d940a04135869604d43d1438f88b2322a067c0cf083e1ecc5ee841f0f761ee4067838e883f2e74067c0cf083e1ecc2598d09161e34ac2b0853d0ae216243d990f520a222242bc85091a8a4de461682eb06662f0c4e644b38f761ee437287c309661eec3e187c710f6142467a8d0d253650a462d863b0a3912ce37287c710f62c542b0857911122254828883d21ea0d5ca148c5b181612cc5ac47c79a0a4b2429e856106ae34fc28485590af2329c44a8c27107a0bac199821d06e91f0e1ab87bb0f720e446b387c70aa220fc4808c2b16f20bac199821706ea1f0c41947c78a7a1ee42b08b890af222243e1d05121ea34a2372cad9161a2c2429e887b15e214243728d6f0af11b961ab8895107a50a462d8ab9154212ce17583331385107e06784b30dca4b345668c911906321420f85090a22411487a807b1936100c3f687f10fde32e463d88cb0f9620ac30d84531ea219ec1dd87c318821d043e887830f1645bc15c86ed0e061c4c2c5901700422cfc0c786530c711f0e65c878f06be03e4062937917ee0cec16e825103b70a8c0ed87c28dcb2e6c259c4b3190a1b94648853d0ac243d44cb90511966222443d955d0af11b9629e85611fce107e20f85788967033c566441f9112) (q (ReplayFast.packedGroup 6 0x29343ab82f9096e09040cb8fa1001e1db417b8f2d1ec936a600d81530a0236a4238853d2b3a267e2bc888f0fb222343f1899e9b53006c6b9929b0c76054c42385012b3a4b14376853d142e289c52280c71b430ce4178813d096615e4668888b061e423a423c50116f22a4c238884698df222c6374d738ae2162409190a5138e5674280853d15e6328e2388b04938f271c6ab445998b6116400d812325ba2774280853d139a11c42bc888d0fc6328c4588c4099bf1bdca884ca38056328c4e6402b847e00aa651cc910a0214f42388579111e1f644e88b9c80570da41a6818b005527764ee8ca2990f048c2c4445998b61162641c5010a7a2c3c63b8a9518db031c1ae847119a1303e44687e31161116600d959d0ae20c6c6078cdf1922140429e84590af2222482894c31399303e280834d0036303cace853d124631b457e82d7128631be25985789287140444687e3128622c45604943911a1f8c4a14c6d8036303c49180df2b3a12cc57180890a0214f42bc888920a231b456080c91e0531b687b95592691306638b878c981f567456e8c191aae303c6954c1995ba56744e387ab1a52303e280853d08b215e4444905129862bca59dc34720ad283e1198b3a93c3095405d89e1026124fe06480c7141d225e0c888fa862b0cd41998b2684d30d1c0c5893f112d02de1998229027a02dc18a8268976701849c28bea96bb2cd40309385190d00ae0158a430cbe181c2d493f486cb42cc05e402b847e062c1b4834d1e8e253c03183650662081c040802a93a711c429e936b1a262d8a4cfd36b16f22a8417b8943818e03d249cc12311622b045f480c71b2522c6064887a8fbb02bc46941a3867208b4176813d0fba068c02e83151ae51f7611681a48b1703240638ac0851f290c2d4424fa98a24e432d864f0b4905263c582cf059a183c9f5401b8fba093c00d8391051e1ecc3dd8d091a0a15641a8899f258a4c046538b4f0dda2c5467a8c0705d602bc2c58149189a22c440e883526ae29ba2c5c5090b2e1a140ae858b170e330428d9370851f093c3ee8c8482930d5462640d18e820d9c1a482fb123609548928c6d20321ccc01080d1110e4b040a4801d051e064413b47dd82461f7243dc2e501e91f7643d87dd049e29bc56c8d0508f615843d78d092a5e50a458a8cf51a26301a43dc7dd049e341c3da8d048fbb12cc00d8241049e1f74091804b1e9e29bc56c8b4f189a1584115948100ee33c23eec1230036093c68387ab1a120d1457e8791048229bc7d2804b169e0d8c56c92c52536158431d864f0cb61f742bc8b1510f61bbc195819117651f7657e824106c622244459051100e43dc62687570dde301c0c387dc90f7136c18347dd867208ac09e81a28d17359452b424f896615c41278c0f1346012c29e87dd04f64b1494d870f0e2218ec34587bb20b51a2e613868b151d1f761278c0f17e519d669287b51a51093e607824f0cea250c3ee887b28524a6c31d83a88fbb250c030929b0c761f745e949438a7a29dc98a8a5d0abe21ec19a8a7f1dc615e44459429258a207452286ed05d62d72423c06112851f768bf885d0fba4daa33ac24f181e012c29e826110f62d645b1855f285219d2127cc0f0096093c29e85710b1227345bd89d3108e15e4284936b0faa1f6442a8839183232e46a282f3093249aca6092f318dd211e2af841f108d30663d9938719212dee59f87b316f5303e091824e960b15e44e9cda9111d211e2af8c9085df44ec710428984560692127c5710256093c025828919ba2bd4a148aa1142e018455c87cd16110a2600d824f009615c412082ef09023d3c5508847142e11c4587828915710bbe56e929b0c762a8450b847100c230644a1424f8ae2093c095427b967e1eec5bb426184c22cfa127c24f08e21584025853d05de274c13d952f190650a45c68b050c860ea2582c4710ac214f458285792536142431d868b181d320e4e9801b04f654bc3c8824f08e21584025853d0e820bf4a9991b5096e4a6c31d8b8d07530184238936b0d160ea42848c12971b2d8c33acd13164d09ee4e982ef049e11c42b0804b130209ec9b585610fa6414487b8641971a31c213dc04b1302018433a84710a7a006c2b8874105fa3d3c8da821304f625fc3c3878b0c32184c1a1906b00421e5425b848f24a2392409e86411d6926062b8898093a70bbc00d824f0096191c025822508e215844e98c748c8f08940da879108e24a6c962863b0b9219cc0c984b70d163362177c01b0ae209041778f4f0c8e211ea97834515fa4a6c2cb88470cb61b2439e8c830915191e00d824105de3d3c1b181c1049e11c42b0804b0a7a0d0c57e864713a631be63b828917d1191e16b8561164e2cbc689825121ee03141ae8b630fde334424c85531056563463782a30c3605544b442ef849e006c177834515fa4a6c31d86471ba601842388307107e36826e9c0612536193c32d863b258a0d1457e879104820d8c23886ef065606445d98da19712250a5d9c24106c62eca323d29b0c9e196c1a28afd0f2209041b184710ac2012c29e8b790a2615e4444905121ee2cbc17c86ef164e0cac689864716c52ece0418dd30d0a1d1416a905f04150bbe00d824f08e21584025853d214a0d0c57e82ef196a43dc062835d0fda334442a85131ad64e1c5d949d3a1ee36a43f842ef88e2) (ReplayFast.packedGroup 6 0x238673a88e11c251c662fa80208c8f550c32346698cd21c647a2492f850e1db2492c4b72151242e18f8dca87170be412a95630c3e51142f7838a920f333488248fb97a2055c63548d3832641e243ac2f5133921be19881fb05a9199e333890a90bf0bac82e8260904f45b416a480b86a220323eec32506560964531440f881e43d23e7c4f11c4224c443c479d8b22188a3bbc6150b511c462a384c88dcb185432f86da834b0694174880710e914e629c83cc8c9743bc997864a855b062c1b182430682198c49782ad0b09192e3df8cf28c8f48b40e545bb861623ec18445399b1a12da27dc18b06ce2daa25bc5f70967425c105447187fe17c41fb43918676241a13cd35d026649e400e4141a96622c205bc141016e341413c87bb190909e605b81411a0a006c67d8ccb0f6a341ca978cf5258a50a43768c0714de02bc23d88d2816f050405b853f1a122c549648471028202dc29f8d09162a4b246838351003633ec28085190a722b640638279189a2784603857510f224045378b4f25f604f41158e490d9a3e3a13cc35d0e5e137205bc14104f215644808b4f06a221e431d87a30dda006c67d839108e2048c65392c9190a301c67a82eb015e5444437887310161f3c05b439184f215641a887a30dda006c0a08cfb15b212cc64283912b2a329c96487ed180e274c67a44b38282006c67d84b302822b6413c83510ab221e43c8801b19f6341c53785bb180e20fc67a84fb189a1d5c25b82f904821b2c8808ba900ea1dda2ddc14104f2341c00d8cfb15b2031c2ac8901169e0d443d186ed0a0215746d04279828234243d98c8504f2006c67d8123096729bc1a185010aba2b6406385bb180e12045d484b30b4d16ee5378647189a54c41208d93175216ec3ef4647a1ee14f63f787e310f511c6091839088df1fbc3f18d9284af192c38841418036050412b87bb06da15c469a8bf3134615641a892c5194e4c043768c271a7e02bc53588d284c30bac199837484af095c13092c928524b14376929b0c761564480853d0036054c2ae850118de14f442a886b08de45fc02e876d015a4b0c5b1806114fd098612b929b0c76156448081410f720db400d85711aaa098428086470dca11c498b46e58aba0db429e8579111621548bf8bd28c8f018498b446f98165444686438f85c60e3a207d053071f0cd41ab89c284af05041b6825708e2273212bc1410f66006c6ab838f161e14042ae836d0a7a15e444787d904ae2dec1b6936b1399095e29e87b31aae14042ae857905e62224413885f1a56103c5ee825706d600ac11f818b185a31dc128835501920a8c0aa8209040e19ec3ce440f8f6634ac6ab85010a7a15742bc888f0fb20db44e889cc871f1ecc29e8cc50dc9050600d8141081e191c2ac8351258a34d45f98ca726021bb42378bf1192a02bc1c788d28c8f0504822840f8246050400d89390ab20d4496286ed133e054c2078bf319664c04653846f88de1f72207ca6b003624e40a992c50dda24f4ace853d0af22224445888f20a221ac3ec8647285254bc29e840f171a544449246478036567466e934921ee0d7c63a85170c8e18124cfc1411272006c49e959d0a7a054c535899e93a721aca88499fa58a1bb42ac899f17e636bc65387dd99361f745fb499fa58a1bb42bc888911164144435899f19ba50a46d78ab92a222bc24cfd29b258a1724376879126920f0487b835306be01cc4cf94291b5e1c044e9823d0316298a4e9cbbf2a222e024cfcc751242145a49ec5010a1234d469b952f1a6524e600d959d127a140449c899f0a7a15e444787d913f24dac4c049399272267e23889f8927315c44d18af5003624f40638501036a567429e857919a222341af87e3174608f44ab8f4f1271250e69287af1a55211e475810688b330cc1de8c2e875303240638aba8283006c22c88470752048c96e814128522774a1489cd16f611c429e85011609050600d8459108e0ea409192dd0a7a054c280894325364b14964863b0dda267c0a0857913a6222c51c88551765274e37685010a7a15e4445885510d654445ae8a52933f286c58e8b3508e21f724a1c01b08b20ea409181530a024b7429e8b7b19462732492d36b1489103e60989d314fd0ea622c8847086a006c0a98501068656741d4942909020bfc2078b2f1906250c2388b87142e2934650861b1832031c1ae87ed14fe232ca418bb9202d103e240942906864b8ca988213133e11c450b8a95144e29fc6508a3701f20cf432284970fda06246d98807081e069a1d4c01b02a61404ace8c6d2a5e4a6c31d8d73165e0ea44924d738b2e183c17e873f0f15330e166825b01b931b600d8153068656746b98b2f128611c45c38a17149a291430d80c706ba0b7466187ed0fde207441582a69287140429e8579133e250c16b8afc965f140429e8aa1144e31b45974d7386860bf4a988afd0426267c2388a45146e2a545138ca1067204f40c4864529221fb24cfc5010a7a15e4444888f20a21f644cf936b1943285ca5d8a36933f2a84513936716351c461a58711237e0bec12a92aa908f116400d8d73108e048c96e826119424a6c31d853d0ae24c5c23880610af2222c42a917f1921211e22c85710256006cace8d73253618ec29e81530a02211c6d48dd308e2267a6e9c83f02a6140494d864f0f22285c53f80c709f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164c2c7875080970b84025814903aa0be419e875704260cfc12a8361105202dc268844d162a107457a89f906be4d2403a898109ba1fc40c4872d102a32ac0ef441d889a0c342ab92e30eae0cfc12a82ff14be518c4d4868d0882110c24286cf253a1e3219ec2e105f207540a4804b01120cf406384d101be0bfc280841d149a01d4781441d8112031c1728ae31dfd0cf628c84d10a0202dc19e841d105202dc19e831310c2285c4458ae68a3320a426880df0ae91376063835f0a0206fc26e8dc50a324db43f5897e8aeb2bd44fc8075018e250c0458089032a3c1429f890486df552c14942f980961404170833f029207542ba835f018e4d243f787e306de095417c87570fb602dc0da8243061a1ee23edcb5d016e4d0c123875686df012c0a481d505c215d41af93490fde1f8c063850106de21ec65a436f83aa012c26880df05c215d45ae804b018e14040a481d501123c0c03d807506de1ed45394575816e2b74ad78cdc89b7032455f87b518e1113612a82ff28060d8419f8095280a16944d4441d8e2e0bfc19f813101764e0c149832504b20e047a993b10b1e1d443c2433d848627b419393508097054c02589a285372f54694421b9a8a1eac6a141d397121be40e987af1785074e28981d31ad5012e1708149043605240ea801b2b5e022414d8a33003656bc025841d089a15d49bc833c883b006cad7804b26f215dc19ed0a514021f6a14dc089003656bc02584db14fa2bcc17f8ee32b5e2bcc044804b0ac203e454a878f15c629dc3ff8a2720a2062419e88890af2117c5348c55083a293478b82130535136e00d95af09b611342d3c53f0a76351226dcb8905fe15dc00d8b890ac234bc03a835f083a084c9a5444d8ac24fcc82888890fe2205403a95af06be03e43f5897d0b4e11545ea8d2905fe11343c78cc916b231540c48219067a316414d8f16889b56bc5ab8cc7089a186c409867b11be1b42226c219225d086e02584db036a27e49bc89811286086c233844d1786169a26dc01b0df2136c4e7860500ea08641af856127e61fc440a912f171229d42ba89c094eb15849f990511112169c4be932294174844010467d95ce19f458449a38292075450589a294e31b5c36c860f026d282e0258aa1142e086400d86f914164de4578850910222b9a505d3790625268e17081d5134633724efc1372099268e0ea801b2b5e2b72445c219102121865058a99043e204210ac189042a4a822fcc53b0bf11fae23b85a68fcb01ec03a8a748a2f01ec52844658c2a1e0a226c53f0a7634f21b7c9f700f629c2189c53f0a762bba0cac5010329059e24b80c70a1214ec2b080f908ca15e4668888911160c4c8288861103211341e041499702059c17081d50fca2abc28b81491792031c280853f016e158417f833f146e0dbc12a95311246084c58d833d061a4b8ca318bbf015a03c43ef87e10fc64144403886b111a4d241e092c30af20c4404794be86df28dc0638501155a119c5db41498a2e2abc17f836f06c209543a0814886df28dc29f8b8f139641444449379177e14241b74195832a530a3f2c7e502cd1ee69d994628a2f20a45d142e183aa10d20edc9df1739059e0b38517016e56bc0ed41958fd625f20b3c2e1032a059a170c0b70c9a0b843dc89a283ab048c0ea436f92fa2eda0eac36f03aa2e725bfc59b18712dae9a180b696bb56bc05b436f83aa0dbc0918bf695773014a31487d8c2e4dd227bc48510f9113622684f693ff41142aa8aba91630f543c548a58e5e29321b7c12306dd20462338079114a25f21b7c0b706de0d2c2aa941b157622c21b7c1d5139a0dbc20d8501197214fc6488da308ce27fc4be436f997214fc4e685710b12012c1b7937916f6310464d81891922368c284881112f92cbe08a91c0963b19f464848b1916202da06ac56d01aa1e542028866962b14d463449cf86964d0c37c941b044920464448811139d2c163dd8c269577329c82240b5a38202d4054918293bf1ecc5ee49a38f662f623b0c7611a512416695867d1ad122560c6909c81ab15b438b8f250932241465d878301aa42d427541d38a2214042848ce703a6355a0eac89503aa0db41c78bf29163506c5f9489583aa277a41ec46718ad1fa639d94008f8b1ecc61645ad866e34520eac7bb03a90c6e056809483ab07541b680b7139a1be452241d583aa1ecc1b685710636268c4148c26863702dc4b8829906da15c45ee85ad185a0c6c3e2888f0fb234ac23380790fd11f162808d2b12fa14ec9718d4483ab07546b2838f0f8907563d981d5184e4164414cca70aaa02da0eac1d50fca0e3c5bf47e5816e1be45ee41d583aa30b41c7c971016d075605b86f903aa223444a87e3107a0e3c28088b118ed0e3e1b6895316f60e3c63b41d5816e075428086f9044631dc17180c9105215d429d8d45026203d402e87e49053140437c897d1a55075637c836d054a4de46a285090a7625f420f41d3920a35120e8c0f9018a074408581d503a620a2477c35911dd29ae95292410da5298e5fd86af2b79032e0659281274523fe21f90cb075623fa4eec9dd1ca5260e4c195a293c30c7c8de49dd9d9605c4734498393060f941f58e9893a73acc75883e31d45274601883b4938704f454e499fa77e566a4cec04701b924f654e813d1565238e471878292733a3476080ed1c3d) (ReplayFast.packedGroup 6 0x1cbe65b872f18811f163e28bf68f7304dca0547b38f1e1bdc8ff40cb86ba032a323d22f0c8d19262b386488c130d343044163aaf2058a10ac35b04291eae2a18cde8f4b1af46314143aa16050a3abcbf329410b7e1ac82de8e2b0d1457e46f982922df2033c067112909b6195826c8ddf0d9c37746ad8a76344a28dc53b0a3500663c980188d4304f46094675827a3042333c67d155d18e61a2800b29a61e9432a861320f9120602084808bf304f41158f9a85b70ce409e82da8bbf33c403b8a6e85b70b6ca7442df86be2e72089c25105be044a2dac20d02ba266a22fc45f14ed16ae2fd918e8b4f3d6c7ec84d51fa515d67bc903109aa407a29ec1e31f1114664cd863889b700b4a0541358ab24a6c3278134899b14fc29d8b60890345cc8a585f307f911d601f94b488cb15846b744358f7e084220fc37b032227ca20ed2ff0da10e2e298863882cf3e44759404b8656429a006c00d02ce098c02580b7124e08f4356416782ce02da19ed4650ed907062d4825505f6246c2d5813713364842006c00d0869059e0b3800d04c6012c2b8833d0716070219fcc9b0f6635120e0cb890a0219342b889c70b1241ec19f81c115f90cf60b3800d04c6012c2b8833d07171204095433d801a15c4095833d02ce1934131804b04821d5c1c54399949608ac596438b883a32d219ec1670c9a003456e41d386ce056c6e841c982ba37420b3c0b7001a15c409581670a7e072419e81d302a6003457a89f9032a250a0b3c33d1ad2072419e81d305fe00342b8816701764b8c9b680df071625aa0b3c1c9067a074c0a9800d15ea35140b3894283a7098c025800d15ea4de406889f91b8a074c20e8c710f5e0e6220ec0c50a7a272a1ccc47b01c231da1c5c47b08ea299a19ec829039302dc0e481b485c314040a089ca839300342b8812b0ae2072419e8a4f09223ac20e4c34b0f4a098c025800d03920dfc1b1833d0caa155409a82e102a60e641c5815d206e17ec9eb439981be136c71942e183920dfc131804b06c60d2c3d286550aaa04d4170815d0e8a40da170c00d19ba0724302867500ee3bbc2b0821326960d7463a41c984c6012c1708571067a275419f83630702140428985090a2234ec0e481c113ae354a19ec83f03a50b860068263009615c41708afb13aa0cfc1b183810eae0b5c19e80c51e12272a0e4c1c90f5628b2170c34b0aaa1e8c2b881d50f220034131804b02560d8c1c0830d029e0b8413a83310c0a252486995a8867b177c3da87af18e50b863d292c5086624ba0eac58f0b22199a0e0d427050e5292070c35d0bf1035611b822d1435034e0f7815b13550036131804b001a034c60e80b681a700341708263009602dc4ab89fe816b31ec3d98ce6801b02dc006883f05c2098c025836b01a612044e6836f01aa119c20d813113c60c344bf805d0382084c05a82d701c202fc090852b24d5070600682e104c6012c06980d526da14e4098805d13c620fc20d8481139a0dbc2338b7b0e2e16d416b822b01c239cc73880c908660ef4a2c8c4681a70b8409189fe801b02dc131804b001a020403f82e106d61be4186812311d621b46028115015614cc5fe81e916f6273411588e0801b02dc0e0821305c2098c02586f90692155c06981d502a61574091824d16f627341b78467001a0b5c280833d00ba041c05680f70fc622342d38578867b14042ae92d501c21f64064888f0af214fc29d8c5c81c314044f2400da90e0c340ea80d306920dac070800d0a32185430786cb0d8a15d412c8a0a81c3521c18681d501a6155c1a4836b0e2a1c140a785a901c20484296852f067a0844195899b14be183c44e92cf1c7d0dbe20f8c90867b16a41b581e71806057c19e40e18b5250bc070804504225234307899a838302dc131804b06d60b840e086f906de0bec1a481d5061a521c8228399099a244420e86a12716096450185a90ea21192350c6f906d607044e6830d0aae36e42428d2f0fd513368f9888b029d0e662ab83490e2a1c1414388df0f0216a4a08810686df0b8437c826300960dac1a480d303aa054c1b783990d421e1a1ccc7150e0a16a4106899b0c1e1ee21b7c36b0382411217cc91b0e2a1c14443899b026e16a490840b58a9e1c5c1b580b5024202ec295836e816b0dac38b830d272e0be48f493db016a007402294a304210be61b5854f069204c405d89f51a5a046426682f9073214c4363843a8b6b278c2a7871706d602ec18689f50b6a0a4c9d291e9134516362c6954893473274266497f965e21b228cd3d30a3206249e4496b892236da27bd22d09ed2416853918e91bf1c5438287810b521b6241ec83d1495222e0c48782801b0d243c2800d0312053c9e993db04b216a4a3f875090c33b1471984d91d491fae1a481072b1202c443647db8a4a4a1a3dcc5012ac9034e12a836b0692034c39988868d5b062c24946a183124f4c1958259285608322dac34900fe02044758aba8aeb0cac1908519aac64f4a27bc03105290b8605b82e10ae2193464342f980ca0c3411f931d026e1b0417c44dd890a2e6c09b84f7154d11367ba84d9203510763428d9487330dac1a4830d28ee27d4aa9886d13d625ac108433d826e282a17cc0fb14be16d4a3f8c0485c3048c5f941df9fc6077c34d86a12075077e82186ad207907561b58399061a21b4a43846a8313)) (q (ReplayFast.packedGroup 6 0x54bc0da856100360524962929b0e1a076c23d8c13164e038429d80b70a122fa400586550af20bf42d2815d111e223416887d90fc602fc96a885901e1076e0ed801b184d05260da801b029236b43f8881500ea09bc11281db048e54cc13d8b23042a2f9213dc56108f62702137c1db00363362112c1db00361eba0edcb5d001a076c10cc1230449076e00d80b7196204240ed8b271246254c44a8501018e1fbc3f1831b01e1076e08481b5003632c40ed814904823d3c44a87f10fb208ac605846700ee026a0edc561016e06d410c8dad00ea1fc440a83430aae270410a81db083606d4233801b1962353462a8be083b7031c2808dad0fde1f8c0ed422580362ae20dac01b1489065609b84850881006e0ca801b036a31fc13d41b5803615c40ca8757208a06d43dd8a5d08f60d4496293010dda0a6c64d421b85d6261a0dac1b50036065482280b70ae21d5ca69819904c605341a89301043614240cc85f88437006c69f41b5832a006c3454195836a086c05b934302462a8410d81b5032a02dc9a18a272a5e2d8c00d856116a61ab210dc195036a048c10d92c50dda54bc137847b044a2bc414dc2ed015e142428d80f6844b09bc10d847b0ac21ab410d826f0466098c0da819910160654a9786a1109a0892137c195036a048c19c92c50dda54bc00d829b1dfa2bac09e82ed015e03dca56826e853706d496286ed032a006c11282fd18e2272c4d782da844b0bb409e8263036a06644058e42843702dc0ca81b52a5e29fc057853b258a1bb444582ed104621c43f39511150a048c50b85b326e2293453482fd0c71076e344943f01e106d600d8ced00360bb44fc80b70ac206d44c08953012a01bc28080c7015a327c6d2835f174506d600d89f91dde0d0c00d89f9045615840ca81b505fa1904a408077128506d613180b70aae0664493813d05da390a0cac01b032a006c0da80b726860894302822b068a15543d186ed03b61ed43e6805d0eda02b444588210fb23f3c69441db803606d405b9343044a04f4302822b05da098c4058d670a2621347ca41958246337200dc38f003502d66ac94171881006e00d836f016a006c19f89cd08ce157c356401b8436076c1208363016a098c1a1812315fa54c414d81950836254c00d8557124e0b8430d848509ba1b643c987390f061b8c19881fb0b6215dc27942e184c60d0c493812305c214ec29f84cd0cea13fa170cd4d08ca34bc3568d0d08ce25f4447888d0fb21f8c4fe80ad020e017404b92d500ee2a6a0cac1db08de02dc0ed82410246086c1a1953115fa0b5c1cc80b5053643cc31d81950a7614fc18982e118b90656280858b1b261f8c446855d032a15e46869109107a0b845724399816a076c26880df07320a6e53f8a170b66293210dc0b5043614ec5798b89015e27f43f1888d08bd02d614d85710b1202dc50480b50a22076c5038b7b04c604f466b8e4a88ef54f426b8e248537076c14d846f940e02da14dc1db04820d0c1b183810aa6098c14d841b003611bc3818477124e20442a78b469023144473a81d72a9e1dfc84b914f09e11c0e0ed846f0482154c1a18363070242941a18263124e153e09e84ff84562132237c24102460d0c1b183810aa6098c5798a172a62153c4938a4d018a56a4719914f03ad0a6e05b81db0482048c1a1829b2a621c0c26880df06c60e0416b8a090733162c2688539073233242378e290a7e08ac5ab446f8a02373427f4399832a14fc1cc83bd19cd0e667388e2f01920e620cac4670a0215740ca8579181e2b0214dc70302462b7414d80c70a0211bca61470383b60904091834315e6285ca9880c7149a2224a5989ca88ef1374381942688bf25f414d41db925e255c22f8c5b03b5117e4ab8b6b08be2044111835712ae254c49785710b1202dc1308501107220ec3ec888308ee0dbc19f853b12f920464ab8b6b12ae24bc4a9850108be0dbc65c853f1b82204216cc2d91139255e4978957071e076a4abc92f12ae0e3c5bd495792ae25ac1c7835708be086449780b704c220e441d87d9110611dc19f853b0a1225f41b74477941202d423b809b00f20dba4b5c38f125e117c10c8957197214fc4b5833f19221424408845e92d732e429f80b7141202d464885111021255e4978571071e1622497c0b712d6255c58d896b04c60d0c2ab892708be08ac497496b8686098c1218665012a4d44502894f005e0cac1938381242e1b4c5e38e6492af048c13183430aae249c22f8957154215844e0846716b1255e22f8219125f04f41768864924f1cac922810689ff157423b84ff0af1117e22f80b6914b2294549445f92e2117a444c54f1b25117e4e6812308bd153e05b8509125e153c53f445f946e285c3ff87ef20a21f8c44480b706be2bcc4e68557125e249c22a845f12ae106c62a8a4d05ba031407a495795e6186c2ab892f1c8e031c4ab80af266e29fa4abc2ed1b49249e72389270af124be57985110a1214045348a7f08361214a1383a125a21c0c4ef86fa924f14fc54a445f88be29a23f2c7e51469043656d8aa48133026491e810c92373c9c79184d31e3d237e11f907685d30ccc174930a8a2f28a428b8a10918b0ccc17488c4913b0ccc976489597d2272c55c488b867204f4176826e910f1a0c2e847af984e1ebc6164829863e567a3f5c14d29c229aa1d3c3a707fd) (q (ReplayFast.packedGroup 6 0x274e11f908a87c3274c52383e11d492ac685390a88bb7164c2ed48d3840e234c1054a2b8aee28aa556c2ed15592abe176888c8337066c7754aad85ee20ea413c367104d27f605784fd13f92aa65178120954f376c0748ddc954b18b497f8690953f1e441c74a9d8f222a6a544ca8917612a6e5478a9994ba2a363d88a9494eb29d454949419cbe250479880eb1e812a2692e803125e929f63208c7a94f308ec1118bd694eb2a3c3db8a5c94e7392c72180eb1c491c9e7528e8301d638ba00cc7a310f200643934181839a060493843578e460d5c3444a6b869a540a4d1c78f0d59261e4d1896b043a261a533ca671fde3fc41f58ff294cf299c80083e72011299e1f483e52005297e8c681ca94af15a44f444718c3e11c43124a5585e60bdc6574a4fa7aa11941804a4b9c1237ec0b88df894934d0c1c743e1948e0f8475e4a4793a60fac1ef8ea6941f283c6594a3d9ba225d251acfbd1f8a13647aa498d931a3ffa519c4d309aa3dfa517c31d283928b60638ca4938748b414a85cb1385288617982f705ca30f250fc2f305ca30c2509c1711c491e9e2e787a6941f2c745ce408381060082505c1bb1aa1280624c80db227642445e784c70b220ed24ffc5031edd0dc61aa837093f3126425080bc93eb0d9c60d49f38a96367a235c29721520f34033800508d527b601691b693cb397473a472f8e5e32924f1c7b719c9277e2718b690a6d275eaa18dbe93ab4b4ca0b40139506004a4e6c4fd1399273e2b3898e939b0bac05788a093971a2412087149393027c34549238b1e506243dce2b1c6603b470845538aa611ba432c4870db50a36196800105191c56123868a855b0dfc09181290d160224094880b02460ab44c089c90df10ab610f8e411bfa01d428942a7813e0a9c11c821f04561bd434482ad0aa90a9e18982ed0ab2000c189880b0aaa04f443241579b9e031434590f70fde1f8c43d892321ee1fbc41587ed103a0b74062835d0ab2055ca9782470006165c3f3860f054d055e12880c506ba0b7487b87ef10560a8c4c7830702ae1d7c3b38715048d248e062835d05ba02bc28f487192461c8a3b8c7b505ba1d6a170c77105ea0bc4170477190e20bac41d809f0ee20bd44b549c78b8a172c36d49c380620ee247dcb4526211ace35988c10d4e1ae48244745863e4d320e4c3670e8a0722005c00b11f526e600589c2935f002c4dc450f8016143a4d5c00b18bd1bfe00586fe9353002ca8649a580164eda4d1c00b28f126260058a48930f002c517498180162c5a4bfc00b155111fe005847e92fb002c67f496b801629524afc00b19d51ef600587bc8f83002c3e0495780162e2a4a9c00b17c525460058c4a9287002c622493d8016319a497c00b18d524a60058a789203002c64948f1801634e244ec00b15a122560058ad6911f002c55e488d80162aca444c00b15fd220e0058c8090e3002c654485d80162c8242dc00b180121360058a3c908b002c606483d80162fba41dc00b183d208e0058c209043002c510481580162caa408c00b1539203e0058b50900b002c5a547f780162cda3f3c00b16b51f960058b6e88fb002c23e47c5801634723ddc00b1a151ed60058c528f5f002c644477180162a223b4c00b175d1d9e0058bcc8ec7002c56f475b801630223abc00b1a351d0e0058b008e47002c656470380162c0a37ac00b1ab91bc60058d008d5b002c6b146a180163582345c00b15191a260058bd08ceb002c5a0464b9e9a3cfc0b88f3a8c87011c1fc439991d2417a1c7c39906df0e3c1b7464199ca1eb467346398cbe06d2302c18b29f6419a2fcc4ed235e13ba2d9c5a9133608322c2c50d19c515e62e091aa8aef1e4c3ca80208ae70bcc1728a468ae30cdc10e82f3294d0886110821d14ad15862a589288abf171c30f419d863a47aa0cdc213033606740cf8ee88abb0f3493085f10f1515560058b728aa7154c55886f1156d154e37986f48a9f153c3a1876320261d9c825454f8dda1d6c3b190410ee240521a2c345141e32ba29fc4bf00a601c229dc42f245d146e00593b9166d085e10b851780162e52289c00b127912ce14b84b28a23002ca93450980162cdc1158a548a03002c66d44ff9d0a02446ff4217801629545108217145d13361a689a51782070a23dd369004111be55a8b0a88cf1c8c32f85848007002c001433f827a0cfa232c73b12bd117e3b49040873335ac65b87b11acd044e03b8112871f1eb43d48cb286df32e43db8d68868b08ec1178b74867f4e1c42d880485371564962929b25b632f414d40039202000a0d2c22f03490c6623480610c86150442288f110ba0c644078b6486371eb461543138016308a04fc00b013d0b860058a55013e2fba16dc7ad1a850a6e87f82c484f71ec4584423d801608f20b0c00b02c109be111835727364d9a123c00b000508f609e8b2a844b002c68f421983160d1c1348f930385020e04191e2842b0dac474815d20da1fdc16a41db80de2544336860c8293237c0a4932f02b605740038b670b9a26220dac18b06ce290c2d48149847e062c1b38a4311be05746918607038904360868a1281e315cc3f240e1845e08ec54f40b79546145a00dc23b0462287a006c18b047a192a005c5710036002c00690450eae50a45828bf6801b0e3c005801b001a1f12005c00d043208945b5822504de) (ReplayFast.packedGroup 6 0x116406f8539075227fa148c56920de1a7a0a0c601028231ea117c897088905061888cc106e20d64148814108aa29a4664822f00c2508a0a0c43b19ce0504280831119823bdc669854106e20a445348061253618ec4ea8cc8862310ec673831112e23382188c2910876339c28089e315060c445ff443b88761ec4670443b828214042b4837105224d646648cc10a8a1914534806113a90dc626d8500852310ec5698a69168e0a4467087b10b2a4d0c6734291999214040a0856906da2d1c93f8a7d26b23304673833709a203e45348077282e159c201845d0fe241443fa82910f9620cc22883bb09d60dc46a7445f8cca219221dc1250a011046208876b0eaa117a208c41120961d7c81f44118eba1dcc823433d82ee2902188c12515a629a44188cc88283140426d833d02824b246738601062231ea148c501092a14ac53d93591981050666a850119a6180463d814117fe273426d414199aa0cf4669851119ce180463d83370a864a8c24b84fd0a0215341a4814104aa0bec0928ad30f6203e42b2959519c21fb443588cb1032100432080ad23ca0a4490e86ed0f3612c431d84111982121c21d464189fa0bcc450414189fa140426d8c4902825652300c1290a011446280812515062b4c5ff89cd0a21165e12b934e867b140419e8511825231ea19ec33d0c81136e0928ad2867b339466a8501024a2b4c1ac82f510ea56540569051106629a49ab8b4724fe02542ca8ce086230d6419b879708364d248288833100629a2144c3b1076e136c9ac42578a4a43f2127c56913cd06961e6859b0b32069210bce6b09ae389a0f0cdf309ae37720d3cfb3277d06961e7800f00223bb20bbc1a50f2e1a4c0bb8139150604a418041a582ee1e5c349813924fe2a0c40585970c1e1e2c2fe948c832f0b945ef4177834a05dc94d865b0c9e1694331866104ae085c3c88351258a165c380860f067a065c3b695730f1644640d381e11182255406e89f483c3165c10b860f2536196c32785a50f220d440bb82570cc6065c3b6878b034e18042a58cbd067a04a458882450db21a3c470857b21860f3a0d3c15d22ea0a720cbd29b0cb6193c2cb860f0b4a1e2c0bb824f04ae4a6c32d864f0b2e1114331833d258a1c041a881a50b4a085c3c88085032e057446089551e5a27d20cbc2572536198c32781770b2e183c127844506a2202c0948791032e2c44122829d28e106960928177a53605dc17e865b0c9e1694a9986cb0f1505de345929b0cc2095c1a886630ab24b1438086ed259205dc2cb865b0c9e169431d82890a221ef40d2885d100a1f9c05785410a12086c4398ea12a220e5415281e10ce9069694d866304ae18ec33092c9258a1bb414485110de208bc03081a506220c3c0d3831311e2202417580af103e54aa144c83d0fee24044418061108a20241444845815e207c44547bda536198412b92c50dda4b2433182990f2e1d4c34985110f7906961178061034a211449788350c7e0dd23dec3130f7a155437888f111ae08bc05785411176086c2c388732a21085e49482168c7f0bcc176883c842f1e5c34989430272095c94d865b0cc6193c36085a52a661e0c380863f13f6085c3f5947092d7267c1ff4943a5361b0432d892924fe4b14380863f13f604a4541880b162251c2494c60f0b2d18fe386863e91830d9c52b89ad25360cf42cb86bf02ba523c10545958b2a1ec467345958b2a08ec349836d13c62a0c5ff833305d623bc152889d891a295a426c3010f1520b63d88c2690431dfc277469f839a3eb48d6464988061922054c2b9008a02a48a5450f876a31e41d940a98d3e453c15c804502aa1fe42ff85fd07c202a42b684eb0a4a15b42bf8500815302fc16b80db015213ac2ad8569113a250c4d490f70fde20ac15182510a1d1ace46086b30d6a1abc7f4401b8036294a34fd083229e0ff434f85010572049406f469fa29e0f822ecc2d30b9e03cc25f84050769165634982468a7f144c03b875b027a203a237c04323890a6e18d829b08dd0c6e29f8bed05b60c6c37b8bed06b21654828883305d116569c98d2685b70b6c6a0431b863614fc5f6431b863630a229fc129135d0a6e09389ae847b08f44a94161905a25fc03c876282af067410341438dca16a47e641398dea055c3568139262e05844b59429258a316c28886ed028505864b58c5b045220820a1c96b13120d5498b9429259221340b0892882731ab437a8c5b0d5a055c55986f5121a04ac04f89ad0272165c4b892c9060226940a1416184a22ad20a1c8e50f1617ec53383fd0a0104e604f82e1060a04e40b0874b1d2104e637a809f060a0b840a1876d0ada1bd44d692c5121a0d442ac85d9276a04e434f829a82731e4409c959b0b2a127c8ac41398f2204e429f45d986a21e4455d83830bb212fa55dca670a01050e04f8305135a202c962890d06a215643c8933f157a2b440a187071576525ca464ad18ff20ffc39b84c31b6240b255ec09f060a0b847434abb8ada12647d6853709de04cc08b805980b20cc255ac0af10bd2ace5598509846a1422559c09f060226947364a47860239b219ec351260225c4540833c9023048c408489580c2048c44a415782ae048c3814157a352055c356492f90aa01842a093850eb5055e497868b013e055c189482d80ea01dc3b4405f86ba03e4416818700bd)))) (q (q (ReplayFast.packedGroup 6 0x516409c8743104e03c203dc757111224f403d88270ecd27cea78853c93cf1f944f38ef70ad2473486d49e78e2a278c91c86d68c5714f42f885c112324cc4a7887e522b618aa3f2ce7307ca39ba315c5b9052e278a2dccef704ae15a415595428a7b279473883db1cde16e436489b3260610b4315935d0a7918ae1ed8e6f13ca26cc364877f1cfe134c38a81cd0bb116e673889e507b639bc90c85c50a2a39040968e79038e16e43f2877f0f0239fc73e84d30bce1b749298e7b0c5634623f2c3db1cde48646f181a10c4a3ddc73d87e50b8a121c1da8b55000e00142278125010a37f24f2ce7307be39c24f1cdb90d15272e09289c8937315a4433445b88ba116c54743d7a21a0f5a4c9c005076d26363db8c848d5f1a8c35a86af20911d663ac898d1ff21364808498d89aa2632493c463151d24266ab8cbf1949236e2818860912b271c83845b18b62236a20ac41508323ad2209c4131bcd1cae07391db0ea9090612081290d15098e06f839b1e5a2422121d1e923864c844124241825201d61218343101a098c3958557124e048c4e5824106fe0bb47218075137120364e483128e5704a439589c905da0c4a395c1291392090c091872b0a2609044e5837f00eb022403a8dfe8e57090412189e302460d0c09489cb06fe203440781291396090c09189c906fe225403a89e3048201844c9872b029655146ec499393c6018409489cb0486048c4e4837f112a01d4120899301123b5a4c9d11f1bf122564088895155e54d4721480d939201e40448af910222abc28989931e0e20343a149e382521bc24ebcd071ad619145bc49d58f1a1e2c35586d8939b223ca1e897e90271a3c9b98c430c5a1aac40949898d0626224dac33511dd09f613e8b6c8e3308fc0ce89d28d571b7c38c40f38bea03ca2d8c5b10d56411a4d7c347055124061a78d770551231626b8ee0809b151c02644c78ad2131c93845b189aa134c7c042218f7a088451444f39726087c529447f8b6213cc1f583e51f763f440b68f9c88fb403c7fa83db1ff90f5e1eb847e873b0f5c1ce43bf87ae0efa1f4c3d708f905061f4814088db11b40a0446388c60502230c4610281115e22b81408a2b14540a0447988f205021f3c3e70281140e281814089f313e40a043e387c605021efc3df02810f761ee814087b70f6c0a043d987b205021f5c3eb0281086e199821a90f7240443d47a38f4615e22cad0a70b29050e11f814290fb121443e486f847e26ba1e1c5eb078506062b481808e0f48bc4eb4221843e088210ec21d118915462a887068af31af42bc455f8be6157a146c3230519198e4f989c886b7198cabe41d186b6074242fc36710dd0c96199885e84db0c94136491f800a247a4d7c3671369267e2bb8c248d7715dc35d49898aee28fa1e1c03d078605624c1cd070f5a34224c0cd290f5a34aa4bad4f10ea9250e2e289d08bb30a94a97841a898f151c2b488f309324bd42fd84c7215200142ec49418282279486d951c87cb0f940a04229845208744c0469f8d3e3a12481d1410932356a285c50b02811e7e43c89030f3d24be15292b3083524a639c8d0e85670acc26a84d31ebd24065198f7b09b2410246dd02b204a3dcc27884d7054a009c20d426584ca309a46bcf590566135c7eb48c183160d041b18330911715240e38e8f088121ee7b8902109ae409a31bc6370a6d21d6458886b0f1921ce05080db0e823cb2435c3fb04f2120c8ed484782de3952422cdff1bf205bc6fd483d828211b42858eb08ee71b543598a8e89cf138427382aa81cf039c3b94277869209dc083483b8bfe012446d44ff89fe39b2418c0911bed207e5da955b1033207c0768818903f38640498dda81cf039c43d4819aac23ac2404c3f924721b623d1c5ed22ee0d3c6bb86e10f4520167098e19012237d2401c58b1c551ef611a87bc8c3b18743fbc22b046a2cfa3f3c22b046a2cc230ed57714b906ae0d5861d14291ef611c821f172d1e9e298915709c20b523b0c76117b51dce43d8e8701d23852383c70726fd11c623887548ebf3ac470c80e91c611d767608e1f01d238e23aac98307fe0502397c7b7145a2b32073c0e701d6386a34fceb101d638c233ac8d50f4e0ed2331c54b1391196e00090bf243a193e21088668c831a4c38a4601ab0205022cad083231e081a1dec3bd028116363458123140e142228bc36b214e2ac429c829727510be64e383b883830be417d82571f8611940e045118a0a13f464b44b18cba12c409b450797364212280c74b1d2208d439744db86d6226c9d244b18aee54821f0c93d05ba20ea1bdca9515261eb452e42c58b46071a13cc3fd07c2050208cc0472389020e09e8312809f25c43cb86930272239425884db0232013c0318278809f25c425884db023200b43cb869302720da40bb82e113921a2c3a780712ae652a402880fb02a64b141a887910f2e1a4c09c8a4302ee1bc447285cf06f6140414e850702ba16a4162804f01050dee3cb8693027205dc1a8879122f23cbc1bd85078a2e25044d686a1044a141422e90008a031e5c349813902ee25d208cc02d11ca1e5c34981390f2223a402992c5023212fa26dc97109b62392258c97111ca12c426dc76d09864b12258cc5b28c90fe61fc8507028111662c68140872b0e540a0443ba96e222a1b8c349108d0c460a08b83186e) (q (ReplayFast.packedGroup 6 0x1fc03681051d0a11b4231895e81cb01fc100810504260394184955b01f6086213ec9c72b15086618481d79136039a072c07f040201b408280e506023a14743847908da0fac1ef8d051d123a0c307829681cb04140728e870a064de415240e580fe01b4a8081d71dee0a9203fc06d00fe0c2407283012a024de415281d78a06084caa781d722e6453c3bf88da81cb08d410c806d042603942df87070e9a08e468240e584320394036821304fa084c3f3874d0a7642fc86d95432b5255fc46186d284fb1c1c3a68c84843308d464d40e5846a142c64d407f80da04141098e870a16123403f84f3046a08ac59a87071d020f6c0a08e831d1245cc064d2070d86082a03fc07f00da15f40828e870a2a140c152848d0426126406489fb01ca2a2492e92490b26171414886d281cb032410982190b9e039210cce871d020f6c0a08e831d12481c25b916a81933a1c2bd857d01921c4c0728e8102823a243bd890281cb15ec2be8d7d076a224401880051bca131c500808d022a37fa064c78d20aa250c92e407f891601b6082821300da261c284818b0256163424882e480db041410980c90b7e1ef40c582e5019216fc2a4806d00de16fc3de818b042636aa036c42b0612032454f86250b7e1ef40c58549020a084c072856b0a2e0c4403f808100da086422c8b6d127901b61b5906100da10bc212886d08fa14dc9f8849d0cf10396064842b0c4a09f4184854f0b7e208478e8b2500de039422c442b819216fc3de818b0a92084c21584931b563192215c0c9075301bc2df431186d64e9409042e589260c42064c213090e0804064923906fa22fa064c4870a920414109845f0cba198406483090a02556c2b4915b08564c84258859b1dee1c8407d8735052619e2064c21301922c44243820105ca0ea4100859b275a084c18082590e0a1b941fc91e912d11b964f982570dd5117e0648b11090e080410983a906020c245dd86db05ca185438582892b690ea6082812506fa037c1528235075238aa064c213020a121c0648301062301bcaad40c9890e084c22f8b3d0bda03243118309136103261098487167a117c2f682010dca08d4188837d054a140c2438201115638cc064821f17050c46102898885cb29c43bb8808820b04141b989a7134a084c11c821f04560b945948c3b17060df460e8310820b28844d381050e2e0dcc4d282130472087c11582e5165230ec5c18347031627fc1bc871e820b287c4d382d72ace04124ffca1f134a28844d3942906e627fc16b8fc3142a0ec4082c74d05ca04123a6c50b0e9928567e1871715121e3415286c90a0656da4d3c235032f0bb40cb480990121b644e385a8916b08d445a427d847208d465742018402269c109827d0db6084c0488eb31b724c8498749ff85ca30fa13ec9a7042627fc30d94c704fa269c10989ff02ee140c4b7841a84fb084c50a4201842627fc11a8e05134e084c10084ff02fe382430d846305ca30ca100ce05134e084c6dc82010db2186ca6386d707ca456c7004201846a269c1098a29267a38248b9927b02f60fe40fd820104fa37e2514c1771c0a186c35e878108c6383464749a7842616fc3de818b09b6433c50a8a291062269c06f4a29842636e407d880501d2252226dc21306d6136c090856b142b272450a4831906238c250ac9a5060213fa4ffc309144213fa4fdc235043e2e624facded07d637ba4f9cfa70efe189a4f3cecd123b050475047679d3a050476443dd9d7a3a5c1ee8ea48e9b0e5474b40e5923a24f424382130e9a071c38385cb248e1afc46a8653000e00143df840b2b1215ec25f8a8901ca0a941e789e70ece37dc26a8e0293cf2d9c18e89d2927b084c2df848d085a071a48ec21323d242fc5b69329090e47d43de41579da6062c0ab48dd8426562446e808d1c060f6c70048dd9bce37a41ed8dec917b3aec45cc3df1d5d208611a882100ee22d611c8ac6904308e46454767846a2a8a3a4ced91db6050476e40e5a5ea039438840f18d420c4c37986ac80a7014c07847359d3e3ab41ec8eb88cf308d45f6464f892e2372320c6e70e8d13ce11a84f28c5708e410f822b163116fe11a823904562ce229ec2350e4510de7578ec5073f0f6c75042a1805a0fe2082c235186901ee11a8239192900a629e94f10a7a10dc31585151c82484c03d88e10be242a4002955f1cde16fc01490971cae484c7148e79240e04b4082839f1cfe0a8473e8781050e4a6c33c439f9cae37f43bf90750d8639ec10581dd0ece2ef42438395174d04162f890a9000a557c73785bf0052425c72b92131c5239e46bc812d0b22170c73e84a90c820a840828e7e854312a415085e90dba1cd445e8843116a043c8c2839e8c8339e47378fc91bc610640d08b4916be2e84a078820820b17c4854800f01e204148ab40f1884a102a03dc53d086e18ac28a85f1212e484c9038d7900f61dfc27280f10c82193ca4c81210e6e1d241bb925d0aa21622327d2071af217c4854800f212e193c8ab85470915193e6fe90e1041606aa320c499227e5702078c64f123901ee72b8e291bfa54dc73f88f3054201ec3c094c528b21c5432081390e861b0c83680f0886f18ac29e85150fca171448c89f313ce00b421b88b9076e0ed424c84290a6e455c2b68ef71cae484c7148e7f05421c5432086d7247237f403d8781298a) (ReplayFast.packedGroup 6 0x2c9d542a385e20f8214dcd750d3235e2148c18b06ce28741b2419983320ce489a428b87b639ba13bc31d22d109b6129821084d308b43f9423d888e112478d41f98caa472a0b5c88308ba1eba03cc6f108ba089202fc48b001705ac242848913921a2c03c824100161154091834303f2266411e81490316017c835867b0d7e119c306894b15fa017413b94590e8508f603c812309121a2c22a8703044a33a434441f980f2048c24489c902d62ab4242824100161a2c22a81f902c2022478582ad0d1209a43e2874315f225f20fcc45509121214345800b00f22724091816b04820d8c11e81f903a2390429f82698f2e026c3ea80f10de221dc2aa41f98d1627241a1812315fa1ab43c8880b258a4a6c72086c90b9214fc3778dfd03f251c211ec34329b905ae24489c90d1601e4120800b08aa1a4c0918f4f027205ac0a481ff83a2390429f8513047a026c1ae80c529710746952925128b105ae3458161011237f20a4c12300be1afc14540798912002c4e4863f00f205ac0a4812b0056291a0a4c16b0912272431f800b029205dc1858e6c82931224242868b001627240a4416b89122724242800b00f208fc4d6868b0293155435686f106260cfc112407989122724242863f00161c8c03c89ad06ae08940aa81490de105561308375066e208a0a4c68b10721f640a3d3890d1101e6244822509122724345863f00161c8c22a8e6d061605dc1ab807900e6026c3ec88390d5a0cdc1ba40798d1637f403c86888277181c23d400b80161224134400b801607fc244868b0522084c015800d86ce0d340c58148801712244e48693027207fc345848508aa051c005800d0f6a2544201813b12ae017c92688148277122410f868a801b051c091848913921a4c09c81ff0d161214006875b10b622346ac87ed10aa4e1c42e805f0197087c37c405f82460e2a006c48903fe1a4c09c81470246002c006868b05ba094419d89c905ca03146ac835d0fda1fbc40e882b29d205b4151400d890a122416e82510d2604e419d800b028e048c4e4878f0426257c3b181d10ed215141b1805f10362324a749509202e04ec31d880f04da071a005c147024612244e48693027207fc34580cb00161d8c0e8876906c60034115880e8197048c24481ff0d16087c115895707162052005c00b09122032005c1470246122434981390f2e07fc14d841b0d160b7412889c905ca01dc0658155045615540b5800a85cb1a2c172831107170d8c006429b89121a2c16e869302721bcc37681470f2e07fc109829b0c361b4c3c1872d119a273c188c22b10210a6e37681230912272434588890536159c062835d071202b428f41d18f1e1ed43ad877104a20cec0e841ff89121a2c0ff829085cb087c4bf4291843e1a220ffc1ff028e1afc33d84890d161214109845513920a447a7822b0aaa0a2e306826d8686253c0c58069118207140a8826d0b260a2a148c21304d218344a7805d0e0627241b1821306860e043458277860e24840398dcf012e089437894e30fa509a63458205845615520ffc123028f122429e868a828b15a4ad2410b93fa50d43d540b1877a118c751407f9af606d2036c06d00fe14f424487bd0b7e062c1098147016215ac18840b1816201740a3806d00fe14f424487bd0b7e062c22a8213116a20840a28df5012e381c3e980e920a237dc08583532749051607d80b1828e01b403f853d09121ef42df818b042602c418089a70af60c444108dfe816301b403f853d09121ef42df818b0906084c1a391f5038617340a287dd04d220842a68dab2b6204c49628283016201ec4e186050cde082c02d80451bfe5624075842b1c75051e036807f0a7a12243de85bf0316084c0ff8301068e051c0e182831309051e29e812500fe01b429e8483042612242df87bd031607fc1808309241603ec2be857b00ba0d1c86891190082010c13b87c7038a08140a38291054a16bc278838b105d0a46036807f0a7a122445a807308aa18f41e04277a8520d1c5a29321197a426483b8a03065255046da85370e0a1c5c4c541ff852214f409290d129560414036807f0a7a12243de85bf0316084c09290d1295615341a38dab038604c4747827700f607fc172844d1c7603ac761444d885605cc730442b81d612a471642e596863a1a148c06d00fe14f424487bd0b7e062c10980e50f7e4344a55834d020a49da072c1250a7901fe07289870a12062c03f84db025501fe072829100fd08062ba844d09ae134c7b641d783ae135c26c8f2083af4d1478040e592de08040368213054a0b94184842b0f7a16fc0c5889b08be024c23e81d710c237b4482804301c9075e27e81d700f511f67d9877f231e09e222fc21300da080417284810602226c4ae82830ebd10ae30d868f08de09e2172c20100ff01fc44d869e843305b472a41d788aa01fc1488301061202ec2a38596820b03ec07340e586d6446203fc0e501261154100807f103237b40758ddd022a2f9a072c45504260804aad807f81f6075a036c213020a01b403f820101ca0864aad8e85245e3a041f383d91d1248247414219846a01b403f820104320c0409280e506922e7c1728e95113611b47168c31018a2b0a172c06d00fe080410c812501ca2e44172889b1c620314561839515e10b96236846318f90396072821984320a464e483008433))) (q (ReplayFast.packedGroup 6 0x115434981391352047c3f6811d26a2061c0c581612696032c1c8821f12ad047608e85548257017405683432785047e9c990f70f690476345822b0d161a4c09c89c90482042422a81fe8237074472041158a062282085c0292b5103be0c58c17040d036675889ad1ce9034e944940b21c902ae3d88c76810f00ac09540818f32145a03cd08304f101ae27b83b880cb12f4912405980b218da01ac1cb0b92282a015c1250007272409281230c7e00ac0a38123010e0934122836b12e200d4032806b01f6040403c80ef0aae05ac001861b0156042c06981e903ee0204436825f07f242142fd858f042a1ca4180878481a7042c09181250056051c043824d00f200d407d806b00ca0914001836b2842036447481210a563f047c2868d0d82034c836410b824a051c091802b010e093403c80ef006a0914001861b06d60404a1083a30872036436881eb051d036618080831c8502ae2b6859f13d6545421487548007048c0014035806a021e092802b02461a2c0728079028e50842ba403582460494043876d0b1200ac2ab8087020e0c7401a814702460914190812500f203bc3b6831f023e093436082110cba1b2c84e8a090216526484180d902aa034c4748852806b00ac03c80ef028e021ca1080ab074a00d2085c3010b6d02ae08a802b0aae021c083831f028e03bc03c81250246047421e8531015621b4122811b0216101c2b7410b82160fe208ec02b024a0454091855700f203bc0a380870eda041c18f831d023e508434580e5074607f4720851b023a08a4123411d8246051c092802b00f21a2c043876d0aae041c18f831d01de047c08a83a303fa0c8c08e82ab10da128c26e824683fb508412682450d9619440f7858906220c04a46411fa33e502c3ed843f074a047c1228155022a02ac43641558d1604844748312823f1a2c12390f3023705543454087824a1c54015812501de08741d08a81088a0e9489180bd01fa051c03c868b0aae048c4b8811f2816110429a82e11b72046c04390b303fa14f430d815485c309141b590b303d2048208fc3a1074a02f405280a322460e8c34586510b12186c170852f023a047c6a389e321620c44189c6ff0602513a188c5a505a90b8634580e505560ca40908d79048a07bc159cd8712ee35d210ec21d0b2d05561708154843b048c015812512e203bc4e2858882d7048c01581250b2e25c40778a090b110556185955a828f01e4092802b00de051c21f86650e29051e015807901de02540378b6d074a0e84891902d0b2e281c3328b4d29e62aa2077c125024600ac0a3863f012a02b4037868b00f2155c0aa847908c61bd43d7875b140e19943b48441043a101441b87e301ee03bc28a85030a1602fc3ab82a51e4a1eea0aac125024600ac0a3863f0d1601e40728e8506160c0438a8369012a01bc3458557024625c45038665169a21c41ab919f087e0554018883911d21f649e741478056049434580792842051c72484630449051e092808280f30494091868b00f203940a3863f02d639b41808369056615d416ed1e9248205340a58b1f0c010ace0158a05012a485c7c388b70c02163c235416b824a048c34580e5005601e40a389710c7e11544b186c70d9a05ac1ab824500de025473180ad0e46055441c88370fb21f8c04d80f701de01cc28180bf054a5264a548301145e17442c4416b8056051c5038125024601e44b8863f0b1215543568313010605ac47880af0dee142c21d416b824a048c01580790c7e335c72183011e92054c2818e4a828f04942488079824a002c38a404f8566235a015c9cb024a1bc409287150246049431f8079028e00ac185868b01ca39b4188816b009e1d520b5c12300560c2c0928079028e1a2c31f8e8508ba0b740b54311824a1a2c0918247121a1622015c12500f2051c085802a828f002c247410b8c361c52015c02b0c1a4bcc299874101ae06a409183111e9215b43aa88e511c501e6306802b024a048c345863f08da122c742830b1e921d0406b94990fa21d7c6d88043216a40b43aa402b824600ac001c30b024a1a2c31f8589062615641a880030aaa4a7c09e8e428057049418981250de2054c30681250b2e01e4015850300be3ac2015c07902461a2c0bb810b00161c8c09180e50c7e18640158357028e4ef40aa4619926a020c724407980f21a2a085c6ad021623c20a3c14704491836092859702460c0431f805f0d1601e47424597824a1c520cbc2f3032d163618587251cd9130621080310982557a114c2290fd615d67208083810615522a7cfc714b908861108237151d08be003849913f20d24117453d8daa1acc37a451f863a496a0d5c5150355145e7618e9f07b63ab2289c6b1151d142674a8ea307b63ac2280d15724c113ce5478a910f6e296a26dca131c69136686d84d90ebe3a5490983db1d4513661ef83e51d26385c90980e91c5912c64e884c10b1e12a619f800f215112762ce890287cf3a1474083e71d11124e17a89b4890b0ccc47742cd87aa420c1664481866e23bc175882c84f709ec58743a78c320e9a23dc83f1a85119e58687b71599117e93091b9247e41b2226cec71d520f8c75f442b8ad245cc7d185ae87173afc74d81411d8d016602c853686cb3aa475f83db1d350cfe2c883ab08150c4629292f3219d0b963f28e7485bb1d5c3d687c4855b) (q (ReplayFast.packedGroup 6 0x290c08793190421043e001834d0af60a94ad885f701fe08949158011008e129407384cb0efa54f410b84db09ae03a47114069841211bc103403986ce062c31c81bd168a426410440238006062c1b3834d1486049409c80230012001405c8069005e00c409181c3039603040878165007212940b781b38f061cfc112416f800615343bf85c105aa0cb40b781b30af608ac25a41b3800615fc1fb852d087a23ea0b7d20f218e4b6201cc3670e8213c43c185f100710596001839b057a0abc1988533028a1e0c0acc5c11231043e0188005021e21cc3c34039831619ac01c410f800a001c1b3818b05a2133c39f81b3000a089401cc5790869008e1b3834d0046059409c802303160d9c1a68a43020e02cc01d810f01f6048c0e580390cd615e408d8211054a094c5328a730e4e25b426a812d9c5605bc713410f8272008c01d878b0f1a1cfc26184bd0df61d5407d800303160d9c1a68a430a9a048c0e5857b0cb2463201dc96724421e3201cc00306ce1cfc16887870f1612f42f685f1028a09b201ac18b036e054483882088047000c0c5834d06ce00d419882af02720a44797803b043e290c14c81070a9a073c07d886f0072008c295857b098a1e043aa4039a43e259c3c140238006215c47982a5094e0d342a681cb231a12f43c188fb07e21e8c6a480391baa16c41458629051e16f409681590ff62184421810f03c21b74011839d1d4100d6001803b043e04e41b3834d03161534299832d0002091c26280fb10de00d40b042478f2a0cb4540912306220b542c7813f0e82089685583d308b100ee10f834d03162db401d8247077100ee09c8b6d043e0d9c1a6818b00761e5411285a5048f172c1234225869a290c3ca822523b61e0a112cd49128500ee00184bb02722db410f91db03160d9c1a68a430532041c2a681cf06623cbc15788f3054a089413586070b9646ac8c6866f042218a48c780391baa16c42bd812d0b7a080401d828a851f17942f485eb205100ee430803b0bca17ac755403b82b21fec3fe810f10a21b7471e803b1d5d0a2e10b8a3484d7062c1a68b6d048f03ec0e54225a3b60d342c783b51ae22d1407d82a8843f000c09c818b06ce0d345218107140e01bc10f81cb0cd61cfc1238225085a0e8485d842704d60cc44dc82af054a1e0c281889910c109ae001852f10ad091e1489123065a345a112c00303160d9c2a682250a6613143c082b2844b000c1a68a4300de072c335873f0a9a0cc415788f3054a08943c084bd0eaa08ae001854d0846160a112c00311e61f24241878329e2236a10fc00300de0d342a68001243e2db45d68a87052106ce0c5866b010a17d410841658522448c19682ca82c3062c93a906682932f140014139820e062c1b3834d148603ec091838e825312341f3412391be16a432f8f468237000c1a6854d0ad227e467e8a5e820f04a400140cb820e39040658e6c820f24b448b40f19cea0a2c73840cb82de395a04fc6f712c9021e39d94ea81071d548f4947080eb279473a405f800a46da001c68b00be000c2aa8087013e1c5403a80830456046a02fc6ad043a021a006c665140a01bc6984003800600ac38a808700ea017c0068161271a1a22006c361068200340c589210d0a290c3b2405f810e000c01583610682027c38a80751b9202243df805f001a062c67986851486446430385a9008651f40e285d307f1000e043809f01960c1c00182471de21c5404380750d1202240b0821f1e15032e38a808700ea089406586530cbe2334078800b0c361e2c36c878306ee041c3fc8020820f166c3c986e31cc903c6112871501962334043809f00ea03c43c18715010e01d404f8225019603c4332865f0d2604e43cb810701824d7402f83b50ea9041e083808706ee1c5403a809f044a032c07887930dc623040d987a112d1041e38a808700ea027c11280cb01e223343c540f1919a199409183410c1e333c3d2860701e20e0419381070386259c40f410781f602244a4880501da13fa078c49f0f02041c375832b0e8a0de407d8089099613644a440cb844a021c09187150682027c03a80f10196183c30a877f0f023d0c195818f1829041e90b945f110a0bbc08340cb810e027c38a80750db6032c0a480870246223c38a807502ca51744bf40f1810e0d0404f871500ea2bf41c0946b02ca0674a2f89cd01e21b6a12fc00b0d01089638a8087024626ac06f825f00ea002c30d86d9044a11bc1fe425f82a6140c719424785460f841738952845b010c8574229aae6036a02fc05f091d08964188e28843b04a4153421587ae0efa102c4a10b5d07fe1a7928310f235dc36f8d0e83fb0fac73941d1930632120c3c5bf144e08b4547416d87ca39140b68e5a82d70aeca0a414793ba54f43b5814682ab0f7c1f28e92828f28ec18d8552825742a422c411f9f32275208ec7b7151d03de09480f180be1a2c120800b08aa032c7a7880d01e21f543f082250d4201dc28a82f1012e04ac07b40f180be56bc356833b023e0cac197811d06be03c44608688823f0cec120805f001611549a8811f01e3207412080cb1e9e272402f95af061e1a8407882f1010609aa08ec2410016115408e811f9392373c345820502124d2c16e853f1c8104761978dcf0d16042422a88c102c226f434440cb9392017cad789a31b9e1a2c12080f90212) (ReplayFast.packedGroup 6 0x8e19680010aee0b3c09f8023069a172c08281ca806b000c0928013005e3cb41a68107054a00640c590830eb217f48a582c11b7636f426a8da6805f00bc083801902b6065c180815f008a01240088013054a0d34082875902c21d449538793216100be00181070032056c18080450069004e0018019020e0d3400995b1005e056c0228301020900be0018bc11ec212842154013800600640098005009201144fc85ae8027000c0518019020e0d340c581251782058411f81ef03da059401780bd18c2004c08d402f800604941a681070032028c5e08161047e07b42b4812d02ca062c05c802f0396071485889470a661e4c21584ef09d6030415c81590f1107160c581cb025a08fc1968ee704ba0a740ae8901038703043c34165800604b40ab8ee704ba0afc0ae88f3017a00bc480838e82c30d340c58161017225820abc18b128e0cc400081c2825b062c2fe914b05821d040008b67153d028e00c8107069a002400884a1014602cc0508157229605943a0812c83872d9c1c74165800615a42774157800615a42fe85ff09e904b60c5914b06ce290c1488a2b153e197c11f894e8047420c0914019825a008c00c810706f60e3c036823f0b1904e61168536825b000c0e2816f0ad205940118019020e0d34092854d0afe04b444d8003003204941a68107004605940b781c50a9a15a42bf812d2276055c0c581971afa04e407d909122463eb40ed811a8273000c08380190272065c0b2802302de04941a6854d0ad215fc0ab8a9b1afa084c22a818b2b6201740db81bd013a56f43ec8839038624e4108869706a6309c1748cb28387000c2b4834d031615340fa8f4b03b104e60018019024a0d34083802302ca05bc0e2854d0ad215fc096913b02ae2a6c0c5820b040e0ca409c806d176904e61a680fb13f2419c1158604825b000c0ab856909a2062c49480e701f6078409681c30b9a419c105802f126204e2096c0e71536062c0e78197007629cc0e5812d108a523472c80c500ee0f0c999872683c3000c0738569125248ec0c581e10386072c0f986e9066252340ac85ae83c300ec073415782ae000a0e2c00302de15a40b280230032041c1a681250a9a043c2bf8157847e12240e2889b0f7e039c0ab8138838b000c244823f06fa062c769820b038a42f444341db82de059400c834d03161cf439c92a70cd60cc401d8a2e82df000c0928019020e0594152858b01be065c71541658032041c1804157800615ec07d81570a72226c59289f909dd029e0e1802f02c1018e27e8f6b1efa12bc79b40238006018c00c810700460c144dd81db024a029c0944139800615a410280e724e202f2094c2a501be1d2c3ac40a7800649fc2b480a717962dc427540a7800615a43c8854d024623940e68a2313be003c84d4063800600640838023060a49fc031915316da5232031c00300c600640838023060a0494053858f0be20f1406f80e7137e5232088c8a5127e3d9a053c00300c600640838023060a076c3c881250a9a029c2b483c702222bb45e780db03fd044600185690f22153433484990aa24b9c29b8021081204ca053c00324fe037c84280e7000a2a04334855102a203ec4804063800600640838023060a26ec0ed927f00c6044405381288223000c0318305137649fc2f8812880c7000c1a688e526ba19d2011c0190046000c2b085fb0be2041c4264023800615842cc81db259223942a68a3124fe00640838125024617bc6a48023113a037a011c4f111b60a9200cc003031604941b3802303b60064964856111ca018c3df82110bda17dc091406380060064011856103b64b24472929b09f60d9c1a6818b002656c40de8209214e17b409140198006008c27d83670316251c1a68063003256c45e0803f1df6205a00cc00306ce062c011894700c60b0c27d927f069a153409c8111120e17c41088253039a006209cc00300c6008c0ed810709f6062c1b3834d1486049409c935d0cd20544001927f01f624040018165091a4a0c43583c513390596001875504f219d43fc899c8273000c1a6854d0031018e001802306ce0d340c5854d00c629ac05c801880c7000c011927f020e0c2c1688387069a1e4403182910cd20544a464063820e0c2c0018035869a0414ad8402380060d9c083834d0316153401195b114d6018c01a830b027208fc1038399020904e6083838f006b000c0118095069a56c4031854d14d60d9c0c580350ad23d845fa874109e23eb41e380ef0086191c11f8211091a49543aa403580060d3401180952b6201740c58367020e0494152803502ca51f4109823f153604e40b781e108ba0bb41798bea82cb24dc2bc8208827302743e99051021e530caca8c90821f09ec5664039820e2a6a01ac003024a0d3401195b1012a018c01c8107054a0d9c0c5854d006a2db40e28213047e04e408783ed02ca15fc297833104b6267407382d7153607860b7845d08e6309c645848515c105be682846919de2b542408c7c82cb1d7c4ce825b1b060cc2087c10f054904e61a6818b006a2db408382a506ce0acca4683311e5e0abc43d8dd502e20a2a087c5032a7900d608382a5069a062c1b38a43006a08fc0a1800b0b2a140c1ee40358006008c2a68a6b069a56c41b38107006a043c091c3fb08b1043e001834d03160494ad8809500c600e40e2875506ce))))) (q (q (q (ReplayFast.packedGroup 6 0x29ba22bca7708e633c221fc49b0dbe0a8a21bc4371211076e2e088fb0c42076c0f1443b872233c42368a76886f031c087443594ba3704036884b0fed101e7428fdd1d610f967198e2d028238d21f1c5151d7a1dd4743401d880a101c01083cb00390e560e1849c821b2eac086438b849a256c125426d848209b21b2d1cf04950a3e12086d881630d5c058837a84cf0ca43058430811b02340748ea91d6a0f7c75f40e9811a3aa41b2844d1d7e03a41c587530f021dfc7678ed1051e1b742f384d3243a557c72780310b7a387425682670dfa22cc45d8730871702341c581650c4a11321c5c0e9011a11341b285c51d7e3aa486d8fa7051f06cc76881cd09a624ba074ce8b1d7e023422683651b1203b470e81570982250a046c21907260e2ca7881c30be20a5c909821907260a3c705839502b203a409f86cf1be2023473c413f8c4a123409f844281d3484c71b8ebf01f603a470e4395825a057a1b0c6c5068604ec122428f825a0a3c10c8a6f072a0d84a78849914fd0d8610c8d8914de0e542f890b5001e53c40e19213072613bc29b840b0f3a1dec2628a7e851f0a3c16094f0851f4a6c01c413f838624a420281a9027e00820efcbf90386077c1488007000a42a44a2858f076212fc147421984323a6c76385c50be20d8499c83b486c3046c2e28d8929e242d40e18005076e0b84210815e84333a6c75f83eb1d6a362410c8ed109ca094c2fd926103be42a4002829084a7046c210850084333afc1f58eb50c06086408d909704a6070c32d893284a724bc91f84d71c6d086630190bf212e24ca0efc4b121c907761e783cd0b1e264a075c0eb03ba3abc1f18ecc83bb03ac28181dd13ce086420d82a5004e049c0ef90bb265a388c1cd80e91c7908660e180eb03ba425c76689e71cd6196c0b88e5483bb3aec0d0c3eb1d9903ae07594f10386240c07585f100be046c85a9213000a06a4aaf8ea11c7a0f940748ebb1c46333c07d844281d7017c08d850301d63abc21b83df0b8a3aec0b2842d0c4224bc2f983610386196c7358219005103ae45e815700be046c2818d8f1d2210dc076842d0842388c497886711e9017e02f84351d8a3a841f28ebb29e210d49038e0f1d8a142c90982531c7a03a40758e231d22485c72a848d217a425c36486cf1daa03ec7358ed1038e082c6f981dd03422c4a02fc05f086b3b14281843721b607340a9443186163744184442b873a46dc13c44098882101434343fba816057a1ebc3d71ce90f863c8853687b70f841ec83da87c30f841ec8fe887cf0e2c34d8ec887c30f64352904887b71adc34e8fec87b31a5c35886a91fd503be84b80ee87af39c41f18e7687a71a941e1ceab1d3a0f6c76043b3824a21e21cfc7b11a5502e605c8e7680bf017c85a439d8732016c5fc4399a1b60ec41d9858f267209e21c8c46308ae29ba1c3c503077a406a1c0c11b087a14b40af41558a1205541bcc5091d2e0f647524377a68609321b0c37906be18941bb83610be617bc0ac8e6b07020dfc6328e9112f2211a1c0c625049a0df4aaf803114d50df60e685030bb10de61bb85ef073e3aba1bbc5ef1d890d862f78ec506c217bc75d43618bde22e21afc2410bde1b3c12b8035054a183c120890d06b7140c75283bd06af2604648434f93ee2a3a1a1c0210b521462172c2e51a090d06293815e85cb0b94684433b8386057a172c7b1190905b6172895d02da56a2196c4691a090c6e23089268627046c831431189322002187c2451f310c1e6dc837a860b54e4525808f1bde377c0b88de081072c4404142f18236057a177c5c3027e1e1a001c5b90005090e121800285d3204c00142e78b5e000a0fcc1f900050136026800285c326e40014145828a000a0e0c1c100050b7641d800285a3131c00142cf9116000a160c37d00050afe43a8002854f209400142a38e22000a14ccaab0005095e12b800285130a2400142918a1e000a0c0c18100050a3e5448002849f093c001428b90ae000a142ca57000509b6432800284d727a4001425b8ac2000a129c8f30005091e4c28002839b073400142259bae000a10fd25d00050816ada8002804f009c00141ff9d1e000a0f2d5b1000507869ac800283bf4ae400141dba50a000a0ecd11d0005072e8998002838b41fc00141c38ad2000a0d9c5470005065e2b58002824f049c0014165890e000a0b0c4830005057e2bf800282b315f400141578af6000a096c54d000504962a580028237152400140b99cea050473740a78c06077c1c586950ecd028e8c790830415016e77b8002807717c425940358bba000a017c003068e0d6c93f828480471e543c884308033000c9ac84870f71004e001812503160d340838019002600bc01195b1178200d41b38a4302ba096c51583310a663e1479c90951afa079439240358602037c0824023806a041c011802f069a00640c5803b06ce05748598bc102c208fc304838e807700d4017834d0032062c8a5859b247642c407d80a6806b041c011834d065a0ca407d8156804700bc0098019020e008c180834d03160a740ae80fb0aee00040c58367069a290c43781cb0cd6228c2e585c90365008e0018125002600bc796834d0032041c0c58035032e0d9c521815d00460b048598bc102c207bc02d803b0395016e00185610146008402d80b90385028e2e085c90f11) (ReplayFast.packedGroup 6 0x57c1bb85030383070c20d41bb891a3acc7588e73241e18942e0815506fa0ec20d1c693153629d40d1819704d612349a1842d049a04ea0d1ca5d2852291419982f30d26285c24294a7150a20d41428807103a12340d19343144d06163db87b1037606141ac941e830b046c6958d2928524d0c0c28c0b049a09a45ac41bb82362c3458794292686061455c824d04d22a820c1ca8f1a4a32cc584831b00ee159c11a81828363351469f87b1193503ae0758ec4835b425c394858f052e0e2c12583670601063e2cd8ba5125104ee05c933101e1047e3a0830081e74ec40d8830880fb4bfc03e874681c7433c19d409f88963c4a047c447089e3c5203ccabf136e2bda02dc08f00b6090417e825f26e61724174405b811e002c12b809f00b60a2c1d387e90a5a14bc03c93731ae20a8c15b82b10b4a038c07e949c80f3002c1458a09011e1fa41d3861b00f216a408f834d26ba1d5409d80f30efa063c395852f058e0b0c198413b869a186c005875523b60794297808f0f16487c09d81ad053a065c0448a4b032e2b8a09dc61b0016124413c411f82ee0914552825e80f3002c145819714124b8c29687e900b60e9c30d8177055a1b44071811f002609b42458079277e476c0f79111132a27840f2411f848a06ec3aa40798c3605dc0058367002609b44cd807881c7002c30d86d1055a1cfc2d2813b0c620d94122836700f301e4108409f8382023c30d81770016047c0ec858f0b2209749b98d7105ae0bec3a082bb057a0adc158841b0502433c1ff815f138e172c916852f04261b44732869101c607ac477833115e203f427e809f156e02bc325409f95722a84057809e8503186c0058197024216ac1fe425d83b2163c08f802b0c36002c867833b12d5076608f808f0c3605dc00581d9219e057c12e859b0e7e35c43c582fb0e51076600582570c3605dc0cb836925e6057c0ec93bf07fa166c39f90831ae2243c39441d983b21d5212ec1c32799047e047861b02ee002c16081e110fa14b408f41c1811e186c0bb800b025a0cec0af841b0a5a0a0443e811f969a047c0e08d710e52166c12e829506ce09e416e9085008e0b5214ac245160d070639d873f0b4a069c187411f825a057c5a682fb0382091408f4281801604b419d808f0c3605dc65c8281190a002c096815f0ab600ac2a28acd193632445fb80f9092e13f420180af0f650a0617d8486837f285c54a8a770ef229fa0a1d0cf02bd045e0838a5c811f023c005825702ee04b401581070676057c20d852d0ab629744d08a95066e293450b82e321ee23bc3f682131196097c31d81170e5a35c4376879b0a8a150c53788f914fd045e4c781bf148a49ac53f408f8016023c049c12d0675023e005861b011e045c04983ff028606241408365047e47a413c8fb3210646641e8875104ea1b9c1a4829501f60c121b2c5ab04f10a0630d800b01260ffc12f811f087211f46dc41438c36002c047811701260ffc0c4825702860a045cd93bf24d60ee2140c1430c36002c047811701260ffc0c4825702ee08fc136919907a215dc3a893bf00fa07641dc86d1099207d40f5916284db1a1420e41438c36002c0478117012606240bb8143047e09d49b99199115e10720a1c61b001605dc12f8f99002619da049c61b001635c43c5848b0b9e050c9df81d902be14b4049959b23ba1bec13a8f988127050c6b885cf0c361e2c0bb841b0016069c382826d087209d41568db908de0804027809305020d942948ef286cb134c46242819dca3be426a8ef484eb0904180426d8c3609b418041a7826e0d0a0a1c61b0f1635c40bb800b0b361a140a1828f0da24bfc18081e108720a046af819723a1045e047861b0016045c79e80df032e078414581a71ae2566c3aa41a78312126c1ff41178c36002c08b83d507f9045e005861b0eaa002c12b8035078a35c430d878b00b60b04acd913b024e0dac18080c381860a0413a8732811f186c0058365034e35c424585cf04f21244120808f09360cec1e290cf022e0c048928275133e0912047c00b0916069c6b885cf091e093c047448f81121f5c247449b9e7a037c247c1d9032e057a047c1770836186c00581a7091609e42489081091e4ed4019808f082d124630d800b170a0ab2247c00b034e35c424583650482091412085cf03b2057c5a691dd0601122e30d800b0ea9069e30d800b0eaa069c39e861b0016122c2c885cb13b5122e0d382c10016016c916833b0c361cf45838241219e0d943be83b904f21f5c01883d5295255041804489954e37b20d3c61b001606241ff8489032e078414581a7077112268a182ad0016186c14783ff03120d943be8257219e3ecc9df848927da0912244c3b925f213221b2c61b00164dcc3c5812d0676057c0c4914307fe047c147824503771b441478b4d06ca06ec8ed81e4811f292ca9e953909ae023c6ee4487a6e61e2c39f896a86c3071c8fa888486831b2c30a860f06c214b41a041a183420fac26b8e3488c354e42308a4a890716a41a185f306be082a240c2790c2a183c1b08343162201d21efceab1d6e0f7c760447382aa27b413c446d838617e2235ca5b0c8a286a230c08f13e90d0630786cf06820d8222dc7ad1619116622e837a882f37cc75d808f1c1d104e20b841285971d2c2fa87470dce0b2a22bc32d1a4a115c196c45b065a)) (q (ReplayFast.packedGroup 6 0x14dc0098791004607440468d7f083235b2028c0fb12e604ca01fc0090366010401f84c50016055c87f85370f2202ec5bf871b025500fe0058499054a0f3c09186c9007d010602f8009002a05940058041013a0154367823f0246425c91f804709c242a40e18599025a02043a7805300e214dc02883290421020609681e5215a0c7419094f50421015600a80090082027402f8165001611d40408085215e446486894ab222201541b381c30622082455890951282057409184eb0d920d8424f87f706864a6c0b4408180820054004809d08ea017c0b2800b0416249409186c91e66020418e83670a3e08a40f2409d80161b0c3428ba502450106004801502ca002c0ab8159013a010405986c30d7e1a1409190a9079a425c2c0800f04ee43840f2853728ca127c0098d7b068502ce0208165013a2384073805f00120054005820b212e048c2f98081063a0d9c0f2914b01d65192040c9d3041a4b94190807103c9010604e88e101ce017c0048015001602cc07980d9212e010409191191e321b242f9876d038e122404687f7227e067c0408a2481e7059404e88e101ce017c00a831d06ce07943a79119008603ae00a80130012059400581230d924a6c82780f32a02533403684f1086a29bc0df82a481b3059410488df06421d3c0f240b3801648e408f409d82ca039c02f8009002a002c367823f0246425c04e874f164a079412389e104e9027600580090d9e048c84b8015047e1b1c0b280e7013a498406c946503ca0c74832409d801600243678123212e1b340468165135a005411f86c70426039c16b805f039e1a4c22a906d06120c040a28753048e017403880eb0eba027402885e10cfe1f6410888a910720d4c440816b0f81017e0048015039e002c3498455000e00143df80b302c6039c0ac82d714d6017c10986cf0d8e1b344d68123011a425c1e790a920da13442eb830906021d4c1b8805d028a0274075875d0fb219fc41c88a910fe22042c387c106aa05ae2d68374828b00240058a4d142e03141f2405f82ca058c0ac8a6b01ce02cc3df800500120054005892511c2051409184f10be61b2402f913f054a4a6c0eb87f7201a132c52e81bf0bbd058e05987bf000a001c004801502ca002c1cd913b03860c441b3815914d6058c4928941028a048c275815d0d92127c3fb929b0b6605a630a837a82c7070c0b2800b0d9e1b1c0919097128a1384a918210828b002c492820b023f1b0c09140b38f7e002400a8165001602cc08f80e722760b248c38123217a1b3c105411f8f7e0014004801501b20af489d40d982ca002c236853126a6127c09190bd0d921b3c3bf8483041605ac31340b3800a002400582a5079e0e6c28183dd01ce1b243bf803fa5360d6a004c03f0062002201fc165001600fc5fc82a5236e0ed446a85cf25360d6c3c6878303120af404bc00b0a06005471980c701b100260b2800b007e2fe41528015000a00b43df839b03ca039c18e832100120ebc46d843f0b5205a41084009805a1db4096800714d600240b2800b007e055c1d880970b224aa420590ac807f0594005803f052200b40b2800b007e0a44003812d14d6055c0f282470eda0c8c0ef8045076216442058537012e138c073811f0615025e005816521b6550c04689130f0610444eb404589320e2416881cd22760514894403f82ae04b40058165217e005407e90bb128643944e8829f093202cc2c780970a6e0ca4197803f228213b484b8b250b02084201fc32f065200540058163007e011410886c7040d058e85480db039a0b2415e948c812f163c29a833f095245bc007819124e206048d38330802b005404b81071419025e0838015159a2b8c136801508aa026c3ec8839012e03de28e8b0d05ea1eb49ab8b0f18b62a8204bc7d9107205dc58783370a3a18ca00ac16504da115407b82df19ee025c0b1941f013632446788bb716b21f540308335119e201c62880151a55025e1368cf701ee0b7c22a8c5b012e507c04d8c91176e34ac3ec88390ae1025e1368cf701ee0b7c0b2808908aa0a142b393930fe21f643e5809700ba0a041dd845108062ea41118c84850b3e34648428184260594005834d03ca492c46e426d942e03dc52e826d144e29dc51b82f3081d09b662d87ff152a28dc82888330ae10366083826d01b22842136c165001609b450b40d9820e361406c82130502004c50e806c850305945618ac502b2055c6c2800b152e01846f694652232381c4928ea5077a113c1528ec11e961b0c29b8123093214ea06cc1651586002c22a8e7501b21b3411f8acb011a191454b426d88aa08d473a80d90d9a08fc0468b0f15b21914550418588763ac20c1c5030127024c15240d381a612340dd859d00be06145478d05107a34fc0c18197051506ee3aa839d04f1034e0dd811b02be065c0e180d304ba4d0c1528503030e39d212ec2a5153610dc2818e3322222522069c11b02be14b412b824b049a4d0c0378013012a0e3c153926b061a034a0ddc11b03761a5c0c2808d01d6108c216859d04ba048a12fc7bd058a1fda12ed09724c2139426f82b30a6d076609d87bd00da1fdc1b394e701de05749888122837700ac0c141858e5a1a4c35286970d3a1a8c04681a3005606ec0ec842d0276092c1269343071e043c0c28c91297a31040f5c84b0025076608d8eb11ce6) (q (ReplayFast.packedGroup 6 0x1401980d9076e41c416091b881b3070c1d588ff093215dc8ac403381fe108400491ad000a46e41709071076d000e00e90970236000c21680332a7a0364930923f125e020410b817108ee395206cd0972a7a5234217842d0842002408d81c322fa28bc1bf838b05520c7c7c1858f06460b8429b83b70f4e5234180948d1f960d1c0c582a90fae049c17f80a18356292a019c00303fe2db421781308007007408d80030066174c7a983fa8067000c84b803281230cec9304033aa721b4418d86af1a49000e84b93252a72456ca9e83eb1b0e00cc0018d8d24c211840d08a8480070fac6c380028067139c91f401da12e0a6c00e842d084e172c048803316da053c90e88ed0cd60b842fd80a1247e106c0d081748123425ca38895901b2393200ed097003a02440ba8969212e543c08d8033243a487c7c383890142498491f81a1125d024604883930432425ca878009243603940ff8033029e487c7c385a3033a0a8c1c4852b1b1a48fc99e812107b20d3a072c0912436108400483930432425c14d9471038e2b3c0cf81150a72082c0e18867076e1efc09380e507b62a3a08ad4710c562a3c4208a188123425c14d858f0ba6173c14b947114c2082c048800904a603a4ad481270f0606aa048d4712a7202443b9401da12e48e499e801d0b22174ca3881152a72032404889c7151d04562fb80090d0d00768d68005002246e40e1909705360edc00e886681e7172c49840eb8fee032454740e98f7a088206dc1e11131036605083eb02e90286ac180a11fc10326a9c947112b21ae472640bf817e5684720817d1ced02fe7218e8902f639b205ec51501e902ce1fb81548127041c0e8809300b60b92049c0b314de0b9404985031d6202ee23180508167002408382e481530bac24240a591c202a45da40a183fa39d204ec11b0aee42140108011080a512a04bc59b21090206a9e8e3509ae3b32039c4a50625017e2c9946080a30024096810700560cec152805119222b9c53b803f05ea1eb4aca8d2b20a2316c419935716b10166004897106a224344a1827d03c9015e02d800900ad01466948177001204b40af81c11a52016c00484d100a2015e4ba815480a334a402d85031a52002402d81850012095c028926b025a057c5a6912d0012095c028926b0056041c0bb8b590332015c5738c0b14ee0bac3fb88ee80af041c5f5813d1c950146083804189a20024096815f0056016c281804107322d340ee8051001209e2028c05b09a2140c02080090c2a557c144839b00621b2c71988e1018e4032020c05b001225d41bc403f86b22b9a01ac1970531008e09380de802b250c0f2400b891a00260158107002a002401f800b0d9e016402b87f68017002c00a80090082008c01a8123212e04b402886c700e6017c152923f012d017e0e1853722ae1e2c6af805f04e901ce6c38d7f0282361202fc4e113f21efc83640518016002401f80570fee02e201fc16514de00d401181770082002400a800b007e016409180b9025a1b3411f808d08d6532c50b815700a2357c93091870e820512028c35900be0f3c854818f0b1e17ec19e878b00a2450416b8073017e4f8a02fc00500862a0402f83cb13f2087c44986fa80bf425c152845f0ae623ba02cc165001642f4367803b01e100fe109803f00af010400a8057002603ec255405780460104004801500161b2409185391b32004a01fc02302ee002400a81650016403401f80e90d924bfc0918297212e3b4a01fc21302ca29bc01a802302ee01040568009002a002c31d846b06e6045454281c3007e048c369812d235a1604002853722ae357c4fc403f8386059400590bd00761854307951f068500d60118177008202b4004801502ca002c29880fb01fa00d409190bd0d921b3c046906701e21fdc8068a6f08d60dcc08a8a8522de0b9c23a8872806b010407e85350a5a149c298801502ca002c84b805f007e08b44aa805906ce499c0a28041002a03f4293853502ca14c4296800b212e00fc116895500b20d9c93383530416084c76980fb0e32002402f8455012e0f94497846d001e102c2c893d1291a4be401a850b2a7900d657880c5283e313a011c015001600d484b8023007e08b4105821312aa3b4c02f85350a5a149c298804102ca115407e929b00b20dec1ab832706a616eca0f83e31616116c564403f82ca002c8d6800f21c100d601185270a620104004800b02461b2436780f101f64a6c1ad837b125e2374173805722b9008e0ac800b001200fc09186cf01e21b240b290bd0046010400a929b06b624bc0e182e7006a14dc050847501b60af4473403f80460054096803f00ab055c29b403f80be002c84b82b28047008c0208009002a059400585250a5614cc07d80fd007e2a0402a9097034a010c1e58ed3026a023402f837b03a20d5c3a68af100ee1d2420c8e0080bf002c84b86cf019101560058054807f010407e80fb00120054005803f00ab048c36486cf25363d1c07880538fee0dea01fc04101fa14cc004801502ca002c84b90b72152163c01f823f135a4f44a6c948d028e0c2444b88ea807f14cc292852b034a425c05280b9124a1efc04280bd045e00fc62d92c5041e0a1c065403f80da0dea011c041007e008c24c84bd054a002c962835b008e025a011c15703660104004801502ca002c26280fb0176) (ReplayFast.packedGroup 6 0x52405c864d2a5a078400480fb06922d344ec40b983c2000400480b3074a370c083805b0e4a0c2c13c86110e8e17140108429034e04dc08d892f0eb22d349f58245019502160b08084807b00dc184830b02c2046c125836704aa4694297815e806f00dc0008161007a02e47da8a550e4a0304125824d018628746c084471b15030e6c18a1c818303040618cf902ce39cc2af89908187111c3538e70818339ec0bc817f02e63944764855f1ccd02e617982f7191900f600081611d0a3a0c7da8e8d007a111c73686a7191608d4547403782c200042068a210172092c12680c103ee07c47418e85006e37fc72c84490bd608541df944f109e06dc0de886914c60fa2060ca2100023a0c05c8a21007b092c0b0840d1d0a3a3422385e3006e0efc42788690d460fa201bc03d006e39640f78dfe81732884736818700da2a3c11b8a59151e4d0c3d484f2814f0a94ad7841a8007000c5a68d1081430a4c392409d84160d9c2da408582360cea041c06d151e08dc52e40819cea39c426a8e2880cf39c42698e7e80ab082c1b382090656064482f8d168077097c00ec0d5151d0006000803b074601540408083003a0584033804b010a058405080b8810b058414c81c305ba463ca468305151e0dfc0644067800201540408083003a17fca4680a7000201540408083003a17fc0b08067010a19b405c408582c20212033c00100aa0584033801a810b02e41a682a880cf00ec00080550102020c00e85ff291a0acc1e483a50bf60e8408d892300560d340f2806706e203043c1830a80cf005c0c68067088a13348b181f30111020e2f883ef038a072c2028d4922a9020602a800102c202041f7838081030154000803b074600841e285ff0101008608d8021080a0652040c00100b6021401d801d291a0c2c1d083a300aa089439083a502c2046c040940b233e02741e489108103000402d808500760074a4683090616095415983a1074601541128721074a109c09b85fb0792020400b84a50556065c4ce84311a2e0c9c8514081a91a2444185403b8002015401d81c480ab000402a8107010201bc0b08083048a1d541d184390b521b42041c055020e0204037800102c21d541d184390daa16a4900808280ab00040b08081003a01bc083875508520e8c9da824d017e046c05c82dd210601242ff92011dbe435c02a93ef13d64464a4340b9849a03aca3840a786fe25a2042c161051e09042fb84dd160d0206083800107de17c4037801d02c2046c0408021209a18b4328824d010a028616e8298810b17c40b0811b05320cec0cb8a6501462b8c530408187de05842e0820480f301dc692405583861fe41e38577019d012e08d80210cd6229a00ec0550002012c00e91e91f0e025202ac00102c21d54025c161023617c41f785c7004210148269321054d00ee2968298803b0074000402f837206dc0e5401d82c21d5401283a3074a543c7a9931d0037502c14c40118042398c0a7400380120a3a000c1070006007400880010036425ca878755001209343aa80091491006e84b950f02361d54004824d037206dc22184050ba249843c5400180220074001909700020154017801b0026053458f814a80371d54004811b05f6402c1418095049a02e4ac1806d151e142c00d402f8eaa00241e685390b1e093445b80948003004400e800300020f3c1e680050b1e25d402a8151029e002429c81b9036e00bc1c74001838600440008309061600ec2708313061a2fd201dc011061609c41848001003a000c84b811b0eaa0154004807906ce072459289f1234a012a008c003003a004484b948d0eaa54f401d800906fe02041b1812701420a5c02180850322429a050d097096e082c10390711335020684b812701120282025d0970102029c8ab882705aa012c14b40a7835208b446940818386011c2708139124900ee001801d002200ec0e19097023652343aa8009153e01540538081008e13841898537084a0dc418540a78eaa002454f9097023617ec5929157080a108c01085d50e6e0adc158830b234a234a040c0790606070c8a087550012046c1c78a75268607543cf834b0f9e09340ec407986ce10c202ac7550012092c07480b88077425c930923f00760204152403b9b1a049c84b8a4b247e54f41f281ab0a2a117c03c4011803a000c84b811b00760f3c9308975247e0044040841b125e17643c88423094a0152040c3e52a7a020426b891c807700740019097058200ec2fb80a7291a54f41bf80d30ecd029e160803b0bee166406c801d0006041c84b80b912b2029c9a185bf151e1a9435b8fa8814f425c23f80b901d2029c6c880ef031610cc78740a7817219c42df8a8f014e0f9a01dc2c101b200740019097023642a414b8577004252340238a4b080a455c06180b90076022c31a820704ee209c1b188c700da2a6a061c5770042101417082c122fa0dfc9a18e6304961e0c0fa80c30e51036600e8003212e163c1e68297058252345259071007645f41bf866b268656142ea9363035900ee10580db017100760019097023653c42f8921303860a5c01985c10b8e0074004813f24aa189406c80cb14c200ecad4802901b703a40938ae281b3170c0048c6500de45f2019c1e10c410076001801d241e081200ed09702d9000e00194f10386036a001c01d000617dc8dc91ad01e6)))) (q (q (ReplayFast.packedGroup 6 0x2760838097838600240a1408f8612288406f880280f3555c2098df1082a3a6a039c00902620c2c49a87250336556c513405983ca091c185890a805f45f4009824a8047041c015802f054a008c02c80210eaa016c3af803101f601cc21b8e3080e74b146cd877d21a2105c75884d71c610166010805b05ae045c54d92c90ebe29fc50b80ad12f5008e0158021005e09e402d82d700464a6c9848059151e1a8c35a8ec880b300ac010802f00b6115c48f82d7266e008c3aa929b27321db46cd90d1268609346dc402388ae0a9421b8022805f00ac07140258fee004c07440239536095c14c852d032e23e408781b109fa3dd47bd803d0d6a01e2010c02300e609e408380730046048c005842d25360024010805900e6008c0918421004200bc3be8503004a0b843ca8cba80b3142c0d84021820e016403980230246023c004800b085a10bc226809d00420d241868131049a062c536402180e6008c091800b085a10bc004808f0026008202cc0730046023c0838123001200ac005842f012e01643df81e9049a0d345364097824610b42d18123085a002404b8020811f023c00480730046027c044408f801201cc0118123001610b4217844d013a0dfc047409f824e023a04ec3d72b12144a04bc42d1a95023e12580e907ad020e39484a507c101ce041808f00120f34039848c811f020c04780730799023e01181ba8107041c0e18023031e025c000848d0375008e041892b00460004246402381061e043bf809d004a53c404780d311b60bf4011409d84ae070c6ad824e811f4954a7883de8107020c3c080090176041c028808f012f002416081830309023e01294f1070d020e3c08083004a023c00dc01b29e2140c752408f8f0224ac0838a9b253600040ed4083820e070c041808d801200ac0a140838f022a6c94d81db038607844958000810333c40308a7680f70bcc65b40758e4a01ba039c59b000101be028806f1fee023c802406f847a027c7fd405f89d2459a02ac4fd0a0a0b6c2884053812e000201ed127078100ee69287b7192100d623c831b1a4100be0e6841b025e06cc13c80090246055c01a802f0842123201ac279001200d201bc9b3253500d63c18107071d00be87f85cf0a6e12fc424402788ce2c2200dc01b02a5009615280270835006e1de8050801b003400087930b3602fc185830904b2006c15c82bb160e1b641a4885e803751c400680bf061619345028052801b000402f859300360034238802504f10036017800100be003405f402f80360004125824d03da079c00983471a59006e000805f0f26164c01a824b049a00dc7a9802f264a006a01bc18b291a0d342dd40358002017ca87800d86160e3c384866280030004083800d003a05840a480b304f217141d2801100de3ed430f9445006e00f47d9803505360c2401d807523d256a473d807300aa02243b08a610a1a0432039c309032e0da421888e9019a035c03940758612046ca73807506d22cec44f843080eb0224081406f800200740b08279020e004405985c50c26046c006806f009609e405985c5049a1fdc8f480cb2b5245c419d8067054901be00e8161020e046c037833b054901be0008107001a0044037909500ea09343fb80671ce901d600e8161000209e430980b30b8a012a037c001020e003400e816104f200446a4814900de398c04581f11186252404084fd00f501be12687f70101012e037804a807703a4a73818680230034547810700220934014d3431531004600e8161000209e4008930d0052184c006811b081235240838a5d151e08dc01d804f81f62ed201dca8f0f0207e454c4011800200740b082790052184c6a4810714ba003454780b3074a17147318011049a289c1348a4528522a32014c00d151e041c52e8237000200740a48a7f14ee05847da8a93007a14347ea8fe5088e3f62010c123049a00ec1eb401d801a041c00080210052048c216842f009e07fc00e824b049a26bc009401d809e0084000802902461084217842d001a041c1eb825f059e0072027c021000200a40918421085e10b40068107023601641d6813107ae097c5d68a8f038e0352014c021005600340838001023618942ce925500520e542ec8059011a17cc03a80e9009e03c406f839b085e10849718bad0216032a03ac20b00aa4444041804e80b3092c126937b002500a60069255020e0004014824b049a062c009806f068e0c3453680588053003492a859d004200ac083800100ea0a9404685f30052013c074820b00aa1efc036955f07a62a3a046d2550c42171402c4075801a49542ce80210056041c00081c309e200a431093110b8a023447e83c301e21a6c1d48a8e80534954014805981a60f0a014c5f30b1e49540ff955f019656a43df913b005202740744021805600340838001016609e402c955f00620254126802080b3000413c800d0166171431085f30056041c1ca8021049609349bd816e8043000413c800d0166171431085f324aa1674083807501060154074400d820e00040048279004200343078018806b0c2c44280ca8033002413c80b303c201640e180b1014d003600482790166171408d80330c4604dc295852d00320d04144848101f64d3c0064021806a002408d833b0002016c08380210173288418481288043016c000800904f2184405985c50042) (q (ReplayFast.packedGroup 6 0x130c0e181970042037c3c380fd04ba17bc16182c714560922007c02103860a9428192c90a5649ac026809502ae09e495e800315363ac470d8e871c9611e4132400d80b6065c0e180df0fd24b24295926b0a46052422b800d0992055c1fe8397080d003602d814908ae14ac93581c3032e444406f839b2b2600340ab82bf110a2fea006c05b0292115c3f481c3054a065c29782b5057a0abc0ab80fd07fa246c1988d4903262b8a004c0210f19001e1f990da800b115c001c107000e01440068003072200ac004832306a20d2400281bb216a05541c3842b0732250c02282a4800b0034001812d0009001e0068003025a001c002c005001210ac059833b12e9001e001800d001206ec85a815508e60052001c019000e016c00b830b0692000c184836704aa1ccc007823f001a001402383c9078e51940e981310bb645e41dc92c50cee015a00cc05b002e0c2418582550692000c007823f000e0034015812d003242148438d1700da267200bc00700b600ac004801701c6000c1b390830036444408c89550599006e841800306ce28f479485fb0c81005e02d8a210056002400b90d12956038c40182a4802f016c510802b0012006415280df0e960444082944e801f001c0968003001e005c003805b0006011c1e48049078e028c00e8367059628f200bc00700b60034001800906120c2c1b3801700860f2402483c700d2062ca328135060d005e0038003025a003e004833b0a0d001e02d800d0056000c00c801b001e019c00b805906160d240039119005a01bc03f4007869200245cd812d06e204c4003889700aa01ac2bb402d80b601641858349002e000c00c801b00ce003c004800d005644640378071005a02ca037c00917364b9444b8577112a01ae30b83f880b3000c00480171736016c00c80670036003c015805900d601bc392807306a220a488884ff06f501ce001801b00ce00ac035806f00260a94006812d00e61c943ac406f80560d249068f2d04c60a3491840598006002400b8b9b00b6006403385db22f219042bb8059069228749e9405980b6000c00c8009002e2e6c8bc92c50c821d1c2ed80670036003c00680130e4a053403e86d700b23ca410181fb148604040cd8db9144d0166015812d0006444406e8f2d212a09dc4f7401780b60064033801b001e00ac0018009047e016400b830b0e4a01bc36281f100d6176c0a6948c80d7330c51e4017800608fc033801b001a00ac09680090692005c035807381ba01b679689ee80d709541a4800d00a2000c0048a3d1a2e42c409a809f1b05005e1a485db002e23ac04e89d900e23e5c1504017800e005c20f405980b60064033801b001e00340158003001207a40f79111223228f402c85db00da0c2c139916304fe04c4143806b04ce0fe2036c05b000600247948fb30c81019e152802b011d006e0018009063a0c9c19483670b76288400e81f303ea01ba007c01900b6003401580030012003c11f94650036019c09880b906161c940ad8a3d25220b2c03786410c220d92033c00d000a002464c401b801a000c007823f28ca001400c802b2222006a02bc00900f2024a00dc05b001a002413c8c990d8a04c41858074801f006402d800d0056000c0048b9b003600740a1852f00ae444440b800f04f2399435e946500e5015e0158009028614bc001801d02b61a0c152800d00a228f432085db0d563994962861d013e169a007c00d000a0154001805b003200740ad800f00560024888864304ee185c35e81b525365194183405580120be200ec2a500560c2451080df0e960444036858b1ead006e00180090dae2e6c002801900b60034015812d04ae02e464c815b29ce0824190819311ee551a006c00d003300ac04b400d8006281c02a801d0012006c00c83ff23d2003200ec2a50006281c02a801b005604b400481430a5a090c00c8b9b00ae187400e844101f600245da88e1014a56a48b28066803b000c00d80090286187400c8b9b00ae0144986801c80af028c1f7930d1f81006600185390031006e001800900b60b041528539003609e202ac12d00120234295852d0386015402d802100ae02841a0878b012209e2050c05b004200242c9859b0b4223643658441051203ec0564055811a070c152852d0a5602844b88051001200042cd80bb11f202c436286cb1f8222b40538055122902ee1e68018816302340588971000600240e182a5140e14b4121852b11f20154a9e40b180120b7413c40a79c0a3a8c2278eb6814300ac00481430056029c004940b2232010c0e19111054a000c503852d04863f04297852b263607a490881ef03e625c413c85c501f604041988d9701420a2400c835f015b1bec8c140a180b60e84218913d01421d62053c0090d9607840e182790086014a04ec12d06e100767398e71088e39ea001c02b15c6041c00e80030112027458882451bf902760048b4d0531007604e8003020e014400e805b0012038c152809f18b6029c22e8a17152629742498a26814f2b646428d0709262d3a04fc45903a10276001805b020e022400480e3054a2b8c00e809d18b60dec04d87d30fb2414441c83c101ee2b3204ecb11048a3c3200ecdc10a9d000e04480510012000c1c88ae31c09000e1608107054a007400481e10036000a00ed507003a041c02880090722027415291b9070d) (ReplayFast.packedGroup 6 0x4408392c928521e440928bf7193632140268b3f0056006419c8acd00a2125405a404d806a041c6428011019a1154a14802b159a004c3248b9c8037006c0914019806a0044964942925360e1454592c6802300d408382a500220194033802b020e031c0348567009e013403c87d311a20062027c107018e159c03480490126265c5ce8075009e1a9459f807f03d6218c3fa80a680eb041c65c80c700d201d40098b3f01764f140384075820e031c2b3806901a201dc62040658022041c02587b11a56012401580c706b20352008c1070156005c03a803d0056031c1ac8065002101d60838017013a00ac03a409d80d2027203ac0ab020e031c1ac800500ea01ae3f887d900ca01aa03ac075002d02ae0838062813b00ac0634067820e324201ac107006900060338000806b003406582a50056016401a8005001e34a4055806900ea02163f887d9013900d69a18085006a02c400780ab01aa34a2055c359196d020e30e801f1ce900be055805480374b24472401180360042001c003005d00960128010800f001c04140d38006034a019c0070065035e00181b081ab507c0084035800600d400840cf80060cb2066c00704d5032e10e80108193000c13d40c78006043a061c1130021030646e8010817f000c53c801081772ba400840b98006283a05ac319002102ce1378010816300440018344815b000c1b740a7816a004204cc0990021029600180e10021028e00186668143000c33e409fa986004204ec38d0021026ea0b8010812f2704008409580060d3a048c0032a49023e6818010811b000c0f1408b800e1aea03fd4d7002101f63e6801080f74e5400840799f9e004203bd481002101d69c9801080e74e140084071a70e0042037d357002101b600390ac80d7026c008406980ee0042033c00320e5019611a801080c301840084063800632ca02fc00317ad016e0018d3e80b3000c6b34057800619ca02ac00318e1014e0018c2680a3001c29b404f84660042026c2390021012e11d8010809311a400840458006022a021c0031a0900e6003815e8053000c5844019800e24a40004011822e006402192c9002229fa00cc0030071004653b80451526000c003802b002200a450b856701f2010c1a88a6f08060db400c85410f2204945479429258a0ecc376870103c624ec29b8495144e291411880af064a086c18b85208053000c0088043008a29bc5478a171526265ca1480288087000c0214047943a004a022c003023900a60098a36802300a45138003000e2a3c008823106da1ec454a8299253618ec0d1404386da2a6a014c00300220db40148a8e80730db453a40118006041c53a8003000e004414c8015150a041c52883bd0042140c54d942914720bb47fc40118022000c01c40118006001c0218107153a046c008853708464a6a008c49f0021010e00382f0808313e4327403d800e0a62012c003004900ee028803a8063000c5bb402d824a28c2013c1250edd008e3708064803f000c126401d86ba161200dc463283d006650b835914b9005e0288d24800f041c0018017000e006417a807a8033005c00382f7196d005e00c8017000e070c152850509fa2a4c65b8d670f6208ec6b580a908f630aa00cc00714ea070c1528017018e00f407a80770fbe007c6484017800e065c007c003004d0036001838e800f070c0cb85230a56001c16e800d001e005c010805b0032037c8888047133a04649938f2d056a2534844838b16da0fb422b946c8033003c00b81570045005e007800d000e22c43c680e70986055c3aa400f801a001c0e1852d0a4614ac2f894f107de421402d83f1098a011c3c081050d3e43e422b400d800e070c0068019002e17c43c083ef210a011c0074017800e006400681c302ae005c2fd86df000225aa00bc00d0386065c0ab80070eaa005c1cd804700a6566a00bc157002d00660e1801580421572006c00703860034a788008801b001c0cb92c503860a940208157001a17c41f79085008e005407d81b1086e018a00ac1c3054a14b4291843d08ae06c427e8eb0801f070c152804102ae14b429181050d3e10f422b400d800e055c0cb878d0f06017c006400782ae070c00a80071f2e09e2003c1c3054a001c00a800f032e01041008457002e1e0405980e700620b4c07e8613118e06c421b84fd1c65005e011878a802b001c00692c5002a016c00381c3054a14ac00b87870402115c5278000802f1cb43bf800f000e070c15281970362043c21b849709fa3dd47b78f6505e643b42248c90802b003c0e182a50082070c1528503000e065c9628014801f001c0e182a5032e4b2400785030006005621b8e32801f065c0e182a5000e055c964852d0a56016c47c8457040210dc7ba800f1f2e1df41fa8f63098603b479a400f801a1dfc34f400d80461e32003c00d001e070c0cb80df073600540038c9904f20e8c30980170f02006404a804b0e0a448a00cc05b0386065c888839b23e6093400c8a8f14ba08dc0659593176900663fb804f1b71005e29584650001001e0b080072b361e0c15e878c802b0034007815707ed003e0e181970736003c0ab80b2801f557c1698008801b065c0e180df07361fa4006800f002a055c01080b304f210ac1d584c32886012a00ac157032e070c06f800d00060e6c00787e9259202cc13c842b0756))) (q (ReplayFast.packedGroup 5 0x1600081070075000e3a980018056041c000800f000201640028049000601a4042809e800b34a4000c02b00120014a14812d0002041c00184d1258a4b2494d870d0e02001c64d801309fa011405c8089016e3caa004c02b0012005c02580052852302c00180a915cd0026004804b000a50a40968001020e000c268802b258a4b2494d870d0e02001c00980450a3a0224571800b0eda0174048807b01463c42005c0052536000c2688001025a50a496292c90e1a1c0400386570f22008c222840b00a1001e3c8808d1276014400380231b39002600294290006014c01592c90012004cabb80a900510026002942900a60bac1998003008a022404a805f0166028457884fd1e550016004810700320004002802b018e01a4035809a8013041c65c81070032000c2b1802b018e01a400080930806001404f87f10f96114c05c87ed10aa1fd407c8a7b00e2125424b80d724d6004c59f400180560004005803d000600441de800309a200f400a800b0012041c06b84f9000200847fc83731faa046c0648041005e371c2b2803908aa026c03487f11e421f2c04490d103de07cc22880870802129402840018002002c004810701ae000c268803d002a32441de84f901a6408a004c00309a200f400a811b0072006c00481230e26108444884c3097201b200dc003007a140c083801b0bda034c760401b807a0084177803280333244008c39f002d002e01e8021023600e4a69800b0e1e53140fc80090f0e108c2f7808a8017000c268803d002a046c01c80372686041c30e801f01e1000e01a8003007a008400894d32686041c15292c9019a50a43c8802b25360d441c18655086608ac463882f0eda27e43c587bf0be2030400f813a8007002c02680350022041ca1492c500061e04012801f05e639b2001c011258a1bb494d863b006a013400c802b0016041c15292c928521e44092801b22ae1e2c16b8003007e005c0258b591a1a0204605822704c1000e01a8011024a1e4408382a50032006c8ab878b019a0eec94d800b011a1f0c3188051092a4b14376804d2852202c1a8802b08aa4b24013802d053a000c4b4402d934200b457880a5015e0c941288ac0805b026c03485670fe241443e5883308a20984201804b0085009e0298b27062a2ae460980b5180d006e008801b0069002e01a8011019a002c08382a5004e195c12d802d1a920f1400d404d815600d40088107259250a43c88125009a02e464d8065005600640288495009e2fdc6428b3f159a0ce405a404f806a0044083804d0172013c032d42900250136083804d1921013e5998035020e31f40308011285201f45f5404d806a) (q (ReplayFast.packedGroup 3 0x11c1b38057167e18742d0862f0c620184028919301321264397400b825a4d0c01c800102c21454041400980021edc0048c41000200149f287ef0fc60bdc062803d0179002600087b71882000496287b7000a4f9406287ef1056002438e898d17ee023c06181af0776054c39681cc8013000400293e50fde1f8c06287b705ee326c28680f4800f018c001800105ee00142b3835901364144419806f000e015400680310f224d0c02380cf012e017a003c00300020bdc1ac800501364144419806f001a00c494d92c50cda18ec021800700b61c740298013017e0b62003c001000a026c3f688550ace150400e885900e5) (ReplayFast.packedGroup 1 0x41c00180010056003a000c107000e00040568003000204b43db8005009201a42b381090f224a6c96285c90012002c4c68997173a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37914 : (runProg 6 (evenMask 217) (s37914,get4 s37914 0) p37914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 27] [12] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h63 h64 h68 h72 h76 h78 h80 h84 h103 h108 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37914 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3510,(R Z7705 u108 108),(R u1 Z6 1)⟩,⟨Z1192,(R (R Z4727 u63 63) u127 127),Z1192,Z1192⟩,⟨Z1871,Z5620,Z1871,Z1871⟩,⟨Z2626,(R (R Z6738 u4 4) u68 68),Z2626,Z2626⟩⟩,⟨⟨Z343,Z3737,Z343,Z343⟩,⟨Z1346,(R Z4890 u72 72),Z1346,Z1346⟩,⟨Z2053,Z5720,Z2053,Z2053⟩,⟨Z2810,(R (R Z6829 u4 4) u68 68),Z2810,Z2810⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4028 u72 72),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5305,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u12 Z2249 12),(R (R Z5810 u63 63) u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2973,Z7059,Z2973,Z2973⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),Z4535,(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨(R Z1654 u128 128),(R (R Z5520 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2490 49),(R (R Z5996 u4 4) u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3093,Z7395,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,(R Z7776 u108 108),(R u65 Z34 65)⟩,⟨(R u20 Z1208 20),(R Z4808 u72 72),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1951,Z5645,Z1951,Z1951⟩,⟨(R Z2677 u84 84),(R (R Z6761 u4 4) u68 68),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3799,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,(R (R Z5221 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u109 Z2122 109),Z5740,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2847,(R (R Z6846 u4 4) u68 68),Z2847,Z2847⟩⟩,⟨⟨(R Z776 u77 77),(R Z4222 u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1486 93),Z5438,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),(R Z5832 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2993,(R Z7138 u108 108),Z2993,Z2993⟩⟩,⟨⟨Z1114,Z4584,Z1114,Z1114⟩,⟨Z1749,Z5544,Z1749,Z1749⟩,⟨(R u113 Z2515 113),Z6128,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3206 u128 128),Z7537,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R Z7821 u108 108),(R u65 Z126 65)⟩,⟨Z1236,(R Z4835 u72 72),Z1236,Z1236⟩,⟨Z1974,(R (R Z5662 u63 63) u127 127),Z1974,Z1974⟩,⟨Z2749,(R (R Z6794 u4 4) u68 68),Z2749,Z2749⟩⟩,⟨⟨(R u12 Z513 12),Z3855,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1401,(R (R Z5257 u63 63) u127 127),Z1401,Z1401⟩,⟨Z2180,(R (R Z5760 u63 63) u127 127),Z2180,Z2180⟩,⟨Z2870,(R (R (R Z6865 u4 4) u68 68) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u20 Z898 20),(R (R Z4366 u63 63) u127 127),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 Z1528 93),Z5468,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2334 45),Z5850,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3035,Z7227,Z3035,Z3035⟩⟩,⟨⟨Z1140,(R Z4627 u103 103),Z1140,Z1140⟩,⟨Z1789,Z5572,Z1789,Z1789⟩,⟨(R u113 Z2549 113),(R Z6543 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u64 (R Z3289 u63 63) 64),Z7606,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩⟩,⟨⟨⟨Z263,Z3684,Z263,Z263⟩,⟨Z1304,(R (R Z4860 u72 72) u103 103),Z1304,Z1304⟩,⟨Z2036,Z5694,Z2036,Z2036⟩,⟨Z2774,(R (R (R Z6811 u4 4) u68 68) u108 108),Z2774,Z2774⟩⟩,⟨⟨(R Z562 u76 76),(R Z3994 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u20 Z1418 20),(R Z5288 u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2230,(R (R Z5785 u63 63) u127 127),Z2230,Z2230⟩,⟨(R u113 Z2927 113),Z6923,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z982,Z4462,Z982,Z982⟩,⟨(R u93 Z1580 93),Z5492,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),(R (R Z5867 u63 63) u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3059 64),Z7344,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z1171,Z4681,Z1171,Z1171⟩,⟨Z1824,(R Z5590 u103 103),Z1824,Z1824⟩,⟨(R u49 Z2586 49),(R (R Z6718 u4 4) u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3433,(R Z7667 u108 108),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,(R Z7712 u108 108),(R u65 Z21 65)⟩,⟨Z1196,(R (R Z4732 u63 63) u127 127),Z1196,Z1196⟩,⟨(R u109 Z1917 109),(R Z5627 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u20 Z2647 20),(R (R Z6742 u4 4) u68 68),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3758,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1350,(R Z4895 u72 72),Z1350,Z1350⟩,⟨Z2073,(R Z5727 u103 103),Z2073,Z2073⟩,⟨(R Z2835 u127 127),(R (R Z6833 u4 4) u68 68),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z724,(R Z4036 u72 72),Z724,Z724⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5309 u63 63) u127 127),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u12 Z2255 12),(R (R Z5816 u63 63) u127 127),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2979,Z7095,Z2979,Z2979⟩⟩,⟨⟨(R u29 Z1044 29),Z4540,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5526,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2499 49),(R (R Z6012 u4 4) u68 68),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3102 u108 108),Z7495,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,Z7792,(R u1 Z45 1)⟩,⟨(R u20 Z1212 20),(R Z4815 u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1957,Z5650,Z1957,Z1957⟩,⟨Z2681,(R (R Z6767 u4 4) u68 68),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z447 65),Z3822,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1384,Z5230,Z1384,Z1384⟩,⟨Z2150,Z5744,Z2150,Z2150⟩,⟨(R u64 Z2851 64),(R (R Z6851 u4 4) u68 68),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4230,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1492 93),Z5443,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),(R (R (R Z5836 u63 63) u103 103) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2997,(R Z7152 u108 108),Z2997,Z2997⟩⟩,⟨⟨Z1121,(R Z4591 u103 103),Z1121,Z1121⟩,⟨Z1753,(R (R Z5558 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u113 Z2519 113),Z6408,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 Z3275 64),Z7553,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z7833,(R u65 Z130 65)⟩,⟨(R Z1251 u72 72),(R Z4844 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1984,(R (R Z5671 u63 63) u127 127),Z1984,Z1984⟩,⟨Z2757,(R (R Z6798 u4 4) u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u12 Z522 12),Z3873,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1406,Z5265,Z1406,Z1406⟩,⟨(R Z2185 u108 108),(R (R (R Z5767 u63 63) u103 103) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2878,(R (R Z6870 u4 4) u68 68),Z2878,Z2878⟩⟩,⟨⟨Z929,Z4382,Z929,Z929⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5474,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2357 109),Z5854,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3047 u127 127),Z7243,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z1145,(R (R (R Z4648 u63 63) u103 103) u127 127),Z1145,Z1145⟩,⟨Z1801,(R (R Z5576 u63 63) u127 127),Z1801,Z1801⟩,⟨(R u113 Z2553 113),Z6584,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3333,(R Z7636 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u78 Z290 78),Z3691,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1328,(R (R (R Z4867 u63 63) u72 72) u127 127),Z1328,Z1328⟩,⟨Z2040,Z5700,Z2040,Z2040⟩,⟨Z2778,(R (R Z6815 u4 4) u68 68),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z569 12),(R Z4006 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u20 Z1424 20),Z5293,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2235,(R Z5790 u103 103),Z2235,Z2235⟩,⟨(R u113 Z2939 113),Z6948,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z986 u84 84),Z4474,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1591 93),Z5496,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),(R (R Z5871 u63 63) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3063 64),Z7354,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z1177,(R (R Z4691 u63 63) u127 127),Z1177,Z1177⟩,⟨Z1832,(R (R Z5597 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u49 Z2590 49),(R (R Z6722 u4 4) u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3439,Z7673,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,(R Z7716 u108 108),(R u65 Z25 65)⟩,⟨Z1200,(R Z4773 u72 72),Z1200,Z1200⟩,⟨Z1930,Z5636,Z1930,Z1930⟩,⟨Z2660,(R (R Z6748 u4 4) u68 68),Z2660,Z2660⟩⟩,⟨⟨Z363,Z3762,Z363,Z363⟩,⟨Z1356,(R Z4901 u72 72),Z1356,Z1356⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R (R Z5731 u63 63) u103 103) u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6837 u4 4) u68 68),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4046 u63 63) u72 72) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1474 29),Z5420,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2260 12),(R Z5824 u103 103),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2985,Z7114,Z2985,Z2985⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4552 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5534 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6032,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7506,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,(R Z7801 u108 108),(R u65 Z70 65)⟩,⟨Z1216,(R Z4822 u72 72),Z1216,Z1216⟩,⟨Z1964,Z5654,Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R (R Z6771 u4 4) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z491 78),Z3832,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1390,Z5240,Z1390,Z1390⟩,⟨Z2157,Z5748,Z2157,Z2157⟩,⟨(R u64 Z2855 64),(R (R (R Z6856 u4 4) u68 68) u108 108),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4246,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5455,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2322 109),Z5840,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3020 u63 63),Z7176,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨Z1127,Z4606,Z1127,Z1127⟩,⟨Z1759,(R Z5562 u103 103),Z1759,Z1759⟩,⟨(R u49 Z2524 49),Z6440,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 Z3279 64),(R Z7571 u108 108),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3649,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),(R (R Z4851 u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1999,(R Z5681 u103 103),Z1999,Z1999⟩,⟨Z2763,(R (R Z6802 u4 4) u68 68),Z2763,Z2763⟩⟩,⟨⟨Z554,Z3877,Z554,Z554⟩,⟨Z1410,Z5272,Z1410,Z1410⟩,⟨Z2189,Z5772,Z2189,Z2189⟩,⟨(R Z2887 u128 128),(R (R Z6876 u4 4) u68 68),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z933 u84 84),Z4406,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5483 u103 103),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2361 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3051 u127 127),(R Z7313 u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z1149,Z4658,Z1149,Z1149⟩,⟨(R Z1814 u103 103),(R (R Z5580 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),Z6660,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3385,Z7646,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3713,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1335,(R (R Z4879 u72 72) u103 103),Z1335,Z1335⟩,⟨Z2045,(R (R Z5704 u63 63) u127 127),Z2045,Z2045⟩,⟨Z2782,(R (R Z6820 u4 4) u68 68),Z2782,Z2782⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R Z4014 u72 72),(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u12 Z1429 12),(R (R Z5297 u63 63) u127 127),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R Z2239 u108 108),(R (R (R Z5795 u63 63) u103 103) u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2958,Z6987,Z2958,Z2958⟩⟩,⟨⟨(R u20 Z993 20),Z4508,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u64 Z1615 64),Z5501,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2435,(R (R Z5964 u4 4) u68 68),Z2435,Z2435⟩,⟨Z3068,Z7364,Z3068,Z3068⟩⟩,⟨⟨Z1181,(R (R Z4706 u63 63) u127 127),Z1181,Z1181⟩,⟨Z1850,Z5604,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R (R Z6726 u4 4) u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3464,(R Z7690 u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3553,Z7733,(R u65 Z29 65)⟩,⟨Z1204,(R Z4799 u72 72),Z1204,Z1204⟩,⟨Z1943,Z5640,Z1943,Z1943⟩,⟨Z2668,(R (R Z6756 u4 4) u68 68),Z2668,Z2668⟩⟩,⟨⟨(R Z377 u16 16),Z3767,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1360,(R Z5214 u103 103),Z1360,Z1360⟩,⟨(R u109 Z2110 109),Z5736,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,(R (R Z6842 u4 4) u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z757 80),Z4206,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1481 29),Z5427,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2298 45),(R Z5828 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2989,Z7122,Z2989,Z2989⟩⟩,⟨⟨Z1095,Z4564,Z1095,Z1095⟩,⟨Z1734,Z5539,Z1734,Z1734⟩,⟨(R u113 Z2511 113),Z6084,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3169 64),Z7517,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,Z7808,(R u1 Z102 1)⟩,⟨(R u20 Z1220 20),(R Z4827 u72 72),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1969,Z5658,Z1969,Z1969⟩,⟨Z2731,(R (R Z6775 u4 4) u68 68),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z503 78),Z3848,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1394,(R (R Z5246 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2170,(R (R Z5752 u63 63) u127 127),Z2170,Z2170⟩,⟨Z2859,(R (R Z6860 u4 4) u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4314,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),Z5460,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,(R (R Z5846 u63 63) u127 127),Z2329,Z2329⟩,⟨Z3028,Z7182,Z3028,Z3028⟩⟩,⟨⟨Z1134,(R (R Z4620 u63 63) u127 127),Z1134,Z1134⟩,⟨Z1763,Z5567,Z1763,Z1763⟩,⟨(R u49 Z2529 49),Z6480,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u64 Z3283 64),Z7582,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3675,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1287 93),(R Z4856 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2032,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2032,Z2032⟩,⟨Z2770,(R (R Z6807 u4 4) u68 68),Z2770,Z2770⟩⟩,⟨⟨Z558,Z3890,Z558,Z558⟩,⟨Z1414,(R (R Z5284 u63 63) u127 127),Z1414,Z1414⟩,⟨Z2209,Z5780,Z2209,Z2209⟩,⟨(R Z2891 u128 128),Z6891,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z962,(R (R Z4420 u63 63) u127 127),Z962,Z962⟩,⟨(R u29 Z1556 29),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5863,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3055,Z7334,Z3055,Z3055⟩⟩,⟨⟨Z1158,Z4668,Z1158,Z1158⟩,⟨Z1819,Z5584,Z1819,Z1819⟩,⟨(R u49 Z2576 49),(R (R Z6713 u4 4) u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3395,(R Z7660 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z310,Z3719,Z310,Z310⟩,⟨Z1342,(R Z4884 u72 72),Z1342,Z1342⟩,⟨Z2049,Z5715,Z2049,Z2049⟩,⟨Z2786,(R (R Z6824 u4 4) u68 68),Z2786,Z2786⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4022 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,Z5301,Z1440,Z1440⟩,⟨Z2244,Z5804,Z2244,Z2244⟩,⟨Z2967,(R Z7020 u108 108),Z2967,Z2967⟩⟩,⟨⟨(R u20 Z1000 20),Z4514,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u80 Z1640 80),(R (R Z5507 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2457 u16 16),(R (R Z5984 u4 4) u68 68),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3072,Z7375,Z3072,Z3072⟩⟩,⟨⟨Z1186,(R (R Z4719 u63 63) u127 127),Z1186,Z1186⟩,⟨(R Z1867 u68 68),Z5612,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2614 113),(R (R Z6734 u4 4) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,(R Z7698 u108 108),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3512,Z7706,(R u1 Z18 1)⟩,⟨Z1193,(R (R Z4728 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u45 Z1873 45),Z5621,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2628,(R (R Z6739 u4 4) u68 68),Z2628,Z2628⟩⟩,⟨⟨(R Z347 u72 72),Z3738,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1347,(R Z4892 u72 72),Z1347,Z1347⟩,⟨Z2067,Z5723,Z2067,Z2067⟩,⟨Z2817,(R (R Z6830 u4 4) u68 68),Z2817,Z2817⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4030 u72 72),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R Z1461 u84 84),(R (R Z5306 u63 63) u127 127),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u12 Z2251 12),Z5812,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2975,(R Z7061 u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),Z4536,(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5521,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2491 49),(R (R Z6000 u4 4) u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7489,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R Z7778 u108 108),(R u1 Z41 1)⟩,⟨Z1209,(R Z4809 u72 72),Z1209,Z1209⟩,⟨Z1953,(R (R Z5646 u63 63) u127 127),Z1953,Z1953⟩,⟨(R Z2678 u84 84),(R (R Z6762 u4 4) u68 68),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3813,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z5224,Z1381,Z1381⟩,⟨(R u109 Z2128 109),Z5741,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2848 64),(R (R Z6848 u4 4) u68 68),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4223 u103 103),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1488 93),Z5439,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R Z5833 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2994,(R Z7145 u108 108),Z2994,Z2994⟩⟩,⟨⟨Z1117,(R (R Z4587 u63 63) u127 127),Z1117,Z1117⟩,⟨Z1750,(R (R Z5550 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u113 Z2516 113),Z6148,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3207 u128 128),(R Z7546 u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R Z7823 u108 108),(R u65 Z127 65)⟩,⟨Z1242,(R Z4836 u72 72),Z1242,Z1242⟩,⟨Z1975,Z5666,Z1975,Z1975⟩,⟨Z2750,(R (R Z6795 u4 4) u68 68),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z517 12),Z3861,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1402,Z5259,Z1402,Z1402⟩,⟨Z2182,(R Z5763 u103 103),Z2182,Z2182⟩,⟨Z2872,(R (R (R Z6866 u4 4) u68 68) u108 108),Z2872,Z2872⟩⟩,⟨⟨Z908,(R (R Z4367 u63 63) u127 127),Z908,Z908⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5469,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2335 45),(R (R Z5851 u63 63) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3041,(R Z7231 u108 108),Z3041,Z3041⟩⟩,⟨⟨Z1142,(R Z4634 u103 103),Z1142,Z1142⟩,⟨Z1791,Z5573,Z1791,Z1791⟩,⟨(R u113 Z2550 113),Z6548,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3317,(R Z7612 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u78 Z281 78),Z3688,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1307,(R Z4863 u72 72),Z1307,Z1307⟩,⟨Z2037,Z5695,Z2037,Z2037⟩,⟨Z2775,(R (R Z6812 u4 4) u68 68),Z2775,Z2775⟩⟩,⟨⟨(R Z563 u76 76),(R Z3996 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u12 Z1419 12),(R Z5289 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2231,Z5786,Z2231,Z2231⟩,⟨(R u113 Z2928 113),(R Z6925 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z983 u84 84),Z4464,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1581 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2393 45),(R (R Z5868 u63 63) u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3060,Z7345,Z3060,Z3060⟩⟩,⟨⟨Z1172,Z4686,Z1172,Z1172⟩,⟨Z1826,Z5593,Z1826,Z1826⟩,⟨(R u49 Z2587 49),(R (R Z6719 u4 4) u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3434,(R Z7668 u108 108),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R Z7713 u108 108),(R u65 Z22 65)⟩,⟨Z1197,(R Z4769 u72 72),Z1197,Z1197⟩,⟨(R Z1920 u103 103),(R (R (R Z5631 u63 63) u103 103) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u20 Z2648 20),(R (R Z6743 u4 4) u68 68),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3759,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1353,(R Z4896 u72 72),Z1353,Z1353⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5728 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2836 u103 103),(R (R Z6834 u4 4) u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4038 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5310,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u12 Z2257 12),(R Z5818 u103 103),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2982,Z7107,Z2982,Z2982⟩⟩,⟨⟨(R u93 Z1070 93),Z4546,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5527,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),(R (R Z6016 u4 4) u68 68),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7501,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,Z7794,(R u65 Z67 65)⟩,⟨(R u20 Z1213 20),(R Z4817 u72 72),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1960,(R (R Z5651 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u49 Z2682 49),(R (R Z6768 u4 4) u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z455 u77 77),Z3823,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1385,Z5231,Z1385,Z1385⟩,⟨Z2151,Z5745,Z2151,Z2151⟩,⟨Z2852,(R (R Z6852 u4 4) u68 68),Z2852,Z2852⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4231,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1493 93),Z5449,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2998,(R Z7154 u108 108),Z2998,Z2998⟩⟩,⟨⟨Z1122,Z4595,Z1122,Z1122⟩,⟨Z1755,(R Z5559 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z6416,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 Z3276 64),Z7567,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3642,Z7840,(R Z139 u68 68)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z4847 u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1987,Z5675,Z1987,Z1987⟩,⟨Z2758,(R (R (R Z6799 u4 4) u68 68) u108 108),Z2758,Z2758⟩⟩,⟨⟨Z531,Z3874,Z531,Z531⟩,⟨Z1407,Z5266,Z1407,Z1407⟩,⟨(R Z2186 u108 108),Z5768,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2879,(R (R Z6871 u4 4) u68 68),Z2879,Z2879⟩⟩,⟨⟨(R Z930 u84 84),Z4384,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1533 93),Z5476,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3048 u127 127),(R Z7250 u108 108),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z1146,Z4652,Z1146,Z1146⟩,⟨Z1811,Z5577,Z1811,Z1811⟩,⟨(R u113 Z2554 113),Z6588,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3335,Z7637,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u78 Z291 78),Z3708,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1329,(R (R Z4868 u72 72) u103 103),Z1329,Z1329⟩,⟨Z2041,(R (R Z5701 u63 63) u127 127),Z2041,Z2041⟩,⟨Z2779,(R (R Z6816 u4 4) u68 68),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z575 12),(R Z4010 u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u12 Z1425 12),Z5294,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2236 u108 108),(R Z5791 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2942,Z6971,Z2942,Z2942⟩⟩,⟨⟨Z988,(R Z4482 u103 103),Z988,Z988⟩,⟨(R u93 Z1593 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),(R (R Z5872 u63 63) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3064 64),(R Z7355 u108 108),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z1178,(R (R Z4692 u63 63) u127 127),Z1178,Z1178⟩,⟨Z1835,(R Z5600 u103 103),Z1835,Z1835⟩,⟨(R u49 Z2591 49),(R (R Z6723 u4 4) u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3460,Z7674,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,Z7720,(R u65 Z26 65)⟩,⟨Z1201,(R Z4777 u72 72),Z1201,Z1201⟩,⟨Z1936,(R (R Z5637 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2662,(R (R Z6752 u4 4) u68 68),Z2662,Z2662⟩⟩,⟨⟨Z369,Z3763,Z369,Z369⟩,⟨Z1357,(R (R (R Z4902 u63 63) u72 72) u127 127),Z1357,Z1357⟩,⟨(R Z2082 u72 72),Z5733,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2840,(R (R Z6839 u4 4) u68 68),Z2840,Z2840⟩⟩,⟨⟨Z750,(R (R (R Z4047 u63 63) u72 72) u127 127),Z750,Z750⟩,⟨(R u29 Z1476 29),Z5424,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2261 12),(R Z5825 u103 103),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2986,Z7119,Z2986,Z2986⟩⟩,⟨⟨(R u93 Z1083 93),Z4554,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1712,Z5535,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6052,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7512,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,Z7803,(R u65 Z71 65)⟩,⟨Z1217,(R Z4823 u72 72),Z1217,Z1217⟩,⟨Z1966,(R Z5655 u103 103),Z1966,Z1966⟩,⟨(R u113 Z2719 113),(R (R (R Z6772 u4 4) u68 68) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3842,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1391,Z5242,Z1391,Z1391⟩,⟨Z2159,(R (R Z5749 u63 63) u127 127),Z2159,Z2159⟩,⟨Z2856,(R (R Z6857 u4 4) u68 68),Z2856,Z2856⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4250 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5456 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3022 u63 63),Z7177,(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨Z1128,Z4616,Z1128,Z1128⟩,⟨Z1760,(R Z5563 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2525 49),Z6460,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u64 Z3280 64),Z7572,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3671,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1278,(R Z4852 u72 72),Z1278,Z1278⟩,⟨Z2001,(R Z5682 u103 103),Z2001,Z2001⟩,⟨Z2764,(R (R Z6803 u4 4) u68 68),Z2764,Z2764⟩⟩,⟨⟨Z555,Z3879,Z555,Z555⟩,⟨Z1411,(R (R Z5276 u63 63) u127 127),Z1411,Z1411⟩,⟨Z2197,(R (R Z5773 u63 63) u127 127),Z2197,Z2197⟩,⟨(R Z2888 u128 128),(R (R Z6878 u4 4) u68 68),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z934,Z4408,Z934,Z934⟩,⟨Z1553,(R Z5484 u103 103),Z1553,Z1553⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5860,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3052,Z7318,Z3052,Z3052⟩⟩,⟨⟨Z1151,Z4659,Z1151,Z1151⟩,⟨Z1815,Z5581,Z1815,Z1815⟩,⟨(R u113 Z2558 113),Z6668,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3392,Z7652,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z300,Z3715,Z300,Z300⟩,⟨Z1336,(R (R Z4880 u72 72) u103 103),Z1336,Z1336⟩,⟨Z2046,Z5705,Z2046,Z2046⟩,⟨Z2783,(R (R Z6821 u4 4) u68 68),Z2783,Z2783⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4015 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5298,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R Z2240 u108 108),Z5800,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2959,(R Z7002 u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4510 u63 63) u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u64 Z1624 64),(R (R Z5502 u63 63) u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u64 Z2441 64),(R (R Z5968 u4 4) u68 68),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨(R u64 Z3069 64),Z7367,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z1182,(R (R Z4707 u63 63) u127 127),Z1182,Z1182⟩,⟨Z1856,Z5605,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R (R Z6729 u4 4) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,Z7691,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3563,(R Z7769 u108 108),(R u65 Z30 65)⟩,⟨Z1205,(R Z4802 u72 72),Z1205,Z1205⟩,⟨Z1945,(R (R Z5642 u63 63) u127 127),Z1945,Z1945⟩,⟨Z2671,(R (R (R Z6757 u4 4) u68 68) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z3769,(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1362,Z5215,Z1362,Z1362⟩,⟨(R u109 Z2115 109),(R (R Z5737 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2844,(R (R Z6843 u4 4) u68 68),Z2844,Z2844⟩⟩,⟨⟨(R u80 Z758 80),Z4210,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1483 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),(R Z5829 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2990,Z7124,Z2990,Z2990⟩⟩,⟨⟨Z1107,Z4574,Z1107,Z1107⟩,⟨Z1735,Z5540,Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z6116,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3183,Z7519,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R Z7818 u108 108),(R u1 Z103 1)⟩,⟨Z1221,(R Z4831 u72 72),Z1221,Z1221⟩,⟨Z1971,Z5659,Z1971,Z1971⟩,⟨Z2734,(R (R Z6776 u4 4) u68 68),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z504 78),Z3850,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1395,Z5247,Z1395,Z1395⟩,⟨Z2171,(R Z5753 u103 103),Z2171,Z2171⟩,⟨Z2863,(R (R Z6861 u4 4) u68 68),Z2863,Z2863⟩⟩,⟨⟨Z883,Z4326,Z883,Z883⟩,⟨(R u29 Z1507 29),Z5461,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2330 45),Z5847,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3029,(R Z7208 u108 108),Z3029,Z3029⟩⟩,⟨⟨Z1136,(R Z4622 u103 103),Z1136,Z1136⟩,⟨Z1765,Z5568,Z1765,Z1765⟩,⟨(R u49 Z2530 49),Z6500,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u64 Z3284 64),Z7591,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3677,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1292 93),(R Z4857 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2033,Z5688,Z2033,Z2033⟩,⟨Z2771,(R (R Z6808 u4 4) u68 68),Z2771,Z2771⟩⟩,⟨⟨(R Z559 u76 76),(R Z3982 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u20 Z1415 20),(R Z5285 u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2211,(R (R Z5782 u63 63) u127 127),Z2211,Z2211⟩,⟨(R Z2892 u128 128),(R Z6894 u108 108),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z979,Z4426,Z979,Z979⟩,⟨(R u29 Z1564 29),Z5489,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z5864,Z2382,Z2382⟩,⟨Z3056,Z7335,Z3056,Z3056⟩⟩,⟨⟨Z1161,(R (R Z4670 u63 63) u127 127),Z1161,Z1161⟩,⟨Z1820,(R (R Z5585 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u49 Z2577 49),(R (R Z6714 u4 4) u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3397,Z7661,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z320,Z3724,Z320,Z320⟩,⟨Z1343,(R Z4886 u72 72),Z1343,Z1343⟩,⟨Z2050,(R (R Z5716 u63 63) u127 127),Z2050,Z2050⟩,⟨Z2787,(R (R Z6825 u4 4) u68 68),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4023 u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1443,(R (R Z5302 u63 63) u127 127),Z1443,Z1443⟩,⟨Z2245,(R (R Z5806 u63 63) u127 127),Z2245,Z2245⟩,⟨Z2969,Z7042,Z2969,Z2969⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4522 u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u80 Z1644 80),(R (R Z5508 u63 63) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2470 80),(R (R Z5985 u4 4) u68 68),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3080,(R Z7377 u108 108),Z3080,Z3080⟩⟩,⟨⟨Z1187,(R (R Z4720 u63 63) u127 127),Z1187,Z1187⟩,⟨(R (R Z1868 u68 68) u108 108),Z5613,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2615 113),(R (R Z6735 u4 4) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3500,Z7701,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3527,Z7708,(R u65 Z19 65)⟩,⟨Z1194,(R (R Z4730 u63 63) u127 127),Z1194,Z1194⟩,⟨(R u109 Z1905 109),Z5623,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u20 Z2644 20),(R (R Z6740 u4 4) u68 68),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3741,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1348,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1348,Z1348⟩,⟨Z2068,(R (R Z5724 u63 63) u127 127),Z2068,Z2068⟩,⟨Z2820,(R (R Z6831 u4 4) u68 68),Z2820,Z2820⟩⟩,⟨⟨(R u78 Z715 78),(R Z4031 u72 72),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1462 u76 76),Z5307,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u12 Z2252 12),(R (R Z5813 u63 63) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2976,Z7064,Z2976,Z2976⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),Z4538,(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5523,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),(R (R (R Z6004 u4 4) u68 68) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3100 u128 128),Z7490,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R Z7779 u108 108),(R u1 Z42 1)⟩,⟨Z1210,(R Z4811 u72 72),Z1210,Z1210⟩,⟨Z1954,Z5648,Z1954,Z1954⟩,⟨(R Z2679 u84 84),(R (R Z6765 u4 4) u68 68),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z441 65),Z3814,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,Z5228,Z1382,Z1382⟩,⟨Z2133,(R (R Z5742 u63 63) u127 127),Z2133,Z2133⟩,⟨(R u64 Z2849 64),(R (R (R Z6849 u4 4) u68 68) u108 108),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4224 u103 103),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1489 93),Z5441,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2995,Z7148,Z2995,Z2995⟩⟩,⟨⟨Z1118,(R (R Z4588 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1751,Z5555,Z1751,Z1751⟩,⟨(R u113 Z2517 113),Z6152,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3208 u128 128),(R Z7547 u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R Z7824 u108 108),(R u65 Z128 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z4837 u63 63) u72 72) u127 127),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1976,Z5667,Z1976,Z1976⟩,⟨Z2754,(R (R Z6796 u4 4) u68 68),Z2754,Z2754⟩⟩,⟨⟨(R u12 Z518 12),Z3866,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1404,(R Z5260 u103 103),Z1404,Z1404⟩,⟨(R Z2183 u108 108),(R Z5764 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2873,(R (R (R Z6867 u4 4) u68 68) u108 108),Z2873,Z2873⟩⟩,⟨⟨Z926,(R (R Z4368 u63 63) u127 127),Z926,Z926⟩,⟨(R u93 Z1530 93),Z5471,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),(R (R Z5852 u63 63) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3045,Z7239,Z3045,Z3045⟩⟩,⟨⟨Z1143,(R (R (R Z4646 u63 63) u103 103) u127 127),Z1143,Z1143⟩,⟨Z1799,Z5574,Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z6560,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3318,(R Z7616 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u78 Z282 78),Z3689,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1321,(R Z4864 u72 72),Z1321,Z1321⟩,⟨Z2038,(R (R Z5697 u63 63) u127 127),Z2038,Z2038⟩,⟨Z2776,(R (R Z6813 u4 4) u68 68),Z2776,Z2776⟩⟩,⟨⟨Z564,(R Z4000 u72 72),Z564,Z564⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z5290 u103 103),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨Z2232,(R (R Z5787 u63 63) u127 127),Z2232,Z2232⟩,⟨(R u113 Z2933 113),Z6930,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4466 u63 63) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1582 93),Z5494,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),Z5869,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3061,(R Z7346 u108 108),Z3061,Z3061⟩⟩,⟨⟨Z1173,Z4688,Z1173,Z1173⟩,⟨Z1829,Z5594,Z1829,Z1829⟩,⟨(R u49 Z2588 49),(R (R Z6720 u4 4) u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3436,(R Z7669 u108 108),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3533,(R Z7714 u108 108),(R u65 Z23 65)⟩,⟨Z1198,(R Z4770 u72 72),Z1198,Z1198⟩,⟨Z1924,Z5633,Z1924,Z1924⟩,⟨Z2649,(R (R Z6745 u4 4) u68 68),Z2649,Z2649⟩⟩,⟨⟨Z356,Z3760,Z356,Z356⟩,⟨Z1354,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1354,Z1354⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5729 u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6835 u4 4) u68 68),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4042 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5311 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2258 12),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2983,Z7110,Z2983,Z2983⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4550 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5530,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6020 u4 4) u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7503,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R Z7797 u108 108),(R u65 Z68 65)⟩,⟨(R u20 Z1214 20),(R (R Z4818 u72 72) u103 103),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1962,(R (R Z5652 u63 63) u127 127),Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R (R Z6769 u4 4) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,Z3824,Z459,Z459⟩,⟨Z1388,Z5232,Z1388,Z1388⟩,⟨Z2152,(R (R Z5746 u63 63) u127 127),Z2152,Z2152⟩,⟨Z2853,(R (R Z6853 u4 4) u68 68),Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4238,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),Z5452,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z5838,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2999,(R Z7155 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z1124,Z4603,Z1124,Z1124⟩,⟨Z1756,(R Z5560 u103 103),Z1756,Z1756⟩,⟨Z2522,Z6428,Z2522,Z2522⟩,⟨(R u64 Z3277 64),Z7569,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3644,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z4848 u63 63) u72 72) u127 127),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1990,(R (R Z5679 u63 63) u127 127),Z1990,Z1990⟩,⟨Z2760,(R (R Z6800 u4 4) u68 68),Z2760,Z2760⟩⟩,⟨⟨Z550,Z3875,Z550,Z550⟩,⟨Z1408,(R (R Z5267 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2187,Z5769,Z2187,Z2187⟩,⟨Z2882,(R (R Z6872 u4 4) u68 68),Z2882,Z2882⟩⟩,⟨⟨(R Z931 u84 84),(R Z4390 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5477,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5857,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3049,(R Z7272 u108 108),Z3049,Z3049⟩⟩,⟨⟨Z1147,Z4655,Z1147,Z1147⟩,⟨(R Z1812 u103 103),Z5578,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),(R Z6632 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3337,Z7638,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z292,Z3710,Z292,Z292⟩,⟨Z1330,(R Z4872 u72 72),Z1330,Z1330⟩,⟨Z2043,Z5702,Z2043,Z2043⟩,⟨Z2780,(R (R Z6818 u4 4) u68 68),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z581 12),(R Z4011 u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5295,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R Z2237 u108 108),(R Z5792 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2946,Z6974,Z2946,Z2946⟩⟩,⟨⟨(R u20 Z990 20),Z4490,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1606,Z5499,Z1606,Z1606⟩,⟨(R u109 Z2421 109),(R (R Z5956 u4 4) u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3066,Z7362,Z3066,Z3066⟩⟩,⟨⟨Z1179,Z4703,Z1179,Z1179⟩,⟨Z1845,Z5601,Z1845,Z1845⟩,⟨(R u113 Z2602 113),(R (R (R Z6724 u4 4) u68 68) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,Z7678,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,Z7721,(R u65 Z27 65)⟩,⟨(R u20 Z1202 20),(R Z4781 u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1937,Z5638,Z1937,Z1937⟩,⟨Z2665,(R (R Z6753 u4 4) u68 68),Z2665,Z2665⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z3764,(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1358,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1358,Z1358⟩,⟨Z2083,Z5734,Z2083,Z2083⟩,⟨Z2841,(R (R Z6840 u4 4) u68 68),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z4048 u63 63) u72 72) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1477 29),Z5425,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2262 12),(R Z5826 u103 103),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2987,Z7120,Z2987,Z2987⟩⟩,⟨⟨(R u93 Z1088 93),Z4556,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1723,Z5537,Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z6056,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7515 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3615,Z7804,(R Z87 u68 68)⟩,⟨(R u20 Z1218 20),(R Z4824 u72 72),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1967,Z5656,Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R (R Z6773 u4 4) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z495,Z3843,Z495,Z495⟩,⟨Z1392,Z5244,Z1392,Z1392⟩,⟨Z2160,Z5750,Z2160,Z2160⟩,⟨(R u64 Z2857 64),(R (R Z6858 u4 4) u68 68),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4251 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),Z5457,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z5844,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3023,Z7180,Z3023,Z3023⟩⟩,⟨⟨Z1131,(R (R Z4618 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1761,(R Z5564 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2527 49),Z6472,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u64 Z3281 64),Z7580,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3672,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R Z4854 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,(R Z5683 u103 103),Z2030,Z2030⟩,⟨Z2768,(R (R Z6804 u4 4) u68 68),Z2768,Z2768⟩⟩,⟨⟨Z556,Z3881,Z556,Z556⟩,⟨Z1412,(R Z5277 u103 103),Z1412,Z1412⟩,⟨Z2198,(R (R Z5778 u63 63) u127 127),Z2198,Z2198⟩,⟨Z2889,(R (R Z6879 u4 4) u68 68),Z2889,Z2889⟩⟩,⟨⟨Z936,(R (R Z4418 u63 63) u127 127),Z936,Z936⟩,⟨(R u29 Z1554 29),(R Z5485 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),(R (R Z5861 u63 63) u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3053 64),(R Z7325 u108 108),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z1154,Z4666,Z1154,Z1154⟩,⟨(R Z1817 u103 103),Z5582,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2574,Z6676,Z2574,Z2574⟩,⟨Z3393,(R Z7653 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z308,Z3716,Z308,Z308⟩,⟨Z1337,(R (R Z4881 u72 72) u103 103),Z1337,Z1337⟩,⟨Z2047,(R (R Z5706 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2784,(R (R (R Z6822 u4 4) u68 68) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R Z4016 u72 72),(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u12 Z1432 12),Z5299,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2241,(R (R Z5801 u63 63) u127 127),Z2241,Z2241⟩,⟨Z2962,Z7007,Z2962,Z2962⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4511 u63 63) u127 127),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1627 u16 16),Z5503,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u64 Z2449 64),(R (R Z5976 u4 4) u68 68),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3070 64),(R Z7370 u108 108),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z1183,(R (R Z4708 u63 63) u127 127),Z1183,Z1183⟩,⟨(R Z1865 u108 108),Z5606,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2612 113),(R (R Z6731 u4 4) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,Z7694,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,Z7770,(R u65 Z31 65)⟩,⟨(R u20 Z1206 20),(R Z4803 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1946,Z5643,Z1946,Z1946⟩,⟨Z2675,(R (R Z6759 u4 4) u68 68),Z2675,Z2675⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z3794,(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1369,Z5217,Z1369,Z1369⟩,⟨(R u109 Z2116 109),Z5738,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2845 64),(R (R Z6844 u4 4) u68 68),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z759 80),Z4216,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1484 93),Z5432,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),(R Z5830 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2991,Z7125,Z2991,Z2991⟩⟩,⟨⟨Z1108,Z4576,Z1108,Z1108⟩,⟨Z1736,(R (R Z5541 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z6120,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3202,Z7525,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R Z7819 u108 108),(R u1 Z104 1)⟩,⟨Z1229,(R Z4833 u72 72),Z1229,Z1229⟩,⟨Z1972,Z5660,Z1972,Z1972⟩,⟨Z2742,(R (R Z6777 u4 4) u68 68),Z2742,Z2742⟩⟩,⟨⟨(R Z509 u76 76),Z3852,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1396,Z5253,Z1396,Z1396⟩,⟨Z2172,Z5754,Z2172,Z2172⟩,⟨Z2867,(R (R (R Z6863 u4 4) u68 68) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R u20 Z894 20),Z4332,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1509 29),Z5462,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),Z5848,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3033,Z7212,Z3033,Z3033⟩⟩,⟨⟨Z1137,(R Z4623 u103 103),Z1137,Z1137⟩,⟨Z1770,Z5569,Z1770,Z1770⟩,⟨(R u49 Z2531 49),(R Z6508 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u64 (R Z3285 u63 63) 64),(R Z7598 u108 108),(R u64 (R Z3285 u63 63) 64),(R u64 (R Z3285 u63 63) 64)⟩⟩⟩,⟨⟨⟨Z247,Z3679,Z247,Z247⟩,⟨(R u93 Z1293 93),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2034,Z5691,Z2034,Z2034⟩,⟨Z2772,(R (R Z6809 u4 4) u68 68),Z2772,Z2772⟩⟩,⟨⟨(R Z560 u76 76),(R Z3983 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1416 12),(R Z5286 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2212,Z5783,Z2212,Z2212⟩,⟨(R u49 Z2895 49),Z6895,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z980,Z4432,Z980,Z980⟩,⟨(R u29 Z1565 29),Z5490,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),(R (R Z5865 u63 63) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3057 64),(R Z7336 u108 108),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z1167,(R (R Z4671 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1821,(R (R Z5586 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u49 Z2578 49),(R (R Z6715 u4 4) u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3399,Z7662,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z323,Z3733,Z323,Z323⟩,⟨Z1344,(R Z4887 u72 72),Z1344,Z1344⟩,⟨Z2051,(R Z5717 u103 103),Z2051,Z2051⟩,⟨Z2797,(R (R Z6826 u4 4) u68 68),Z2797,Z2797⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4024 u72 72),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1446,Z5303,Z1446,Z1446⟩,⟨(R u12 Z2246 12),Z5807,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2970,Z7056,Z2970,Z2970⟩⟩,⟨⟨(R u20 Z1004 20),Z4526,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u80 Z1646 80),Z5516,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2476 80),(R (R Z5988 u4 4) u68 68),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3082,(R Z7380 u108 108),Z3082,Z3082⟩⟩,⟨⟨Z1190,Z4724,Z1190,Z1190⟩,⟨(R (R Z1869 u68 68) u108 108),Z5615,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2616 113),(R (R Z6736 u4 4) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3505,Z7702,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3528,Z7710,(R u65 Z20 65)⟩,⟨Z1195,(R (R Z4731 u63 63) u127 127),Z1195,Z1195⟩,⟨(R u109 Z1906 109),(R (R Z5624 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u20 Z2646 20),(R (R (R Z6741 u4 4) u68 68) u108 108),(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3756,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1349,(R Z4894 u72 72),Z1349,Z1349⟩,⟨Z2070,(R Z5725 u103 103),Z2070,Z2070⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R (R Z6832 u4 4) u68 68) u108 108),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4034 u72 72),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5308,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2253,(R (R Z5815 u63 63) u127 127),Z2253,Z2253⟩,⟨Z2978,Z7084,Z2978,Z2978⟩⟩,⟨⟨Z1042,Z4539,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5524 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),(R (R Z6008 u4 4) u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7494 u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,Z7785,(R u1 Z44 1)⟩,⟨Z1211,(R (R (R Z4812 u63 63) u72 72) u127 127),Z1211,Z1211⟩,⟨Z1956,(R (R Z5649 u63 63) u127 127),Z1956,Z1956⟩,⟨(R Z2680 u84 84),(R (R Z6766 u4 4) u68 68),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3816,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z5229,Z1383,Z1383⟩,⟨Z2136,Z5743,Z2136,Z2136⟩,⟨Z2850,(R (R Z6850 u4 4) u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u80 Z813 80),Z4226,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1490 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),(R Z5835 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2996,Z7150,Z2996,Z2996⟩⟩,⟨⟨Z1119,(R Z4590 u103 103),Z1119,Z1119⟩,⟨Z1752,Z5556,Z1752,Z1752⟩,⟨(R u113 Z2518 113),Z6252,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3209,(R Z7550 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R Z7830 u108 108),(R u65 Z129 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4838 u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1983,Z5670,Z1983,Z1983⟩,⟨Z2755,(R (R Z6797 u4 4) u68 68),Z2755,Z2755⟩⟩,⟨⟨(R u12 Z519 12),Z3868,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1405,Z5264,Z1405,Z1405⟩,⟨(R Z2184 u108 108),(R Z5766 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2876,(R (R Z6869 u4 4) u68 68),Z2876,Z2876⟩⟩,⟨⟨Z927,Z4378,Z927,Z927⟩,⟨(R u93 Z1531 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),Z5853,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3046 u127 127),Z7240,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z1144,(R (R (R Z4647 u63 63) u103 103) u127 127),Z1144,Z1144⟩,⟨Z1800,Z5575,Z1800,Z1800⟩,⟨(R u113 Z2552 113),(R Z6576 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3326,Z7634,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z283,Z3690,Z283,Z283⟩,⟨Z1327,(R Z4866 u72 72),Z1327,Z1327⟩,⟨Z2039,Z5699,Z2039,Z2039⟩,⟨Z2777,(R (R Z6814 u4 4) u68 68),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z568 12),(R Z4004 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1423 12),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2233,(R (R Z5788 u63 63) u127 127),Z2233,Z2233⟩,⟨(R u113 Z2934 113),Z6947,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z985 u84 84),Z4470,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1590 93),Z5495,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2397 45),(R (R Z5870 u63 63) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3062,Z7351,Z3062,Z3062⟩⟩,⟨⟨Z1175,(R (R Z4690 u63 63) u127 127),Z1175,Z1175⟩,⟨Z1830,Z5595,Z1830,Z1830⟩,⟨(R u49 Z2589 49),(R (R Z6721 u4 4) u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3437,(R Z7671 u108 108),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3534,(R Z7715 u108 108),(R u65 Z24 65)⟩,⟨Z1199,(R Z4772 u72 72),Z1199,Z1199⟩,⟨Z1928,Z5634,Z1928,Z1928⟩,⟨Z2659,(R (R Z6746 u4 4) u68 68),Z2659,Z2659⟩⟩,⟨⟨Z357,Z3761,Z357,Z357⟩,⟨Z1355,(R (R (R Z4900 u63 63) u72 72) u127 127),Z1355,Z1355⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5730 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6836 u4 4) u68 68),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4044 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2259,(R Z5823 u103 103),Z2259,Z2259⟩,⟨Z2984,(R Z7111 u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4551 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5531 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6024 u4 4) u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7505 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R Z7799 u108 108),(R u65 Z69 65)⟩,⟨Z1215,(R Z4821 u72 72),Z1215,Z1215⟩,⟨Z1963,Z5653,Z1963,Z1963⟩,⟨(R u113 Z2713 113),(R (R Z6770 u4 4) u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3830,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1389,(R (R Z5234 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2156,Z5747,Z2156,Z2156⟩,⟨(R u64 Z2854 64),(R (R Z6854 u4 4) u68 68),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4240,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1497 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z5839,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3009,Z7160,Z3009,Z3009⟩⟩,⟨⟨Z1125,Z4604,Z1125,Z1125⟩,⟨Z1758,(R Z5561 u103 103),Z1758,Z1758⟩,⟨(R u49 Z2523 49),Z6432,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 Z3278 64),Z7570,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3645,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R Z4850 u72 72),Z1254,Z1254⟩,⟨Z1996,(R Z5680 u103 103),Z1996,Z1996⟩,⟨Z2762,(R (R Z6801 u4 4) u68 68),Z2762,Z2762⟩⟩,⟨⟨Z551,Z3876,Z551,Z551⟩,⟨Z1409,Z5270,Z1409,Z1409⟩,⟨(R Z2188 u108 108),Z5771,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2885,(R (R Z6875 u4 4) u68 68),Z2885,Z2885⟩⟩,⟨⟨(R Z932 u84 84),(R Z4392 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1535 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),Z5858,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3050 u127 127),Z7311,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z1148,Z4656,Z1148,Z1148⟩,⟨(R Z1813 u103 103),Z5579,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2556 113),Z6656,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3339,Z7640,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u78 Z293 78),Z3712,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1333,(R (R (R Z4875 u63 63) u72 72) u127 127),Z1333,Z1333⟩,⟨Z2044,Z5703,Z2044,Z2044⟩,⟨Z2781,(R (R Z6819 u4 4) u68 68),Z2781,Z2781⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z4012 u72 72),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u20 Z1428 20),Z5296,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R Z2238 u108 108),(R Z5794 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2947,(R Z6975 u108 108),Z2947,Z2947⟩⟩,⟨⟨(R u20 Z991 20),Z4502,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u64 Z1613 64),Z5500,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z5960 u4 4) u68 68),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3067,(R Z7363 u108 108),Z3067,Z3067⟩⟩,⟨⟨Z1180,(R (R Z4705 u63 63) u127 127),Z1180,Z1180⟩,⟨Z1847,Z5603,Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R Z6725 u4 4) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,Z7689,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3542,Z7730,(R u65 Z28 65)⟩,⟨Z1203,(R (R (R Z4783 u63 63) u72 72) u127 127),Z1203,Z1203⟩,⟨Z1940,Z5639,Z1940,Z1940⟩,⟨Z2666,(R (R Z6754 u4 4) u68 68),Z2666,Z2666⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z3765,(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨Z1359,Z5211,Z1359,Z1359⟩,⟨(R u45 Z2084 45),Z5735,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2842 64),(R (R (R Z6841 u4 4) u68 68) u108 108),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4198,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1479 29),Z5426,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2297 45),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2988,(R Z7121 u108 108),Z2988,Z2988⟩⟩,⟨⟨Z1091,(R Z4559 u103 103),Z1091,Z1091⟩,⟨Z1733,Z5538,Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z6080,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3158,Z7516,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,Z7806,(R u1 Z101 1)⟩,⟨(R u20 Z1219 20),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1968,Z5657,Z1968,Z1968⟩,⟨(R u113 Z2726 113),(R (R Z6774 u4 4) u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z502 78),Z3847,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1393,Z5245,Z1393,Z1393⟩,⟨Z2162,(R (R Z5751 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u64 Z2858 64),(R (R Z6859 u4 4) u68 68),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4252 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1504 29),Z5459,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5845,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3024 u63 63),(R Z7181 u108 108),(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨Z1133,(R (R Z4619 u63 63) u127 127),Z1133,Z1133⟩,⟨Z1762,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1762,Z1762⟩,⟨(R u49 Z2528 49),Z6476,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u64 Z3282 64),(R Z7581 u108 108),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3674,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),(R Z4855 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2031,(R Z5685 u103 103),Z2031,Z2031⟩,⟨Z2769,(R (R Z6806 u4 4) u68 68),Z2769,Z2769⟩⟩,⟨⟨Z557,Z3887,Z557,Z557⟩,⟨Z1413,Z5280,Z1413,Z1413⟩,⟨Z2199,Z5779,Z2199,Z2199⟩,⟨(R Z2890 u128 128),Z6887,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4419 u63 63) u127 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1555 29),(R Z5486 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z5862 u63 63) u127 127),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3054,Z7332,Z3054,Z3054⟩⟩,⟨⟨Z1155,Z4667,Z1155,Z1155⟩,⟨Z1818,(R (R Z5583 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2575,Z6680,Z2575,Z2575⟩,⟨Z3394,Z7658,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z309,Z3718,Z309,Z309⟩,⟨Z1341,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z1341,Z1341⟩,⟨Z2048,(R (R Z5707 u63 63) u127 127),Z2048,Z2048⟩,⟨Z2785,(R (R Z6823 u4 4) u68 68),Z2785,Z2785⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R Z4018 u72 72) u103 103),(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u20 (R u12 Z1433 12) 20),Z5300,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨Z2243,Z5802,Z2243,Z2243⟩,⟨Z2965,Z7011,Z2965,Z2965⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z4512 u63 63) u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u80 Z1638 80),(R (R Z5505 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u64 Z2452 64),(R (R Z5980 u4 4) u68 68),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3071 64),Z7371,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z1184,(R (R Z4718 u63 63) u127 127),Z1184,Z1184⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5607 u63 63) u127 127),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2613 113),(R (R Z6732 u4 4) u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3488,Z7697,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3566,Z7774,(R u65 Z32 65)⟩,⟨(R u20 Z1207 20),(R Z4806 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1948,Z5644,Z1948,Z1948⟩,⟨(R Z2676 u84 84),(R (R Z6760 u4 4) u68 68),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u1 Z420 1),Z3795,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1374,Z5218,Z1374,Z1374⟩,⟨(R u109 Z2121 109),Z5739,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,(R (R Z6845 u4 4) u68 68),Z2846,Z2846⟩⟩,⟨⟨(R u80 Z760 80),Z4219,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1485 93),Z5434,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2304 45),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2992,Z7137,Z2992,Z2992⟩⟩,⟨⟨Z1111,Z4580,Z1111,Z1111⟩,⟨Z1737,(R Z5543 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2514 113),Z6124,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3205 u128 128),(R Z7532 u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R Z7820 u108 108),(R u65 Z125 65)⟩,⟨Z1231,(R Z4834 u72 72),Z1231,Z1231⟩,⟨Z1973,Z5661,Z1973,Z1973⟩,⟨Z2748,(R (R Z6793 u4 4) u68 68),Z2748,Z2748⟩⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,⟨Z1400,Z5255,Z1400,Z1400⟩,⟨Z2179,Z5757,Z2179,Z2179⟩,⟨Z2869,(R (R (R Z6864 u4 4) u68 68) u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u20 Z895 20),Z4364,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u93 Z1527 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),(R (R Z5849 u63 63) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3034,(R Z7220 u108 108),Z3034,Z3034⟩⟩,⟨⟨Z1139,(R Z4626 u103 103),Z1139,Z1139⟩,⟨Z1788,(R (R Z5571 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u49 Z2532 49),Z6528,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u64 (R Z3287 u63 63) 64),(R Z7605 u108 108),(R u64 (R Z3287 u63 63) 64),(R u64 (R Z3287 u63 63) 64)⟩⟩⟩,⟨⟨⟨Z251,Z3680,Z251,Z251⟩,⟨(R u93 Z1299 93),(R Z4859 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2035,Z5693,Z2035,Z2035⟩,⟨Z2773,(R (R Z6810 u4 4) u68 68),Z2773,Z2773⟩⟩,⟨⟨(R Z561 u76 76),(R Z3990 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1417,(R Z5287 u103 103),Z1417,Z1417⟩,⟨Z2229,Z5784,Z2229,Z2229⟩,⟨(R u113 Z2921 113),Z6921,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z981,Z4454,Z981,Z981⟩,⟨(R u29 Z1567 29),Z5491,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2384 45),Z5866,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3058 64),Z7341,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z1169,Z4676,Z1169,Z1169⟩,⟨Z1823,Z5587,Z1823,Z1823⟩,⟨(R u49 Z2579 49),(R (R Z6717 u4 4) u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3432,Z7663,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z340,Z3735,Z340,Z340⟩,⟨Z1345,(R (R (R Z4888 u63 63) u72 72) u127 127),Z1345,Z1345⟩,⟨Z2052,Z5718,Z2052,Z2052⟩,⟨(R Z2809 u63 63),(R (R Z6827 u4 4) u68 68),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4027 u72 72),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1452,Z5304,Z1452,Z1452⟩,⟨Z2247,Z5809,Z2247,Z2247⟩,⟨Z2972,Z7057,Z2972,Z2972⟩⟩,⟨⟨(R u20 Z1007 20),Z4530,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u80 Z1649 80),Z5519,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z5992 u4 4) u68 68),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3087,Z7386,Z3087,Z3087⟩⟩,⟨⟨Z1191,(R (R Z4726 u63 63) u127 127),Z1191,Z1191⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5616 u63 63) u127 127),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2617 113),(R (R Z6737 u4 4) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3508,Z7703,Z3508,Z3508⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37914 ok37914)
